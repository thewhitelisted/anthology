use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use rustix::fs::{AtFlags, CWD, Dir, FileType, Stat, statat};

use super::normalise::{FsView, Observed};
use super::{Kind, Meta, WatchError};
use crate::registry::overlap::path_key;
use crate::registry::system::{SystemVolume, Volume as _};

const AT_SYMLINK_NOFOLLOW_ANY: u32 = 0x0800;
const PATH_FLAGS: i32 =
    libc::O_EVTONLY | libc::O_SYMLINK | libc::O_NONBLOCK | libc::O_CLOEXEC | libc::O_NOFOLLOW_ANY;
const DIR_FLAGS: i32 = libc::O_EVTONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW_ANY;
const VOLFS_FLAGS: i32 = libc::O_EVTONLY | libc::O_SYMLINK | libc::O_NONBLOCK | libc::O_CLOEXEC;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fail {
    Absent,
    Unreadable(io::ErrorKind),
}

impl Fail {
    fn kind(self) -> io::ErrorKind {
        match self {
            Fail::Absent => io::ErrorKind::NotFound,
            Fail::Unreadable(kind) => kind,
        }
    }
}

pub trait Volume {
    fn lstat(&self, rel: &Path) -> Result<Meta, Fail>;
    fn read_dir(&self, dir: &Path) -> Result<(PathBuf, Vec<(OsString, Meta)>), Fail>;
    fn real_path(&self, rel: &Path) -> Option<PathBuf>;
    fn by_ino(&self, ino: u64) -> Option<PathBuf>;
    fn fold(&self, rel: &Path) -> String;
}

#[derive(Debug, Clone)]
pub struct Spelled<V>(pub V);

impl<V: Volume> Spelled<V> {
    fn spelling(&self, rel: &Path, meta: &Meta) -> Result<PathBuf, Fail> {
        let real = self.0.real_path(rel);
        if real.as_deref() == Some(rel) {
            return Ok(rel.to_path_buf());
        }
        let (Some(parent), Some(name)) = (rel.parent(), rel.file_name()) else {
            return Err(Fail::Absent);
        };
        let (exact_parent, entries) = self.0.read_dir(parent)?;
        let links: Vec<&OsStr> = entries
            .iter()
            .filter(|(_, m)| m.same_object(meta))
            .map(|(n, _)| n.as_os_str())
            .collect();
        if exact_parent == parent && links.contains(&name) {
            return Ok(rel.to_path_buf());
        }
        if let Some(real) = real
            && real.parent() == Some(exact_parent.as_path())
            && real.file_name().is_some_and(|n| links.contains(&n))
        {
            return Ok(real);
        }
        match links.as_slice() {
            [only] => Ok(exact_parent.join(only)),
            _ => Err(Fail::Absent),
        }
    }
}

impl<V: Volume> FsView for Spelled<V> {
    fn observe(&self, rel: &Path) -> Observed {
        let found = self
            .0
            .lstat(rel)
            .and_then(|meta| Ok((self.spelling(rel, &meta)?, meta)));
        match found {
            Ok((exact, meta)) => Observed::Present { exact, meta },
            Err(Fail::Absent) => Observed::Absent,
            Err(Fail::Unreadable(kind)) => Observed::Unreadable(kind),
        }
    }

    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, io::ErrorKind> {
        let (exact, entries) = self.0.read_dir(dir).map_err(Fail::kind)?;
        if exact != dir {
            return Err(io::ErrorKind::NotFound);
        }
        Ok(entries
            .into_iter()
            .map(|(name, meta)| (dir.join(name), meta))
            .collect())
    }

    fn fold(&self, rel: &Path) -> String {
        self.0.fold(rel)
    }

    fn locate(&self, ino: u64) -> Option<PathBuf> {
        let found = self.0.by_ino(ino)?;
        match self.observe(&found) {
            Observed::Present { exact, meta } if exact == found && meta.ino == ino => Some(found),
            _ => None,
        }
    }
}

fn nanos(sec: i64, nsec: i64) -> i128 {
    i128::from(sec) * 1_000_000_000 + i128::from(nsec)
}

fn meta_of(stat: &Stat) -> Option<Meta> {
    let kind = match FileType::from_raw_mode(stat.st_mode as rustix::fs::RawMode) {
        FileType::RegularFile => Kind::File,
        FileType::Directory => Kind::Dir,
        FileType::Symlink => Kind::Symlink,
        _ => return None,
    };
    Some(Meta {
        ino: stat.st_ino,
        kind,
        size: u64::try_from(stat.st_size).ok()?,
        mtime_ns: nanos(stat.st_mtime, stat.st_mtime_nsec),
        ctime_ns: nanos(stat.st_ctime, stat.st_ctime_nsec),
    })
}

fn fail(error: &io::Error) -> Fail {
    match error.raw_os_error() {
        Some(libc::ENOENT | libc::ENOTDIR | libc::ELOOP) => Fail::Absent,
        _ => Fail::Unreadable(error.kind()),
    }
}

fn open(path: &Path, flags: i32) -> io::Result<File> {
    OpenOptions::new().read(true).custom_flags(flags).open(path)
}

fn getpath(file: &File) -> io::Result<PathBuf> {
    let raw = rustix::fs::getpath(file)?;
    Ok(PathBuf::from(OsStr::from_bytes(raw.as_bytes())))
}

#[derive(Debug, Clone)]
pub struct Host {
    root: PathBuf,
    dev: u64,
    volfs: bool,
    case_sensitive: bool,
}

impl Host {
    fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        absolute
            .strip_prefix(&self.root)
            .ok()
            .map(Path::to_path_buf)
    }

    fn real(&self, file: &File) -> Option<PathBuf> {
        self.relative(&getpath(file).ok()?)
    }
}

impl Volume for Host {
    fn lstat(&self, rel: &Path) -> Result<Meta, Fail> {
        let flags = AtFlags::SYMLINK_NOFOLLOW | AtFlags::from_bits_retain(AT_SYMLINK_NOFOLLOW_ANY);
        match statat(CWD, self.root.join(rel), flags) {
            Ok(stat) => meta_of(&stat).ok_or(Fail::Absent),
            Err(error) => Err(fail(&error.into())),
        }
    }

    fn read_dir(&self, dir: &Path) -> Result<(PathBuf, Vec<(OsString, Meta)>), Fail> {
        let file = open(&self.root.join(dir), DIR_FLAGS).map_err(|e| fail(&e))?;
        let exact = self
            .real(&file)
            .ok_or(Fail::Unreadable(io::ErrorKind::Other))?;
        let unreadable = |e: rustix::io::Errno| Fail::Unreadable(io::Error::from(e).kind());
        let mut out = Vec::new();
        for entry in Dir::read_from(&file).map_err(unreadable)? {
            let entry = entry.map_err(unreadable)?;
            let name = entry.file_name().to_bytes();
            if name == b"." || name == b".." {
                continue;
            }
            let stat = match statat(&file, entry.file_name(), AtFlags::SYMLINK_NOFOLLOW) {
                Ok(stat) => stat,
                Err(rustix::io::Errno::NOENT) => continue,
                Err(error) => return Err(unreadable(error)),
            };
            if let Some(meta) = meta_of(&stat) {
                out.push((OsStr::from_bytes(name).to_os_string(), meta));
            }
        }
        Ok((exact, out))
    }

    fn real_path(&self, rel: &Path) -> Option<PathBuf> {
        self.real(&open(&self.root.join(rel), PATH_FLAGS).ok()?)
    }

    fn by_ino(&self, ino: u64) -> Option<PathBuf> {
        if !self.volfs {
            return None;
        }
        let path = PathBuf::from(format!("/.vol/{}/{}", self.dev, ino));
        self.real(&open(&path, VOLFS_FLAGS).ok()?)
    }

    fn fold(&self, rel: &Path) -> String {
        path_key(&rel.to_string_lossy(), self.case_sensitive)
    }
}

pub type DiskView = Spelled<Host>;

impl Spelled<Host> {
    pub fn new(root: &Path) -> Result<DiskView, WatchError> {
        let io_err = |source| WatchError::Io {
            path: root.to_path_buf(),
            source,
        };
        let real = fs::canonicalize(root).map_err(io_err)?;
        let file = open(&real, DIR_FLAGS).map_err(|source| {
            if source.raw_os_error() == Some(libc::ENOTDIR) {
                WatchError::NotAFolder(root.to_path_buf())
            } else {
                io_err(source)
            }
        })?;
        let meta = file.metadata().map_err(io_err)?;
        let canonical = getpath(&file).map_err(io_err)?;
        let probe = PathBuf::from(format!("/.vol/{}/{}", meta.dev(), meta.ino()));
        let volfs = open(&probe, DIR_FLAGS)
            .and_then(|f| getpath(&f))
            .is_ok_and(|p| p == canonical);
        let case_sensitive = SystemVolume.is_case_sensitive(&canonical).map_err(io_err)?;
        Ok(Spelled(Host {
            root: canonical,
            dev: meta.dev(),
            volfs,
            case_sensitive,
        }))
    }

    pub fn root(&self) -> &Path {
        &self.0.root
    }

    pub fn has_volfs(&self) -> bool {
        self.0.volfs
    }

    pub fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        self.0.relative(absolute)
    }
}
