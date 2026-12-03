use std::ffi::OsStr;
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use rustix::fs::{AtFlags, Dir, FileType, statat};

use super::normalise::{FsView, Observed};
use super::{Kind, Meta, WatchError};

const OBSERVE_FLAGS: i32 =
    libc::O_EVTONLY | libc::O_SYMLINK | libc::O_NONBLOCK | libc::O_CLOEXEC | libc::O_NOFOLLOW_ANY;
const LIST_FLAGS: i32 =
    libc::O_EVTONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW_ANY;

fn nanos(sec: i64, nsec: i64) -> i128 {
    i128::from(sec) * 1_000_000_000 + i128::from(nsec)
}

fn kind_of(file_type: FileType) -> Option<Kind> {
    match file_type {
        FileType::RegularFile => Some(Kind::File),
        FileType::Directory => Some(Kind::Dir),
        FileType::Symlink => Some(Kind::Symlink),
        _ => None,
    }
}

pub fn meta_of(meta: &fs::Metadata) -> Option<Meta> {
    Some(Meta {
        ino: meta.ino(),
        kind: kind_of(FileType::from_raw_mode(meta.mode() as rustix::fs::RawMode))?,
        size: meta.size(),
        mtime_ns: nanos(meta.mtime(), meta.mtime_nsec()),
        ctime_ns: nanos(meta.ctime(), meta.ctime_nsec()),
    })
}

fn open(path: &Path, flags: i32) -> io::Result<File> {
    OpenOptions::new().read(true).custom_flags(flags).open(path)
}

fn getpath(file: &File) -> io::Result<PathBuf> {
    let raw = rustix::fs::getpath(file)?;
    Ok(PathBuf::from(OsStr::from_bytes(raw.as_bytes())))
}

fn absent(error: &io::Error) -> bool {
    matches!(
        error.raw_os_error(),
        Some(libc::ENOENT | libc::ENOTDIR | libc::ELOOP | libc::ENXIO | libc::EOPNOTSUPP)
    )
}

#[derive(Debug, Clone)]
pub struct DiskView {
    root: PathBuf,
    dev: u64,
    volfs: bool,
}

impl DiskView {
    pub fn new(root: &Path) -> Result<DiskView, WatchError> {
        let io_err = |source| WatchError::Io {
            path: root.to_path_buf(),
            source,
        };
        let real = fs::canonicalize(root).map_err(io_err)?;
        let file = open(&real, LIST_FLAGS).map_err(io_err)?;
        let meta = file.metadata().map_err(io_err)?;
        if !meta.is_dir() {
            return Err(WatchError::NotAFolder(root.to_path_buf()));
        }
        let canonical = getpath(&file).map_err(io_err)?;
        let probe = PathBuf::from(format!("/.vol/{}/{}", meta.dev(), meta.ino()));
        let volfs = open(&probe, LIST_FLAGS)
            .and_then(|f| getpath(&f))
            .is_ok_and(|p| p == canonical);
        Ok(DiskView {
            root: canonical,
            dev: meta.dev(),
            volfs,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn has_volfs(&self) -> bool {
        self.volfs
    }

    pub fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        absolute
            .strip_prefix(&self.root)
            .ok()
            .map(Path::to_path_buf)
    }

    fn listed_as(&self, rel: &Path, ino: u64) -> bool {
        let (Some(parent), Some(name)) = (rel.parent(), rel.file_name()) else {
            return false;
        };
        self.list(parent).is_ok_and(|entries| {
            entries
                .iter()
                .any(|(p, m)| p.file_name() == Some(name) && m.ino == ino)
        })
    }
}

impl FsView for DiskView {
    fn observe(&self, rel: &Path) -> Observed {
        let file = match open(&self.root.join(rel), OBSERVE_FLAGS) {
            Ok(file) => file,
            Err(error) if absent(&error) => return Observed::Absent,
            Err(error) => return Observed::Unreadable(error.kind()),
        };
        let meta = match file.metadata() {
            Ok(meta) => meta,
            Err(error) => return Observed::Unreadable(error.kind()),
        };
        let Some(meta) = meta_of(&meta) else {
            return Observed::Absent;
        };
        let exact = match getpath(&file).map(|p| self.relative(&p)) {
            Ok(Some(exact)) => exact,
            Ok(None) => return Observed::Unreadable(io::ErrorKind::Other),
            Err(error) => return Observed::Unreadable(error.kind()),
        };
        if exact != rel && self.listed_as(rel, meta.ino) {
            return Observed::Present {
                exact: rel.to_path_buf(),
                meta,
            };
        }
        Observed::Present { exact, meta }
    }

    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, io::ErrorKind> {
        let file = open(&self.root.join(dir), LIST_FLAGS).map_err(|e| e.kind())?;
        let entries = Dir::read_from(&file).map_err(|e| io::Error::from(e).kind())?;
        let mut out = Vec::new();
        for entry in entries {
            let entry = entry.map_err(|e| io::Error::from(e).kind())?;
            let name = entry.file_name();
            if name.to_bytes() == b"." || name.to_bytes() == b".." {
                continue;
            }
            let stat = match statat(&file, name, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(stat) => stat,
                Err(rustix::io::Errno::NOENT) => continue,
                Err(error) => return Err(io::Error::from(error).kind()),
            };
            let Some(kind) = kind_of(FileType::from_raw_mode(stat.st_mode as rustix::fs::RawMode))
            else {
                continue;
            };
            out.push((
                dir.join(OsStr::from_bytes(name.to_bytes())),
                Meta {
                    ino: stat.st_ino,
                    kind,
                    size: u64::try_from(stat.st_size).map_err(|_| io::ErrorKind::InvalidData)?,
                    mtime_ns: nanos(stat.st_mtime, stat.st_mtime_nsec),
                    ctime_ns: nanos(stat.st_ctime, stat.st_ctime_nsec),
                },
            ));
        }
        Ok(out)
    }

    fn locate(&self, ino: u64) -> Option<PathBuf> {
        if !self.volfs {
            return None;
        }
        let file = open(
            Path::new(&format!("/.vol/{}/{}", self.dev, ino)),
            libc::O_EVTONLY | libc::O_SYMLINK | libc::O_NONBLOCK | libc::O_CLOEXEC,
        )
        .ok()?;
        let found = self.relative(&getpath(&file).ok()?)?;
        match self.observe(&found) {
            Observed::Present { exact, meta } if exact == found && meta.ino == ino => Some(found),
            _ => None,
        }
    }
}
