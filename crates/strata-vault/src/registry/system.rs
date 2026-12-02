use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use super::folder::FileId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resolved {
    pub path: PathBuf,
    pub stale: bool,
}

#[derive(Debug, thiserror::Error)]
pub enum BookmarkError {
    #[error("bookmark data is malformed")]
    Malformed,
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
}

pub trait Bookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError>;
    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError>;
    fn start_access(&self, folder: &Path) -> bool;
    fn stop_access(&self, folder: &Path);
}

pub trait Volume {
    fn is_local(&self, folder: &Path) -> io::Result<bool>;
    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool>;
}

const PATH_BOOKMARK_MAGIC: &[u8] = b"strata-path-bookmark-1\0";

#[derive(Debug, Clone, Copy, Default)]
pub struct PathBookmarks;

impl Bookmarks for PathBookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        let meta = fs::metadata(folder).map_err(|source| BookmarkError::Io {
            path: folder.to_owned(),
            source,
        })?;
        let mut data = PATH_BOOKMARK_MAGIC.to_vec();
        data.extend_from_slice(&meta.dev().to_le_bytes());
        data.extend_from_slice(&meta.ino().to_le_bytes());
        data.extend_from_slice(folder.as_os_str().as_bytes());
        Ok(data)
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        let rest = data
            .strip_prefix(PATH_BOOKMARK_MAGIC)
            .ok_or(BookmarkError::Malformed)?;
        if rest.len() <= 16 {
            return Err(BookmarkError::Malformed);
        }
        let (numbers, path) = rest.split_at(16);
        let word = |range: std::ops::Range<usize>| {
            u64::from_le_bytes(
                numbers[range]
                    .try_into()
                    .expect("the range is exactly eight bytes"),
            )
        };
        let stored = FileId {
            dev: word(0..8),
            ino: word(8..16),
        };
        let path = PathBuf::from(OsStr::from_bytes(path));
        match fs::metadata(&path) {
            Ok(meta) if meta.is_dir() && FileId::of(&meta) == stored => {
                let real = fs::canonicalize(&path).map_err(|source| BookmarkError::Io {
                    path: path.clone(),
                    source,
                })?;
                let stale = real != path;
                Ok(Some(Resolved { path: real, stale }))
            }
            Ok(_) => Ok(None),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(source) => Err(BookmarkError::Io { path, source }),
        }
    }

    fn start_access(&self, _folder: &Path) -> bool {
        true
    }

    fn stop_access(&self, _folder: &Path) {}
}

#[derive(Debug, Clone, Copy, Default)]
pub struct SystemVolume;

fn swap_first_ascii_letter(name: &str) -> Option<String> {
    let at = name.find(|c: char| c.is_ascii_alphabetic())?;
    let mut swapped = name.to_owned();
    let byte = name.as_bytes()[at];
    let other = if byte.is_ascii_uppercase() {
        byte.to_ascii_lowercase()
    } else {
        byte.to_ascii_uppercase()
    };
    swapped.replace_range(at..=at, char::from(other).encode_utf8(&mut [0; 4]));
    Some(swapped)
}

fn case_probe(entry: &Path, dev: u64) -> io::Result<Option<bool>> {
    let Some(name) = entry.file_name().and_then(|n| n.to_str()) else {
        return Ok(None);
    };
    let (Some(parent), Some(swapped)) = (entry.parent(), swap_first_ascii_letter(name)) else {
        return Ok(None);
    };
    let original = fs::symlink_metadata(entry)?;
    if original.dev() != dev || fs::symlink_metadata(parent)?.dev() != dev {
        return Ok(None);
    }
    match fs::symlink_metadata(parent.join(swapped)) {
        Ok(other) => Ok(Some(
            other.dev() != original.dev() || other.ino() != original.ino(),
        )),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Some(true)),
        Err(error) => Err(error),
    }
}

pub fn is_local_mount(statfs_flags: u32) -> bool {
    statfs_flags & libc::MNT_LOCAL as u32 != 0
}

impl Volume for SystemVolume {
    fn is_local(&self, folder: &Path) -> io::Result<bool> {
        Ok(is_local_mount(rustix::fs::statfs(folder)?.f_flags))
    }

    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool> {
        let dev = fs::metadata(folder)?.dev();
        if let Some(answer) = case_probe(folder, dev)? {
            return Ok(answer);
        }
        let mut stack = vec![folder.to_owned()];
        while let Some(dir) = stack.pop() {
            for entry in fs::read_dir(&dir)? {
                let entry = entry?;
                if let Some(answer) = case_probe(&entry.path(), dev)? {
                    return Ok(answer);
                }
                if entry.file_type()?.is_dir() {
                    stack.push(entry.path());
                }
            }
        }
        Ok(true)
    }
}
