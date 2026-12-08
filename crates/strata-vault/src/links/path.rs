use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

use thiserror::Error;

use crate::registry::overlap::path_key;

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("{0:?} is not the path of a file or folder inside the vault")]
pub struct NotAFilePath(pub String);

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct FilePath(pub(super) Arc<str>);

impl FilePath {
    pub fn new(path: &str) -> Result<FilePath, NotAFilePath> {
        if path.split('/').any(|name| matches!(name, "" | "." | "..")) {
            return Err(NotAFilePath(path.to_owned()));
        }
        Ok(FilePath(path.into()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub(super) fn folder(&self) -> &str {
        self.0.rsplit_once('/').map_or("", |(folder, _)| folder)
    }

    pub(super) fn folders(&self) -> impl Iterator<Item = &str> {
        self.0.match_indices('/').map(|(end, _)| &self.0[..end])
    }

    pub(super) fn with_start(&self, len: usize, start: &FilePath) -> FilePath {
        FilePath(format!("{start}{}", &self.0[len..]).into())
    }
}

impl PartialOrd for FilePath {
    fn partial_cmp(&self, other: &FilePath) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FilePath {
    fn cmp(&self, other: &FilePath) -> Ordering {
        self.0.split('/').cmp(other.0.split('/'))
    }
}

impl fmt::Display for FilePath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Debug for FilePath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub(super) above: usize,
    pub(super) path: Vec<u8>,
}

impl Location {
    pub fn levels_above_vault(&self) -> usize {
        self.above
    }

    pub fn path(&self) -> &[u8] {
        &self.path
    }
}

impl From<&FilePath> for Location {
    fn from(path: &FilePath) -> Location {
        Location {
            above: 0,
            path: path.as_str().as_bytes().to_vec(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Volume {
    pub case_sensitive: bool,
}

impl Volume {
    pub fn key(self, path: &str) -> String {
        if !path.is_ascii() {
            path_key(path, self.case_sensitive)
        } else if self.case_sensitive {
            path.to_owned()
        } else {
            path.to_ascii_lowercase()
        }
    }

    pub(super) fn same_place(self, a: &Location, b: &Location) -> bool {
        a.above == b.above && self.keys(&a.path).eq(self.keys(&b.path))
    }

    fn keys(self, path: &[u8]) -> impl Iterator<Item = Vec<u8>> {
        path.split(|&b| b == b'/')
            .map(move |name| match str::from_utf8(name) {
                Ok(name) => self.key(name).into_bytes(),
                Err(_) => name.to_vec(),
            })
    }
}
