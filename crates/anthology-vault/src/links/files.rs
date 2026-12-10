use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::path::{FilePath, Volume};
use super::target::path_in_vault;

#[derive(Debug, Clone)]
pub struct FileSet {
    volume: Volume,
    exact: HashSet<Arc<str>>,
    least: HashMap<String, FilePath>,
}

impl FileSet {
    pub fn new(volume: Volume, files: impl IntoIterator<Item = FilePath>) -> FileSet {
        let mut set = FileSet {
            volume,
            exact: HashSet::new(),
            least: HashMap::new(),
        };
        for file in files {
            if set.exact.insert(file.0.clone()) {
                set.least
                    .entry(volume.key(file.as_str()))
                    .and_modify(|least| {
                        if file < *least {
                            *least = file.clone();
                        }
                    })
                    .or_insert(file);
            }
        }
        set
    }

    pub fn volume(&self) -> Volume {
        self.volume
    }

    pub fn contains(&self, file: &FilePath) -> bool {
        self.exact.contains(&file.0)
    }

    pub fn iter(&self) -> impl Iterator<Item = FilePath> {
        self.exact.iter().map(|file| FilePath(file.clone()))
    }

    pub fn resolve(&self, note: &FilePath, raw: &[u8]) -> Option<FilePath> {
        self.pick(&path_in_vault(note, raw)?)
    }

    pub(super) fn pick(&self, wanted: &str) -> Option<FilePath> {
        match self.exact.get(wanted) {
            Some(file) => Some(FilePath(file.clone())),
            None => self.least.get(&self.volume.key(wanted)).cloned(),
        }
    }
}
