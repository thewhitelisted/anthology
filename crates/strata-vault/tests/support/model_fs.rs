use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io;
use std::path::{Path, PathBuf};

use strata_vault::watcher::disk::{Fail, Spelled, Volume};
use strata_vault::watcher::{FsView, Kind, Meta, Observed};
use unicode_normalization::UnicodeNormalization;

pub fn fold_name(name: &str) -> String {
    caseless::default_case_fold_str(&name.nfd().collect::<String>())
        .nfc()
        .collect()
}

pub fn fold(path: &Path) -> String {
    path.components()
        .map(|c| fold_name(&c.as_os_str().to_string_lossy()))
        .collect::<Vec<_>>()
        .join("/")
}

#[derive(Debug, Clone, Default)]
pub struct ModelFs {
    pub entries: BTreeMap<PathBuf, Meta>,
    pub volfs: bool,
    pub located: Option<BTreeMap<u64, PathBuf>>,
    pub racy: bool,
    pub no_real_path: bool,
    pub case_sensitive: bool,
}

impl ModelFs {
    fn key(&self, rel: &Path) -> String {
        if self.case_sensitive {
            rel.to_string_lossy().nfc().collect()
        } else {
            fold(rel)
        }
    }

    pub fn find(&self, rel: &Path) -> Option<(PathBuf, Meta)> {
        let key = self.key(rel);
        self.entries
            .iter()
            .find(|(p, _)| self.key(p) == key)
            .map(|(p, m)| (p.clone(), *m))
    }

    fn is_dir(&self, rel: &Path) -> bool {
        rel.as_os_str().is_empty() || matches!(self.find(rel), Some((_, m)) if m.kind == Kind::Dir)
    }

    fn reachable(&self, rel: &Path) -> bool {
        rel.ancestors().skip(1).all(|a| self.is_dir(a))
    }

    fn resolve(&self, rel: &Path) -> Option<(PathBuf, Meta)> {
        if self.reachable(rel) {
            self.find(rel)
        } else {
            None
        }
    }
}

impl Volume for &ModelFs {
    fn lstat(&self, rel: &Path) -> Result<Meta, Fail> {
        self.resolve(rel).map(|(_, m)| m).ok_or(Fail::Absent)
    }

    fn read_dir(&self, dir: &Path) -> Result<(PathBuf, Vec<(OsString, Meta)>), Fail> {
        let exact = if dir.as_os_str().is_empty() {
            PathBuf::new()
        } else {
            match self.resolve(dir) {
                Some((exact, m)) if m.kind == Kind::Dir => exact,
                _ => return Err(Fail::Absent),
            }
        };
        let children = self
            .entries
            .iter()
            .filter(|(p, _)| p.parent() == Some(exact.as_path()))
            .filter_map(|(p, m)| Some((p.file_name()?.to_os_string(), *m)))
            .collect();
        Ok((exact, children))
    }

    fn real_path(&self, rel: &Path) -> Option<PathBuf> {
        if self.no_real_path {
            return None;
        }
        let (exact, meta) = self.resolve(rel)?;
        if self.racy && meta.kind == Kind::File {
            return self
                .entries
                .iter()
                .find(|(_, m)| m.ino == meta.ino)
                .map(|(p, _)| p.clone());
        }
        Some(exact)
    }

    fn by_ino(&self, ino: u64) -> Option<PathBuf> {
        if let Some(table) = &self.located {
            return table.get(&ino).cloned();
        }
        if !self.volfs {
            return None;
        }
        self.entries
            .iter()
            .find(|(_, m)| m.ino == ino)
            .map(|(p, _)| p.clone())
    }

    fn fold(&self, rel: &Path) -> String {
        self.key(rel)
    }
}

impl FsView for ModelFs {
    fn observe(&self, rel: &Path) -> Observed {
        Spelled(self).observe(rel)
    }

    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, io::ErrorKind> {
        Spelled(self).list(dir)
    }

    fn locate(&self, ino: u64) -> Option<PathBuf> {
        Spelled(self).locate(ino)
    }

    fn fold(&self, rel: &Path) -> String {
        Spelled(self).fold(rel)
    }
}
