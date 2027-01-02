use std::convert::Infallible;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryKind {
    File,
    Symlink,
    Directory,
    Deleted,
}

pub trait DirtyEntry {
    fn rel_path(&self) -> &str;
    fn kind(&self) -> EntryKind;
    fn is_online_only(&self) -> bool;

    fn is_symlink(&self) -> bool {
        self.kind() == EntryKind::Symlink
    }
}

impl<T: DirtyEntry + ?Sized> DirtyEntry for &T {
    fn rel_path(&self) -> &str {
        (*self).rel_path()
    }

    fn kind(&self) -> EntryKind {
        (*self).kind()
    }

    fn is_online_only(&self) -> bool {
        (*self).is_online_only()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirtyPath {
    rel_path: String,
    kind: EntryKind,
    online_only: bool,
}

impl DirtyPath {
    pub fn file(rel_path: impl Into<String>) -> Self {
        Self {
            rel_path: rel_path.into(),
            kind: EntryKind::File,
            online_only: false,
        }
    }

    pub fn deleted(rel_path: impl Into<String>) -> Self {
        Self {
            rel_path: rel_path.into(),
            kind: EntryKind::Deleted,
            online_only: false,
        }
    }

    pub fn symlink(rel_path: impl Into<String>) -> Self {
        Self {
            rel_path: rel_path.into(),
            kind: EntryKind::Symlink,
            online_only: false,
        }
    }

    pub fn directory(rel_path: impl Into<String>) -> Self {
        Self {
            rel_path: rel_path.into(),
            kind: EntryKind::Directory,
            online_only: false,
        }
    }

    pub fn online_only(rel_path: impl Into<String>) -> Self {
        Self {
            rel_path: rel_path.into(),
            kind: EntryKind::File,
            online_only: true,
        }
    }
}

impl DirtyEntry for DirtyPath {
    fn rel_path(&self) -> &str {
        &self.rel_path
    }

    fn kind(&self) -> EntryKind {
        self.kind
    }

    fn is_online_only(&self) -> bool {
        self.online_only
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileVersionRecord {
    pub path: String,
    pub commit_oid: String,
    pub blob_oid: String,
    pub timestamp: i64,
    #[serde(default)]
    pub restore_point: bool,
}

pub trait VersionSink {
    type Error: std::error::Error + Send + Sync + 'static;

    fn record_commit(
        &mut self,
        versions: &[FileVersionRecord],
        parent: Option<&str>,
        commit: &str,
    ) -> Result<(), Self::Error>;

    fn replace_all(
        &mut self,
        versions: &[FileVersionRecord],
        tip: Option<&str>,
    ) -> Result<(), Self::Error>;
}

#[derive(Debug, Default, Clone, Copy)]
pub struct NoopVersionSink;

impl VersionSink for NoopVersionSink {
    type Error = Infallible;

    fn record_commit(
        &mut self,
        _: &[FileVersionRecord],
        _: Option<&str>,
        _: &str,
    ) -> Result<(), Self::Error> {
        Ok(())
    }

    fn replace_all(&mut self, _: &[FileVersionRecord], _: Option<&str>) -> Result<(), Self::Error> {
        Ok(())
    }
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct MemoryVersionSink {
    records: Vec<FileVersionRecord>,
}

impl MemoryVersionSink {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn records(&self) -> &[FileVersionRecord] {
        &self.records
    }

    pub fn records_for_path(&self, path: &str) -> Vec<&FileVersionRecord> {
        self.records
            .iter()
            .filter(|record| record.path == path)
            .collect()
    }
}

impl VersionSink for MemoryVersionSink {
    type Error = Infallible;

    fn record_commit(
        &mut self,
        versions: &[FileVersionRecord],
        _: Option<&str>,
        _: &str,
    ) -> Result<(), Self::Error> {
        self.records.extend_from_slice(versions);
        Ok(())
    }

    fn replace_all(
        &mut self,
        versions: &[FileVersionRecord],
        _: Option<&str>,
    ) -> Result<(), Self::Error> {
        self.records = versions.to_vec();
        Ok(())
    }
}
