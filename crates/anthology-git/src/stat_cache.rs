use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt as UnixMetadataExt;
use std::path::Path;

use git2::Oid;
use serde::{Deserialize, Serialize};

use crate::error::GitError;

#[cfg(target_os = "macos")]
const SF_DATALESS: u32 = 0x4000_0000;

const NANOS_PER_SEC: i128 = 1_000_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DiskStat {
    pub mtime_ns: i128,
    pub ctime_ns: i128,
    pub size: u64,
    pub inode: u64,
    pub file_mode: u32,
    pub is_symlink: bool,
    pub is_dir: bool,
    pub online_only: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatCacheEntry {
    pub mtime_ns: i128,
    pub ctime_ns: i128,
    pub size: u64,
    pub inode: u64,
    pub file_mode: u32,
    pub blob_oid: String,
    pub recorded_at_ns: i128,
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatCache {
    entries: BTreeMap<String, StatCacheEntry>,
}

impl StatCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn load(path: &Path) -> Result<Self, GitError> {
        match fs::read(path) {
            Ok(bytes) => Ok(serde_json::from_slice(&bytes)?),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(Self::new()),
            Err(err) => Err(GitError::Io(err)),
        }
    }

    pub fn save(&self, path: &Path) -> Result<(), GitError> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let encoded = serde_json::to_vec(self)?;
        let tmp_name = format!(
            ".{}.tmp.{}",
            path.file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("stat_cache"),
            std::process::id()
        );
        let tmp_path = path.with_file_name(tmp_name);
        fs::write(&tmp_path, encoded)?;
        fs::rename(&tmp_path, path)?;
        Ok(())
    }

    pub fn lookup_clean(&self, path: &str, stat: &DiskStat) -> Option<(Oid, u32)> {
        let entry = self.entries.get(path)?;
        if entry.mtime_ns != stat.mtime_ns
            || entry.ctime_ns != stat.ctime_ns
            || entry.size != stat.size
            || entry.inode != stat.inode
            || entry.file_mode != stat.file_mode
        {
            return None;
        }
        if is_racy_clean(stat.mtime_ns, entry.recorded_at_ns) {
            return None;
        }
        let oid = Oid::from_str(&entry.blob_oid).ok()?;
        Some((oid, entry.file_mode))
    }

    pub fn insert(&mut self, path: String, entry: StatCacheEntry) {
        self.entries.insert(path, entry);
    }

    pub fn remove(&mut self, path: &str) {
        self.entries.remove(path);
    }

    pub fn get(&self, path: &str) -> Option<&StatCacheEntry> {
        self.entries.get(path)
    }

    pub fn paths(&self) -> impl Iterator<Item = &str> {
        self.entries.keys().map(String::as_str)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

pub fn is_racy_clean(mtime_ns: i128, recorded_at_ns: i128) -> bool {
    mtime_ns >= recorded_at_ns
        || mtime_ns.div_euclid(NANOS_PER_SEC) >= recorded_at_ns.div_euclid(NANOS_PER_SEC)
}

pub fn lstat_path(path: &Path) -> Result<Option<DiskStat>, GitError> {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(GitError::Io(err)),
    };
    let file_type = meta.file_type();
    let raw_mode = meta.mode();
    let file_mode = if raw_mode & 0o111 != 0 {
        0o100755
    } else {
        0o100644
    };
    let mtime_ns = i128::from(meta.mtime()) * NANOS_PER_SEC + i128::from(meta.mtime_nsec());
    let ctime_ns = i128::from(meta.ctime()) * NANOS_PER_SEC + i128::from(meta.ctime_nsec());
    let online_only = is_dataless(&meta);
    Ok(Some(DiskStat {
        mtime_ns,
        ctime_ns,
        size: meta.size(),
        inode: meta.ino(),
        file_mode,
        is_symlink: file_type.is_symlink(),
        is_dir: file_type.is_dir(),
        online_only,
    }))
}

#[cfg(target_os = "macos")]
fn is_dataless(meta: &fs::Metadata) -> bool {
    use std::os::macos::fs::MetadataExt as MacMetadataExt;
    meta.st_flags() & SF_DATALESS != 0
}

#[cfg(not(target_os = "macos"))]
fn is_dataless(_meta: &fs::Metadata) -> bool {
    false
}
