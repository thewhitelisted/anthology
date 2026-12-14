use std::ffi::OsStr;
use std::fs::OpenOptions;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::OpenOptionsExt;
use std::path::PathBuf;

use rustix::fs::fstat;

use super::{Content, Meta, Path, View};
use crate::watcher::disk::{lstat_meta, meta_of};

const READ_FLAGS: i32 = libc::O_NOFOLLOW_ANY | libc::O_CLOEXEC | libc::O_NONBLOCK;

#[derive(Debug, Clone)]
pub struct Files {
    root: PathBuf,
}

impl Files {
    pub fn new(root: impl Into<PathBuf>) -> Files {
        Files { root: root.into() }
    }

    pub fn absolute(&self, p: &Path) -> PathBuf {
        let mut out = self.root.clone();
        for name in p.iter() {
            out.push(OsStr::from_bytes(name));
        }
        out
    }
}

impl View for Files {
    fn read(&self, p: &Path, expected: &Meta) -> Option<Content> {
        if p.is_empty() || expected.online_only {
            return None;
        }
        let at = self.absolute(p);
        let mut file = OpenOptions::new()
            .read(true)
            .custom_flags(READ_FLAGS)
            .open(&at)
            .ok()?;
        let opened = meta_of(&fstat(&file).ok()?)?;
        if opened != *expected {
            return None;
        }
        let mut bytes = Vec::with_capacity(usize::try_from(expected.size).ok()?);
        file.read_to_end(&mut bytes).ok()?;
        let after = meta_of(&fstat(&file).ok()?)?;
        (after == *expected && lstat_meta(&at)? == *expected).then(|| Content::from(bytes))
    }
}
