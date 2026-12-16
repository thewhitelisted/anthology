use std::ffi::OsStr;
use std::fs::{File, OpenOptions};
use std::io::{self, Read};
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
    pub fn new(root: impl AsRef<std::path::Path>) -> io::Result<Files> {
        Ok(Files {
            root: std::fs::canonicalize(root)?,
        })
    }

    pub fn absolute(&self, p: &Path) -> PathBuf {
        let mut out = self.root.clone();
        for name in p.iter() {
            out.push(OsStr::from_bytes(name));
        }
        out
    }
}

trait Opened {
    fn stat(&self) -> Option<Meta>;
    fn read_all(&mut self, into: &mut Vec<u8>) -> Option<()>;
}

impl Opened for File {
    fn stat(&self) -> Option<Meta> {
        meta_of(&fstat(self).ok()?)
    }

    fn read_all(&mut self, into: &mut Vec<u8>) -> Option<()> {
        self.read_to_end(into).ok().map(|_| ())
    }
}

fn checked(
    file: &mut impl Opened,
    expected: &Meta,
    at_path: impl FnOnce() -> Option<Meta>,
) -> Option<Content> {
    if file.stat()? != *expected {
        return None;
    }
    let mut bytes = Vec::with_capacity(usize::try_from(expected.size).ok()?);
    file.read_all(&mut bytes)?;
    (file.stat()? == *expected && at_path()? == *expected).then(|| Content::from(bytes))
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
        checked(&mut file, expected, || lstat_meta(&at))
    }
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};
    use std::collections::VecDeque;

    use super::*;
    use crate::index::Kind;

    const M: Meta = Meta {
        ino: 4,
        kind: Kind::File,
        size: 3,
        mtime_ns: 10,
        ctime_ns: 10,
        online_only: false,
    };

    const LATER: Meta = Meta {
        mtime_ns: 11,
        ctime_ns: 11,
        ..M
    };

    struct Fake {
        stats: RefCell<VecDeque<Option<Meta>>>,
        read: Cell<bool>,
        fails: bool,
    }

    impl Fake {
        fn new(stats: &[Option<Meta>]) -> Fake {
            Fake {
                stats: RefCell::new(stats.iter().copied().collect()),
                read: Cell::new(false),
                fails: false,
            }
        }
    }

    impl Opened for Fake {
        fn stat(&self) -> Option<Meta> {
            self.stats
                .borrow_mut()
                .pop_front()
                .expect("asked for no more stats than scripted")
        }

        fn read_all(&mut self, into: &mut Vec<u8>) -> Option<()> {
            self.read.set(true);
            into.extend_from_slice(b"abc");
            (!self.fails).then_some(())
        }
    }

    #[test]
    fn content_is_returned_when_every_stat_is_the_expected_one() {
        let mut file = Fake::new(&[Some(M), Some(M)]);
        assert_eq!(
            checked(&mut file, &M, || Some(M)).as_deref(),
            Some(&b"abc"[..])
        );
    }

    #[test]
    fn a_file_with_another_stat_is_not_read() {
        let mut file = Fake::new(&[Some(LATER)]);
        assert_eq!(checked(&mut file, &M, || Some(M)), None);
        assert!(!file.read.get());
        let mut file = Fake::new(&[None]);
        assert_eq!(checked(&mut file, &M, || Some(M)), None);
        assert!(!file.read.get());
    }

    #[test]
    fn a_file_that_changes_while_it_is_read_gives_nothing() {
        let mut file = Fake::new(&[Some(M), Some(LATER)]);
        assert_eq!(checked(&mut file, &M, || Some(M)), None);
        assert!(file.read.get());
        let mut file = Fake::new(&[Some(M), None]);
        assert_eq!(checked(&mut file, &M, || Some(M)), None);
    }

    #[test]
    fn a_path_that_names_another_file_after_the_read_gives_nothing() {
        let mut file = Fake::new(&[Some(M), Some(M)]);
        assert_eq!(checked(&mut file, &M, || Some(LATER)), None);
        let mut file = Fake::new(&[Some(M), Some(M)]);
        assert_eq!(checked(&mut file, &M, || None), None);
    }

    #[test]
    fn a_failed_read_gives_nothing() {
        let mut file = Fake::new(&[Some(M), Some(M)]);
        file.fails = true;
        assert_eq!(checked(&mut file, &M, || Some(M)), None);
    }
}
