use std::cell::{Cell, RefCell};
use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};

use anthology_vault::save_batch::{Disk, HostDisk};
use rustix::fs::Stat;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Call {
    Open(PathBuf),
    OpenForUpdate(PathBuf),
    CreateNew(PathBuf),
    Stat,
    FileSystem,
    MayReplace(PathBuf),
    Read,
    Empty,
    Write,
    CopyMetadata,
    SetModified,
    Fsync,
    FullFlush,
    Rename(PathBuf, PathBuf),
    Remove(PathBuf),
}

type Script<'s> = Box<dyn FnMut(usize, &Call) -> io::Result<()> + 's>;

pub struct ScriptedDisk<'s> {
    pub calls: RefCell<Vec<Call>>,
    pub written_by_a_failing_write: Cell<fn(usize) -> usize>,
    script: RefCell<Script<'s>>,
}

impl<'s> ScriptedDisk<'s> {
    pub fn new(script: impl FnMut(usize, &Call) -> io::Result<()> + 's) -> ScriptedDisk<'s> {
        ScriptedDisk {
            calls: RefCell::default(),
            written_by_a_failing_write: Cell::new(|len| len / 2),
            script: RefCell::new(Box::new(script)),
        }
    }

    pub fn into_calls(self) -> Vec<Call> {
        self.calls.into_inner()
    }

    fn before(&self, call: Call) -> io::Result<()> {
        let number = self.calls.borrow().len();
        self.calls.borrow_mut().push(call.clone());
        (self.script.borrow_mut())(number, &call)
    }
}

impl Disk for ScriptedDisk<'_> {
    fn open(&self, path: &Path) -> io::Result<File> {
        self.before(Call::Open(path.to_path_buf()))?;
        HostDisk.open(path)
    }

    fn open_for_update(&self, path: &Path) -> io::Result<File> {
        self.before(Call::OpenForUpdate(path.to_path_buf()))?;
        HostDisk.open_for_update(path)
    }

    fn create_new(&self, path: &Path) -> io::Result<File> {
        self.before(Call::CreateNew(path.to_path_buf()))?;
        HostDisk.create_new(path)
    }

    fn stat(&self, file: &File) -> io::Result<Stat> {
        self.before(Call::Stat)?;
        HostDisk.stat(file)
    }

    fn file_system(&self, file: &File) -> io::Result<String> {
        self.before(Call::FileSystem)?;
        HostDisk.file_system(file)
    }

    fn may_replace(&self, path: &Path) -> io::Result<()> {
        self.before(Call::MayReplace(path.to_path_buf()))?;
        HostDisk.may_replace(path)
    }

    fn read(&self, file: &mut File) -> io::Result<Vec<u8>> {
        self.before(Call::Read)?;
        HostDisk.read(file)
    }

    fn empty(&self, file: &mut File) -> io::Result<()> {
        self.before(Call::Empty)?;
        HostDisk.empty(file)
    }

    fn write(&self, file: &mut File, bytes: &[u8]) -> io::Result<()> {
        if let Err(error) = self.before(Call::Write) {
            let written = self.written_by_a_failing_write.get()(bytes.len());
            HostDisk.write(file, &bytes[..written])?;
            return Err(error);
        }
        HostDisk.write(file, bytes)
    }

    fn copy_metadata(&self, from: &File, to: &File) -> io::Result<()> {
        self.before(Call::CopyMetadata)?;
        HostDisk.copy_metadata(from, to)
    }

    fn set_modified_now(&self, file: &File) -> io::Result<()> {
        self.before(Call::SetModified)?;
        HostDisk.set_modified_now(file)
    }

    fn fsync(&self, _: &File) -> io::Result<()> {
        self.before(Call::Fsync)
    }

    fn full_flush(&self, _: &File) -> io::Result<()> {
        self.before(Call::FullFlush)
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.before(Call::Rename(from.to_path_buf(), to.to_path_buf()))?;
        HostDisk.rename(from, to)
    }

    fn remove(&self, path: &Path) -> io::Result<()> {
        self.before(Call::Remove(path.to_path_buf()))?;
        HostDisk.remove(path)
    }
}
