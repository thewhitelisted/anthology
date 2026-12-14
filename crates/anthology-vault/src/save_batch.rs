use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Seek, Write};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use rustix::fs::{Access, AtFlags, CWD, FileType, Stat, StatFs, accessat};

use crate::disk_guard::{
    DiskHash, GuardCheck, MetadataWarning, NotRestored, RestoreError, SaveConflict, SaveError,
    SaveOutcome, SaveStrategy, TempGuard, copy_metadata_fcopyfile, create_temp_file, io_save_err,
    map_open_save_error, open_create_new, open_read_nofollow, open_rw_nofollow, overwrite_strategy,
    parent_dir, read_all, require_regular, verify_disk_hash,
};
use crate::watcher::Meta;
use crate::watcher::disk::meta_of;

const DELETE_OK: Access = Access::from_bits_retain(1 << 12);
const ONE_FULL_FLUSH_COVERS_EARLIER_FSYNCS: [&str; 4] = ["apfs", "hfs", "msdos", "udf"];

pub trait Disk {
    fn open(&self, path: &Path) -> io::Result<File>;
    fn open_for_update(&self, path: &Path) -> io::Result<File>;
    fn create_new(&self, path: &Path) -> io::Result<File>;
    fn stat(&self, file: &File) -> io::Result<Stat>;
    fn file_system(&self, file: &File) -> io::Result<String>;
    fn may_replace(&self, path: &Path) -> io::Result<()>;
    fn read(&self, file: &mut File) -> io::Result<Vec<u8>>;
    fn empty(&self, file: &mut File) -> io::Result<()>;
    fn write(&self, file: &mut File, bytes: &[u8]) -> io::Result<()>;
    fn copy_metadata(&self, from: &File, to: &File) -> io::Result<()>;
    fn set_modified_now(&self, file: &File) -> io::Result<()>;
    fn fsync(&self, file: &File) -> io::Result<()>;
    fn full_flush(&self, file: &File) -> io::Result<()>;
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()>;
    fn remove(&self, path: &Path) -> io::Result<()>;
}

#[derive(Debug, Clone, Copy, Default)]
pub struct HostDisk;

impl Disk for HostDisk {
    fn open(&self, path: &Path) -> io::Result<File> {
        open_read_nofollow(path)
    }

    fn open_for_update(&self, path: &Path) -> io::Result<File> {
        open_rw_nofollow(path)
    }

    fn create_new(&self, path: &Path) -> io::Result<File> {
        open_create_new(path)
    }

    fn stat(&self, file: &File) -> io::Result<Stat> {
        Ok(rustix::fs::fstat(file)?)
    }

    fn file_system(&self, file: &File) -> io::Result<String> {
        Ok(file_system_name(&rustix::fs::fstatfs(file)?))
    }

    fn may_replace(&self, path: &Path) -> io::Result<()> {
        Ok(accessat(CWD, path, DELETE_OK, AtFlags::SYMLINK_NOFOLLOW)?)
    }

    fn read(&self, file: &mut File) -> io::Result<Vec<u8>> {
        file.rewind()?;
        read_all(file)
    }

    fn empty(&self, file: &mut File) -> io::Result<()> {
        file.rewind()?;
        file.set_len(0)
    }

    fn write(&self, file: &mut File, bytes: &[u8]) -> io::Result<()> {
        file.write_all(bytes)
    }

    fn copy_metadata(&self, from: &File, to: &File) -> io::Result<()> {
        copy_metadata_fcopyfile(from, to)
    }

    fn set_modified_now(&self, file: &File) -> io::Result<()> {
        #[allow(clippy::disallowed_methods)]
        let now = SystemTime::now();
        file.set_modified(now)
    }

    fn fsync(&self, file: &File) -> io::Result<()> {
        Ok(rustix::io::retry_on_intr(|| rustix::fs::fsync(file))?)
    }

    fn full_flush(&self, file: &File) -> io::Result<()> {
        file.sync_all()
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        fs::rename(from, to)
    }

    fn remove(&self, path: &Path) -> io::Result<()> {
        fs::remove_file(path)
    }
}

pub(crate) fn file_system_name(volume: &StatFs) -> String {
    volume
        .f_fstypename
        .iter()
        .take_while(|&&c| c != 0)
        .map(|&c| char::from(c as u8))
        .collect()
}

#[must_use = "a batch that is not flushed puts nothing in place"]
pub struct SaveBatch<'a, D: Disk> {
    disk: &'a D,
    saves: Vec<ReadySave<'a, D>>,
    unflushed: BTreeMap<i32, Unflushed>,
}

#[must_use = "a save that is not put in place is discarded"]
pub struct ReadySave<'a, D: Disk> {
    disk: &'a D,
    path: PathBuf,
    expected: DiskHash,
    bytes: &'a [u8],
    temp: Option<Temp<'a, D>>,
    warnings: Vec<MetadataWarning>,
}

struct Temp<'a, D: Disk> {
    guard: TempGuard<'a, D>,
    written: Meta,
}

struct Unflushed {
    device: i32,
    path: PathBuf,
    file: File,
}

impl<'a, D: Disk> SaveBatch<'a, D> {
    pub fn new(disk: &'a D) -> SaveBatch<'a, D> {
        SaveBatch {
            disk,
            saves: Vec::new(),
            unflushed: BTreeMap::new(),
        }
    }

    pub fn prepare(
        &mut self,
        path: &Path,
        expected: DiskHash,
        bytes: &'a [u8],
    ) -> Result<(), SaveError> {
        let disk = self.disk;
        self.prepare_with(path, expected, bytes, |from, to| {
            disk.copy_metadata(from, to)
        })
    }

    pub(crate) fn prepare_with(
        &mut self,
        path: &Path,
        expected: DiskHash,
        bytes: &'a [u8],
        copy_metadata: impl FnOnce(&File, &File) -> io::Result<()>,
    ) -> Result<(), SaveError> {
        let (save, unflushed) = prepare_save(self.disk, path, expected, bytes, copy_metadata)?;
        self.saves.push(save);
        if let Some(file) = unflushed {
            self.unflushed.insert(file.device, file);
        }
        Ok(())
    }

    pub fn flush(self) -> Result<Vec<ReadySave<'a, D>>, SaveError> {
        for file in self.unflushed.values() {
            self.disk
                .full_flush(&file.file)
                .map_err(|e| io_save_err(&file.path, e))?;
        }
        Ok(self.saves)
    }
}

impl<D: Disk> ReadySave<'_, D> {
    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn strategy(&self) -> SaveStrategy {
        match self.temp {
            Some(_) => SaveStrategy::Atomic,
            None => SaveStrategy::InPlaceHardLink,
        }
    }

    pub fn moved(&mut self, from: &Path, to: &Path) {
        rebase(&mut self.path, from, to);
        if let Some(temp) = &mut self.temp {
            rebase(temp.guard.path_mut(), from, to);
        }
    }

    pub fn put_in_place(self) -> Result<SaveOutcome, SaveError> {
        let (disk, path) = (self.disk, &self.path);
        let (mut note, stat) = open_note(disk, path, D::open)?;
        let replaced = self.temp.filter(|_| !has_other_links(&stat));
        let Some(mut temp) = replaced else {
            drop(note);
            return write_in_place(disk, path, self.expected, self.bytes);
        };
        read_expected(disk, path, &mut note, self.expected)?;
        disk.rename(temp.guard.path(), path)
            .map_err(|e| io_save_err(path, e))?;
        temp.guard.defuse();
        Ok(SaveOutcome {
            disk_hash: DiskHash::of_bytes(self.bytes),
            strategy: SaveStrategy::Atomic,
            warnings: self.warnings,
            written: Some(temp.written),
        })
    }
}

fn rebase(path: &mut PathBuf, from: &Path, to: &Path) {
    if let Ok(rest) = path.strip_prefix(from) {
        *path = to.iter().chain(rest).collect();
    }
}

fn has_other_links(stat: &Stat) -> bool {
    overwrite_strategy(u64::from(stat.st_nlink)) == SaveStrategy::InPlaceHardLink
}

fn open_note<D: Disk>(
    disk: &D,
    path: &Path,
    open: impl FnOnce(&D, &Path) -> io::Result<File>,
) -> Result<(File, Stat), SaveError> {
    let file = open(disk, path).map_err(|e| map_open_save_error(path, e))?;
    let stat = disk.stat(&file).map_err(|e| io_save_err(path, e))?;
    let file_type = FileType::from_raw_mode(stat.st_mode as rustix::fs::RawMode);
    require_regular(file_type).map_err(|kind| SaveError::NotRegularFile {
        path: path.to_path_buf(),
        kind,
    })?;
    if stat.st_nlink == 0 {
        return Err(SaveError::NotFound {
            path: path.to_path_buf(),
        });
    }
    Ok((file, stat))
}

fn read_expected<D: Disk>(
    disk: &D,
    path: &Path,
    note: &mut File,
    expected: DiskHash,
) -> Result<Vec<u8>, SaveError> {
    let disk_bytes = disk.read(note).map_err(|e| io_save_err(path, e))?;
    match verify_disk_hash(expected, &disk_bytes) {
        GuardCheck::Match => Ok(disk_bytes),
        GuardCheck::Mismatch { expected, actual } => {
            Err(SaveError::Conflict(Box::new(SaveConflict {
                path: path.to_path_buf(),
                expected,
                actual,
                disk_bytes,
            })))
        }
    }
}

fn prepare_save<'a, D, F>(
    disk: &'a D,
    path: &Path,
    expected: DiskHash,
    bytes: &'a [u8],
    copy_metadata: F,
) -> Result<(ReadySave<'a, D>, Option<Unflushed>), SaveError>
where
    D: Disk,
    F: FnOnce(&File, &File) -> io::Result<()>,
{
    let parent = parent_dir(path)?;
    let (mut note, stat) = open_note(disk, path, D::open)?;
    read_expected(disk, path, &mut note, expected)?;
    let mut save = ReadySave {
        disk,
        path: path.to_path_buf(),
        expected,
        bytes,
        temp: None,
        warnings: Vec::new(),
    };
    if has_other_links(&stat) {
        disk.open_for_update(path)
            .map_err(|e| map_open_save_error(path, e))?;
        return Ok((save, None));
    }
    disk.may_replace(path)
        .map_err(|e| map_open_save_error(path, e))?;
    let (mut file, temp) = create_temp_file(disk, parent).map_err(|e| io_save_err(path, e))?;
    let temp_err = |e| io_save_err(temp.path(), e);
    disk.write(&mut file, bytes).map_err(temp_err)?;
    if let Err(source) = copy_metadata(&note, &file) {
        save.warnings.push(MetadataWarning {
            path: path.to_path_buf(),
            source,
        });
    }
    let _ = disk.set_modified_now(&file);
    let stat = disk.stat(&file).map_err(temp_err)?;
    let written = meta_of(&stat).ok_or_else(|| temp_err(io::ErrorKind::InvalidData.into()))?;
    let shares_flush = disk
        .file_system(&file)
        .is_ok_and(|name| ONE_FULL_FLUSH_COVERS_EARLIER_FSYNCS.contains(&name.as_str()));
    let unflushed = if shares_flush {
        disk.fsync(&file).map_err(temp_err)?;
        Some(Unflushed {
            device: stat.st_dev,
            path: temp.path().to_path_buf(),
            file,
        })
    } else {
        disk.full_flush(&file).map_err(temp_err)?;
        None
    };
    save.temp = Some(Temp {
        guard: temp,
        written,
    });
    Ok((save, unflushed))
}

fn write_in_place<D: Disk>(
    disk: &D,
    path: &Path,
    expected: DiskHash,
    bytes: &[u8],
) -> Result<SaveOutcome, SaveError> {
    let (mut note, _) = open_note(disk, path, D::open_for_update)?;
    let old_text = read_expected(disk, path, &mut note, expected)?;
    disk.empty(&mut note).map_err(|e| io_save_err(path, e))?;
    if let Err(source) = fill(disk, &mut note, bytes) {
        return Err(match restore(disk, &mut note, bytes, &old_text) {
            Ok(()) => io_save_err(path, source),
            Err(reason) => SaveError::NotRestored(Box::new(NotRestored {
                path: path.to_path_buf(),
                source,
                reason,
                old_text,
            })),
        });
    }
    let mut warnings = Vec::new();
    let read = disk
        .stat(&note)
        .and_then(|stat| meta_of(&stat).ok_or_else(|| io::Error::from(io::ErrorKind::InvalidData)));
    let written = match read {
        Ok(meta) => Some(meta),
        Err(source) => {
            warnings.push(MetadataWarning {
                path: path.to_path_buf(),
                source,
            });
            None
        }
    };
    Ok(SaveOutcome {
        disk_hash: DiskHash::of_bytes(bytes),
        strategy: SaveStrategy::InPlaceHardLink,
        warnings,
        written,
    })
}

fn fill<D: Disk>(disk: &D, emptied: &mut File, bytes: &[u8]) -> io::Result<()> {
    disk.write(emptied, bytes)?;
    disk.full_flush(emptied)
}

fn restore<D: Disk>(
    disk: &D,
    note: &mut File,
    bytes: &[u8],
    old_text: &[u8],
) -> Result<(), RestoreError> {
    let written = usize::try_from(note.stream_position()?).map_err(io::Error::other)?;
    if bytes.get(..written) != Some(disk.read(note)?.as_slice()) {
        return Err(RestoreError::ChangedMeanwhile);
    }
    disk.empty(note)?;
    fill(disk, note, old_text)?;
    if disk.stat(note)?.st_nlink == 0 {
        return Err(RestoreError::Deleted);
    }
    if disk.read(note)? != old_text {
        return Err(RestoreError::ChangedMeanwhile);
    }
    Ok(())
}
