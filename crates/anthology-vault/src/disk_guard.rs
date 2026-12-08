use std::fmt::{self, Write as _};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use rustix::fs::{FileType, fstat};
use thiserror::Error;

use crate::watcher::disk::Volume;
use crate::watcher::{OwnWrites, WatchError, Watcher, is_ignored, is_vault_relative};

const READ_OPEN_FLAGS: i32 = libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC;
const CREATE_OPEN_FLAGS: i32 = libc::O_NOFOLLOW | libc::O_CLOEXEC;
const TEMP_ATTEMPTS: usize = 16;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DiskHash([u8; 32]);

impl DiskHash {
    pub fn of_bytes(bytes: &[u8]) -> DiskHash {
        DiskHash(*blake3::hash(bytes).as_bytes())
    }

    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn from_bytes(bytes: [u8; 32]) -> DiskHash {
        DiskHash(bytes)
    }

    pub fn to_hex(&self) -> String {
        let mut out = String::with_capacity(64);
        for byte in self.0 {
            let _ = write!(&mut out, "{byte:02x}");
        }
        out
    }
}

impl fmt::Display for DiskHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

impl fmt::Debug for DiskHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DiskHash({})", self.to_hex())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NonRegularKind {
    Symlink,
    Directory,
    Other,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuardCheck {
    Match,
    Mismatch {
        expected: DiskHash,
        actual: DiskHash,
    },
}

pub fn verify_disk_hash(expected: DiskHash, disk_bytes: &[u8]) -> GuardCheck {
    let actual = DiskHash::of_bytes(disk_bytes);
    if actual == expected {
        GuardCheck::Match
    } else {
        GuardCheck::Mismatch { expected, actual }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SaveStrategy {
    Atomic,
    InPlaceHardLink,
    CreateNew,
}

pub fn overwrite_strategy(link_count: u64) -> SaveStrategy {
    if link_count > 1 {
        SaveStrategy::InPlaceHardLink
    } else {
        SaveStrategy::Atomic
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardedRead {
    pub bytes: Vec<u8>,
    pub disk_hash: DiskHash,
    pub link_count: u64,
}

#[derive(Debug)]
pub struct MetadataWarning {
    pub path: PathBuf,
    pub source: io::Error,
}

#[derive(Debug)]
pub struct SaveOutcome {
    pub disk_hash: DiskHash,
    pub strategy: SaveStrategy,
    pub warnings: Vec<MetadataWarning>,
}

#[derive(Debug, Error)]
pub enum ReadError {
    #[error("{path} is not a regular file ({kind:?})")]
    NotRegularFile { path: PathBuf, kind: NonRegularKind },
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SaveConflict {
    pub path: PathBuf,
    pub expected: DiskHash,
    pub actual: DiskHash,
    pub disk_bytes: Vec<u8>,
}

#[derive(Debug, Error)]
pub enum SaveError {
    #[error(
        "{} was modified on disk (expected {}, found {})",
        .0.path.display(),
        .0.expected,
        .0.actual
    )]
    Conflict(Box<SaveConflict>),
    #[error("{path} does not exist")]
    NotFound { path: PathBuf },
    #[error("{path} already exists")]
    AlreadyExists { path: PathBuf },
    #[error("{path} is not a regular file ({kind:?})")]
    NotRegularFile { path: PathBuf, kind: NonRegularKind },
    #[error("{path} has no parent directory")]
    NoParentDir { path: PathBuf },
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
    #[error("watcher echo suppression failed for {path}: {source}")]
    Watcher {
        path: PathBuf,
        source: Box<WatchError>,
    },
}

fn require_regular(file_type: FileType) -> Result<(), NonRegularKind> {
    match file_type {
        FileType::RegularFile => Ok(()),
        FileType::Directory => Err(NonRegularKind::Directory),
        FileType::Symlink => Err(NonRegularKind::Symlink),
        _ => Err(NonRegularKind::Other),
    }
}

fn parent_dir(path: &Path) -> Result<&Path, SaveError> {
    match path.parent() {
        None => Err(SaveError::NoParentDir {
            path: path.to_path_buf(),
        }),
        Some(parent) if parent.as_os_str().is_empty() => Ok(Path::new(".")),
        Some(parent) => Ok(parent),
    }
}

fn open_read_nofollow(path: &Path) -> Result<File, io::Error> {
    OpenOptions::new()
        .read(true)
        .custom_flags(READ_OPEN_FLAGS)
        .open(path)
}

fn open_rw_nofollow(path: &Path) -> Result<File, io::Error> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .custom_flags(READ_OPEN_FLAGS)
        .open(path)
}

fn map_open_read_error(path: &Path, source: io::Error) -> ReadError {
    match source.raw_os_error() {
        Some(libc::ELOOP) => ReadError::NotRegularFile {
            path: path.to_path_buf(),
            kind: NonRegularKind::Symlink,
        },
        _ => ReadError::Io {
            path: path.to_path_buf(),
            source,
        },
    }
}

fn map_open_save_error(path: &Path, source: io::Error) -> SaveError {
    match source.raw_os_error() {
        Some(libc::ENOENT) => SaveError::NotFound {
            path: path.to_path_buf(),
        },
        Some(libc::EEXIST) => SaveError::AlreadyExists {
            path: path.to_path_buf(),
        },
        Some(libc::ELOOP) => SaveError::NotRegularFile {
            path: path.to_path_buf(),
            kind: NonRegularKind::Symlink,
        },
        Some(libc::EISDIR) => SaveError::NotRegularFile {
            path: path.to_path_buf(),
            kind: NonRegularKind::Directory,
        },
        _ => SaveError::Io {
            path: path.to_path_buf(),
            source,
        },
    }
}

fn io_read_err(path: &Path, source: io::Error) -> ReadError {
    ReadError::Io {
        path: path.to_path_buf(),
        source,
    }
}

fn io_save_err(path: &Path, source: io::Error) -> SaveError {
    SaveError::Io {
        path: path.to_path_buf(),
        source,
    }
}

fn read_all(file: &mut File) -> Result<Vec<u8>, io::Error> {
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

pub fn read_guarded(path: &Path) -> Result<GuardedRead, ReadError> {
    let mut file = open_read_nofollow(path).map_err(|e| map_open_read_error(path, e))?;
    let stat = fstat(&file).map_err(|e| io_read_err(path, e.into()))?;
    let file_type = FileType::from_raw_mode(stat.st_mode as rustix::fs::RawMode);
    require_regular(file_type).map_err(|kind| ReadError::NotRegularFile {
        path: path.to_path_buf(),
        kind,
    })?;
    let bytes = read_all(&mut file).map_err(|e| io_read_err(path, e))?;
    let disk_hash = DiskHash::of_bytes(&bytes);
    Ok(GuardedRead {
        bytes,
        disk_hash,
        link_count: u64::from(stat.st_nlink),
    })
}

fn temp_file_name(random: [u8; 16]) -> String {
    let mut name = String::with_capacity(".anthology-tmp-".len() + 32);
    name.push_str(".anthology-tmp-");
    for byte in random {
        let _ = write!(&mut name, "{byte:02x}");
    }
    name
}

#[derive(Debug)]
struct TempGuard {
    path: PathBuf,
    armed: bool,
}

impl TempGuard {
    fn new(path: PathBuf) -> TempGuard {
        TempGuard { path, armed: true }
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn defuse(&mut self) {
        self.armed = false;
    }
}

impl Drop for TempGuard {
    fn drop(&mut self) {
        if self.armed {
            let _ = fs::remove_file(&self.path);
        }
    }
}

fn create_temp_file(dir: &Path) -> Result<(File, TempGuard), io::Error> {
    create_temp_file_with(dir, |buf| {
        getrandom::fill(buf).map_err(|e| io::Error::other(e.to_string()))
    })
}

fn create_temp_file_with<F>(dir: &Path, mut fill: F) -> Result<(File, TempGuard), io::Error>
where
    F: FnMut(&mut [u8; 16]) -> io::Result<()>,
{
    for _ in 0..TEMP_ATTEMPTS {
        let mut random = [0u8; 16];
        fill(&mut random)?;
        let candidate = dir.join(temp_file_name(random));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .custom_flags(CREATE_OPEN_FLAGS)
            .open(&candidate)
        {
            Ok(file) => return Ok((file, TempGuard::new(candidate))),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(err) => return Err(err),
        }
    }
    Err(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "failed to allocate unique temporary file",
    ))
}

#[allow(unsafe_code)]
fn copy_metadata_fcopyfile(src: &File, dst: &File) -> io::Result<()> {
    let rc = {
        // SAFETY: Both `src` and `dst` are borrowed open `std::fs::File` handles that remain valid for the entire `fcopyfile` call, and a null `copyfile_state_t` is explicitly permitted by `fcopyfile(3)`.
        unsafe {
            libc::fcopyfile(
                src.as_raw_fd(),
                dst.as_raw_fd(),
                std::ptr::null_mut(),
                libc::COPYFILE_METADATA,
            )
        }
    };
    if rc == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

pub fn save_guarded(
    path: &Path,
    expected: DiskHash,
    bytes: &[u8],
) -> Result<SaveOutcome, SaveError> {
    save_guarded_with(path, expected, bytes, copy_metadata_fcopyfile)
}

pub fn save_guarded_with<F>(
    path: &Path,
    expected: DiskHash,
    bytes: &[u8],
    copy_metadata: F,
) -> Result<SaveOutcome, SaveError>
where
    F: FnOnce(&File, &File) -> io::Result<()>,
{
    let parent = parent_dir(path)?;
    let src_file = open_read_nofollow(path).map_err(|e| map_open_save_error(path, e))?;
    let stat = fstat(&src_file).map_err(|e| io_save_err(path, e.into()))?;
    let file_type = FileType::from_raw_mode(stat.st_mode as rustix::fs::RawMode);
    require_regular(file_type).map_err(|kind| SaveError::NotRegularFile {
        path: path.to_path_buf(),
        kind,
    })?;
    let link_count = u64::from(stat.st_nlink);
    if link_count == 0 {
        return Err(SaveError::NotFound {
            path: path.to_path_buf(),
        });
    }
    match overwrite_strategy(link_count) {
        SaveStrategy::InPlaceHardLink => {
            drop(src_file);
            save_in_place_hard_link(path, expected, bytes)
        }
        SaveStrategy::Atomic | SaveStrategy::CreateNew => {
            save_atomic(path, parent, src_file, expected, bytes, copy_metadata)
        }
    }
}

fn save_atomic<F>(
    path: &Path,
    parent: &Path,
    mut src_file: File,
    expected: DiskHash,
    bytes: &[u8],
    copy_metadata: F,
) -> Result<SaveOutcome, SaveError>
where
    F: FnOnce(&File, &File) -> io::Result<()>,
{
    let disk_bytes = read_all(&mut src_file).map_err(|e| io_save_err(path, e))?;
    if let GuardCheck::Mismatch { expected, actual } = verify_disk_hash(expected, &disk_bytes) {
        return Err(SaveError::Conflict(Box::new(SaveConflict {
            path: path.to_path_buf(),
            expected,
            actual,
            disk_bytes,
        })));
    }
    let (mut tmp_file, mut guard) = create_temp_file(parent).map_err(|e| io_save_err(path, e))?;
    tmp_file
        .write_all(bytes)
        .map_err(|e| io_save_err(guard.path(), e))?;
    let mut warnings = Vec::new();
    if let Err(source) = copy_metadata(&src_file, &tmp_file) {
        warnings.push(MetadataWarning {
            path: path.to_path_buf(),
            source,
        });
    }
    #[allow(clippy::disallowed_methods)]
    let saved_at = SystemTime::now();
    let _ = tmp_file.set_modified(saved_at);
    tmp_file
        .sync_all()
        .map_err(|e| io_save_err(guard.path(), e))?;
    drop(tmp_file);
    drop(src_file);
    fs::rename(guard.path(), path).map_err(|e| io_save_err(path, e))?;
    guard.defuse();
    Ok(SaveOutcome {
        disk_hash: DiskHash::of_bytes(bytes),
        strategy: SaveStrategy::Atomic,
        warnings,
    })
}

fn save_in_place_hard_link(
    path: &Path,
    expected: DiskHash,
    bytes: &[u8],
) -> Result<SaveOutcome, SaveError> {
    let mut rw_file = open_rw_nofollow(path).map_err(|e| map_open_save_error(path, e))?;
    let stat = fstat(&rw_file).map_err(|e| io_save_err(path, e.into()))?;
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
    let disk_bytes = read_all(&mut rw_file).map_err(|e| io_save_err(path, e))?;
    if let GuardCheck::Mismatch { expected, actual } = verify_disk_hash(expected, &disk_bytes) {
        return Err(SaveError::Conflict(Box::new(SaveConflict {
            path: path.to_path_buf(),
            expected,
            actual,
            disk_bytes,
        })));
    }
    rw_file.set_len(0).map_err(|e| io_save_err(path, e))?;
    rw_file
        .seek(SeekFrom::Start(0))
        .map_err(|e| io_save_err(path, e))?;
    rw_file.write_all(bytes).map_err(|e| io_save_err(path, e))?;
    rw_file.sync_all().map_err(|e| io_save_err(path, e))?;
    Ok(SaveOutcome {
        disk_hash: DiskHash::of_bytes(bytes),
        strategy: SaveStrategy::InPlaceHardLink,
        warnings: Vec::new(),
    })
}

pub fn save_new(path: &Path, bytes: &[u8]) -> Result<SaveOutcome, SaveError> {
    let _ = parent_dir(path)?;
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .custom_flags(CREATE_OPEN_FLAGS)
        .open(path)
        .map_err(|e| map_open_save_error(path, e))?;
    let mut guard = TempGuard::new(path.to_path_buf());
    file.write_all(bytes).map_err(|e| io_save_err(path, e))?;
    file.sync_all().map_err(|e| io_save_err(path, e))?;
    drop(file);
    guard.defuse();
    Ok(SaveOutcome {
        disk_hash: DiskHash::of_bytes(bytes),
        strategy: SaveStrategy::CreateNew,
        warnings: Vec::new(),
    })
}

fn validate_vault_rel(rel: &Path) -> Result<(), SaveError> {
    if rel.as_os_str().is_empty() || !is_vault_relative(rel) || is_ignored(rel) {
        Err(SaveError::Watcher {
            path: rel.to_path_buf(),
            source: Box::new(WatchError::NotInVault(rel.to_path_buf())),
        })
    } else {
        Ok(())
    }
}

pub fn save_guarded_with_watcher<V: Volume>(
    root: &Path,
    rel: &Path,
    expected: DiskHash,
    bytes: &[u8],
    own: &mut OwnWrites<'_, V>,
) -> Result<SaveOutcome, SaveError> {
    validate_vault_rel(rel)?;
    let outcome = save_guarded(&root.join(rel), expected, bytes)?;
    own.wrote(rel).map_err(|source| SaveError::Watcher {
        path: rel.to_path_buf(),
        source: Box::new(source),
    })?;
    Ok(outcome)
}

pub fn save_new_with_watcher<V: Volume>(
    root: &Path,
    rel: &Path,
    bytes: &[u8],
    own: &mut OwnWrites<'_, V>,
) -> Result<SaveOutcome, SaveError> {
    validate_vault_rel(rel)?;
    let outcome = save_new(&root.join(rel), bytes)?;
    own.wrote(rel).map_err(|source| SaveError::Watcher {
        path: rel.to_path_buf(),
        source: Box::new(source),
    })?;
    Ok(outcome)
}

pub fn save_guarded_in_vault(
    watcher: &Watcher,
    rel: &Path,
    expected: DiskHash,
    bytes: &[u8],
) -> Result<SaveOutcome, SaveError> {
    let mut own = watcher.own_writes().map_err(|source| SaveError::Watcher {
        path: rel.to_path_buf(),
        source: Box::new(source),
    })?;
    save_guarded_with_watcher(watcher.root(), rel, expected, bytes, &mut own)
}

pub fn save_new_in_vault(
    watcher: &Watcher,
    rel: &Path,
    bytes: &[u8],
) -> Result<SaveOutcome, SaveError> {
    let mut own = watcher.own_writes().map_err(|source| SaveError::Watcher {
        path: rel.to_path_buf(),
        source: Box::new(source),
    })?;
    save_new_with_watcher(watcher.root(), rel, bytes, &mut own)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn temp_file_name_is_hidden_and_hex() {
        let name = temp_file_name([
            0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0x00, 0x10, 0x20, 0x30, 0x40, 0x50,
            0x60, 0xff,
        ]);
        assert_eq!(name, ".anthology-tmp-0123456789abcdef00102030405060ff");
    }

    #[test]
    fn require_regular_classifies_file_types() {
        assert_eq!(require_regular(FileType::RegularFile), Ok(()));
        assert_eq!(
            require_regular(FileType::Directory),
            Err(NonRegularKind::Directory)
        );
        assert_eq!(
            require_regular(FileType::Symlink),
            Err(NonRegularKind::Symlink)
        );
        assert_eq!(require_regular(FileType::Fifo), Err(NonRegularKind::Other));
    }

    #[test]
    fn parent_dir_handles_bare_and_root_paths() {
        assert_eq!(
            parent_dir(Path::new("note.md")).expect("bare filename"),
            Path::new(".")
        );
        assert_eq!(
            parent_dir(Path::new("/tmp/note.md")).expect("nested path"),
            Path::new("/tmp")
        );
        assert!(matches!(
            parent_dir(Path::new("/")),
            Err(SaveError::NoParentDir { .. })
        ));
    }

    #[test]
    fn temp_guard_removes_file_when_armed_and_keeps_when_defused() {
        let dir = tempfile::tempdir().expect("tempdir");
        let armed_path = dir.path().join(".anthology-tmp-armed");
        fs::write(&armed_path, b"partial").expect("seed armed");
        {
            let _guard = TempGuard::new(armed_path.clone());
        }
        assert!(!armed_path.exists());

        let defused_path = dir.path().join(".anthology-tmp-defused");
        fs::write(&defused_path, b"complete").expect("seed defused");
        {
            let mut guard = TempGuard::new(defused_path.clone());
            guard.defuse();
        }
        assert!(defused_path.exists());
    }

    #[test]
    fn map_open_save_error_classifies_errno_values() {
        let p = Path::new("x.md");
        assert!(matches!(
            map_open_save_error(p, io::Error::from_raw_os_error(libc::ENOENT)),
            SaveError::NotFound { .. }
        ));
        assert!(matches!(
            map_open_save_error(p, io::Error::from_raw_os_error(libc::EEXIST)),
            SaveError::AlreadyExists { .. }
        ));
        assert!(matches!(
            map_open_save_error(p, io::Error::from_raw_os_error(libc::ELOOP)),
            SaveError::NotRegularFile {
                kind: NonRegularKind::Symlink,
                ..
            }
        ));
        assert!(matches!(
            map_open_save_error(p, io::Error::from_raw_os_error(libc::EISDIR)),
            SaveError::NotRegularFile {
                kind: NonRegularKind::Directory,
                ..
            }
        ));
        assert!(matches!(
            map_open_save_error(p, io::Error::from_raw_os_error(libc::EACCES)),
            SaveError::Io { .. }
        ));
    }

    #[test]
    fn create_temp_file_retries_collisions_sets_cloexec_and_fails_fast_on_other_errors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let colliding = [0xAAu8; 16];
        let fresh = [0xBBu8; 16];
        fs::write(dir.path().join(temp_file_name(colliding)), b"occupied").expect("seed collision");

        let mut attempts = 0usize;
        let (file, guard) = create_temp_file_with(dir.path(), |buf| {
            attempts += 1;
            *buf = if attempts == 1 { colliding } else { fresh };
            Ok(())
        })
        .expect("must retry past collision");
        assert_eq!(attempts, 2);
        assert_eq!(
            guard.path().file_name().and_then(|n| n.to_str()),
            Some(temp_file_name(fresh).as_str())
        );
        let fd_flags = rustix::io::fcntl_getfd(&file).expect("fcntl_getfd");
        assert!(fd_flags.contains(rustix::io::FdFlags::CLOEXEC));
        drop(file);
        drop(guard);

        let missing_dir = dir.path().join("does-not-exist");
        let mut missing_attempts = 0usize;
        let err = create_temp_file_with(&missing_dir, |buf| {
            missing_attempts += 1;
            *buf = fresh;
            Ok(())
        })
        .expect_err("missing dir must fail");
        assert_eq!(missing_attempts, 1);
        assert_eq!(err.kind(), io::ErrorKind::NotFound);

        let mut exhaust_attempts = 0usize;
        let exhaust = create_temp_file_with(dir.path(), |buf| {
            exhaust_attempts += 1;
            *buf = colliding;
            Ok(())
        })
        .expect_err("all collisions must fail");
        assert_eq!(exhaust_attempts, TEMP_ATTEMPTS);
        assert_eq!(exhaust.kind(), io::ErrorKind::AlreadyExists);
    }
}
