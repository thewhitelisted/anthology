use std::collections::HashSet;
use std::fs::{self, File, OpenOptions, Permissions};
use std::io::{self, ErrorKind, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process;

use anthology_vault::disk_guard::{self, SaveError};
use anthology_vault::links::Volume;
use anthology_vault::registry::Dirs;
use gpui::Global;
use serde::{Deserialize, Serialize};

use crate::clock::local_now;
use crate::links_ui::existing_folder_keys;

pub const DRAFT_RECOVERY_DIR_NAME: &str = "draft-recovery";
pub const DRAFT_RECOVERY_LOG_NAME: &str = "draft-recovery.log";
pub const RESERVE_FILE_NAME: &str = "reserve";
pub const LOST_MARKER_FILE_NAME: &str = "lost";
pub const RESERVE_BYTES: u64 = 1024 * 1024;
const RECORD_VERSION: u32 = 1;
const RECORD_PREFIX: &str = "draft-";
const RECORD_SUFFIX: &str = ".json";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DraftRecord {
    version: u32,
    pub vault_root: String,
    pub target_dir: String,
    pub text: String,
}

impl DraftRecord {
    pub fn new(vault_root: &Path, target_dir: &Path, text: String) -> Self {
        Self {
            version: RECORD_VERSION,
            vault_root: vault_root.to_string_lossy().into_owned(),
            target_dir: target_dir.to_string_lossy().into_owned(),
            text,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredDraft {
    pub path: PathBuf,
    pub record: DraftRecord,
}

pub type RecordWriter = fn(&Path, &[u8]) -> Result<(), SaveError>;
pub type ModeSetter = fn(&Path, u32) -> io::Result<()>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryProblem {
    DiskFull,
    Unusable(String),
}

#[derive(Debug, Clone)]
pub struct DraftRecoveryStore {
    dir: PathBuf,
    log_dir: Option<PathBuf>,
    writer: RecordWriter,
    mode_setter: ModeSetter,
}

impl DraftRecoveryStore {
    pub fn new(dir: PathBuf, log_dir: Option<PathBuf>) -> Self {
        Self {
            dir,
            log_dir,
            writer: |path, bytes| disk_guard::save_new(path, bytes).map(drop),
            mode_setter: |path, mode| fs::set_permissions(path, Permissions::from_mode(mode)),
        }
    }

    pub fn with_mode_setter(self, mode_setter: ModeSetter) -> Self {
        Self {
            mode_setter,
            ..self
        }
    }

    pub fn with_writer(self, writer: RecordWriter) -> Self {
        Self { writer, ..self }
    }

    pub fn for_dirs(dirs: &Dirs) -> Self {
        Self::new(
            dirs.app_support.join(DRAFT_RECOVERY_DIR_NAME),
            crate::crash_log::default_crash_log_dir(),
        )
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn prepare(&self) -> Result<(), RecoveryProblem> {
        let folder = self.open_private_folder().map_err(|err| {
            if is_full(&err) {
                RecoveryProblem::DiskFull
            } else {
                RecoveryProblem::Unusable(format!("{}: {err}", self.dir.display()))
            }
        })?;
        let _ = folder.lock();
        self.fill_reserve().map_err(|err| {
            if is_out_of_space(&err) {
                RecoveryProblem::DiskFull
            } else {
                RecoveryProblem::Unusable(err.to_string())
            }
        })
    }

    fn make_private(&self, path: &Path, mode: u32) {
        if fs::symlink_metadata(path).is_ok_and(|meta| !meta.is_symlink()) {
            let _ = (self.mode_setter)(path, mode);
        }
    }

    fn open_private_folder(&self) -> io::Result<File> {
        if let Some(parent) = self.dir.parent() {
            fs::create_dir_all(parent)?;
        }
        match fs::DirBuilder::new().mode(0o700).create(&self.dir) {
            Err(err) if err.kind() != ErrorKind::AlreadyExists => return Err(err),
            _ => {}
        }
        if !fs::metadata(&self.dir)?.is_dir() {
            return Err(ErrorKind::NotADirectory.into());
        }
        self.make_private(&self.dir, 0o700);
        File::open(&self.dir)
    }

    fn fill_reserve(&self) -> Result<(), SaveError> {
        let path = self.dir.join(RESERVE_FILE_NAME);
        let filled = fs::symlink_metadata(&path)
            .is_ok_and(|meta| meta.len() == RESERVE_BYTES && meta.blocks() * 512 >= RESERVE_BYTES);
        if filled {
            return Ok(());
        }
        let _ = fs::remove_file(&path);
        (self.writer)(&path, &vec![0xA5; RESERVE_BYTES as usize])
    }

    fn write_or_use_reserve(&self, path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
        match (self.writer)(path, bytes) {
            Err(err)
                if is_out_of_space(&err)
                    && fs::remove_file(self.dir.join(RESERVE_FILE_NAME)).is_ok() =>
            {
                (self.writer)(path, bytes)
            }
            result => result,
        }
    }

    pub fn write(&self, record: DraftRecord) -> Result<StoredDraft, String> {
        let bytes = serde_json::to_vec_pretty(&record).map_err(|err| err.to_string())?;
        self.open_private_folder()
            .map_err(|err| format!("{}: {err}", self.dir.display()))?;
        let millis = local_now().timestamp().as_millisecond();
        let pid = process::id();
        let mut attempt = 1usize;
        loop {
            let name = format!("{RECORD_PREFIX}{millis:014}-{pid}-{attempt:04}{RECORD_SUFFIX}");
            let path = self.dir.join(name);
            match self.write_or_use_reserve(&path, &bytes) {
                Ok(()) => {
                    self.make_private(&path, 0o600);
                    return Ok(StoredDraft { path, record });
                }
                Err(SaveError::AlreadyExists { .. }) => attempt += 1,
                Err(err) => return Err(err.to_string()),
            }
        }
    }

    pub fn pending(&self) -> Vec<(PathBuf, Option<DraftRecord>)> {
        let case_kept = Volume {
            case_sensitive: true,
        };
        let mut names: Vec<String> = existing_folder_keys(&self.dir, case_kept)
            .into_iter()
            .filter(|name| name.starts_with(RECORD_PREFIX) && name.ends_with(RECORD_SUFFIX))
            .collect();
        names.sort();
        names
            .into_iter()
            .map(|name| {
                let path = self.dir.join(name);
                let record = read_record(&path);
                (path, record)
            })
            .collect()
    }

    pub fn report_lost_draft(&self, message: &str) {
        let _ = self.write_or_use_reserve(&self.dir.join(LOST_MARKER_FILE_NAME), &[]);
        self.log_failure(message);
    }

    pub fn take_lost_marker(&self) -> bool {
        let path = self.dir.join(LOST_MARKER_FILE_NAME);
        let found = fs::symlink_metadata(&path).is_ok();
        let _ = fs::remove_file(path);
        found
    }

    pub fn log_failure(&self, message: &str) {
        let line = format!("{} {message}\n", local_now().timestamp());
        eprint!("anthology-app: {line}");
        if let Some(dir) = self.log_dir.as_deref() {
            let _ = fs::create_dir_all(dir);
            let _ = OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join(DRAFT_RECOVERY_LOG_NAME))
                .and_then(|mut file| file.write_all(line.as_bytes()));
        }
    }
}

fn is_out_of_space(err: &SaveError) -> bool {
    matches!(err, SaveError::Io { source, .. } if is_full(source))
}

fn is_full(err: &io::Error) -> bool {
    matches!(
        err.kind(),
        ErrorKind::StorageFull | ErrorKind::QuotaExceeded
    )
}

pub fn is_same_folder(a: &Path, b: &Path) -> bool {
    a == b
        || fs::metadata(a)
            .ok()
            .zip(fs::metadata(b).ok())
            .is_some_and(|(a, b)| (a.dev(), a.ino()) == (b.dev(), b.ino()))
}

fn read_record(path: &Path) -> Option<DraftRecord> {
    let bytes = fs::read(path).ok()?;
    let record: DraftRecord = serde_json::from_slice(&bytes).ok()?;
    (record.version == RECORD_VERSION).then_some(record)
}

#[derive(Debug, Default)]
pub struct ReopenedDrafts(pub HashSet<PathBuf>);

impl Global for ReopenedDrafts {}
