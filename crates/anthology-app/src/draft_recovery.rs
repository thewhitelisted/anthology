use std::collections::HashSet;
use std::fs::{self, OpenOptions};
use std::io::Write;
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

#[derive(Debug, Clone)]
pub struct DraftRecoveryStore {
    dir: PathBuf,
    log_dir: Option<PathBuf>,
}

impl DraftRecoveryStore {
    pub fn new(dir: PathBuf, log_dir: Option<PathBuf>) -> Self {
        Self { dir, log_dir }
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

    pub fn write(&self, record: DraftRecord) -> Result<StoredDraft, String> {
        let bytes = serde_json::to_vec_pretty(&record).map_err(|err| err.to_string())?;
        fs::create_dir_all(&self.dir).map_err(|err| format!("{}: {err}", self.dir.display()))?;
        let millis = local_now().timestamp().as_millisecond();
        let pid = process::id();
        let mut attempt = 1usize;
        loop {
            let name = format!("{RECORD_PREFIX}{millis:014}-{pid}-{attempt:04}{RECORD_SUFFIX}");
            let path = self.dir.join(name);
            match disk_guard::save_new(&path, &bytes) {
                Ok(_) => return Ok(StoredDraft { path, record }),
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

fn read_record(path: &Path) -> Option<DraftRecord> {
    let bytes = fs::read(path).ok()?;
    let record: DraftRecord = serde_json::from_slice(&bytes).ok()?;
    (record.version == RECORD_VERSION).then_some(record)
}

#[derive(Debug, Default)]
pub struct ReopenedDrafts(pub HashSet<PathBuf>);

impl Global for ReopenedDrafts {}
