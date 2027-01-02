use std::io;
use std::path::PathBuf;

use rusqlite::ErrorCode;
use thiserror::Error;

use crate::agenda::{Priority, TaskState};
use crate::dates::RepeatRule;
use crate::disk_guard::DiskHash;
use crate::repeat::TaskDates;

#[derive(Debug, Error)]
pub enum DbError {
    #[error("database file is corrupt: {source}")]
    Corrupt {
        #[source]
        source: rusqlite::Error,
    },
    #[error("integrity check failed: {detail}")]
    IntegrityFailed { detail: String },
    #[error("invalid input: {message}")]
    InvalidInput { message: String },
    #[error("invalid stored value in column {column}: {detail}")]
    InvalidStoredData {
        column: &'static str,
        detail: String,
    },
    #[error("{path}: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: io::Error,
    },
    #[error("sqlite error: {0}")]
    Sqlite(#[source] rusqlite::Error),
}

impl DbError {
    pub fn is_damage(&self) -> bool {
        match self {
            DbError::Corrupt { .. }
            | DbError::IntegrityFailed { .. }
            | DbError::InvalidStoredData { .. } => true,
            DbError::InvalidInput { .. } | DbError::Io { .. } | DbError::Sqlite(_) => false,
        }
    }
}

impl From<rusqlite::Error> for DbError {
    fn from(source: rusqlite::Error) -> DbError {
        match source.sqlite_error_code() {
            Some(
                ErrorCode::PermissionDenied
                | ErrorCode::DatabaseBusy
                | ErrorCode::DatabaseLocked
                | ErrorCode::OutOfMemory
                | ErrorCode::ReadOnly
                | ErrorCode::SystemIoFailure
                | ErrorCode::DiskFull
                | ErrorCode::CannotOpen
                | ErrorCode::FileLockingProtocolFailed,
            ) => DbError::Sqlite(source),
            _ => DbError::Corrupt { source },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenState {
    Fresh,
    Ready,
    Recreated { previous_version: i32 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TagSource {
    Frontmatter,
    Inline,
}

impl TagSource {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            TagSource::Frontmatter => "frontmatter",
            TagSource::Inline => "inline",
        }
    }

    pub(crate) fn parse(raw: &str) -> Result<TagSource, DbError> {
        match raw {
            "frontmatter" => Ok(TagSource::Frontmatter),
            "inline" => Ok(TagSource::Inline),
            other => Err(DbError::InvalidStoredData {
                column: "tags.source",
                detail: format!("unexpected tag source {other:?}"),
            }),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkRecord {
    pub target_raw: String,
    pub target_folded: String,
    pub label: String,
    pub byte_start: usize,
    pub byte_end: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TagRecord {
    pub tag: String,
    pub source: TagSource,
    pub byte_start: Option<usize>,
    pub byte_end: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskRecord {
    pub byte_offset: usize,
    pub line_hash: [u8; 32],
    pub status: TaskState,
    pub text: String,
    pub parent_heading: Option<String>,
    pub dates: TaskDates,
    pub repeat: Option<RepeatRule>,
    pub priority: Option<Priority>,
    pub flagged: bool,
    pub inline_tags: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileRecord {
    pub path: String,
    pub folded_path: String,
    pub disk_hash: DiskHash,
    pub mtime_ns: i64,
    pub ctime_ns: i64,
    pub size: u64,
    pub inode: u64,
    pub bom_len: u8,
    pub stale: bool,
    pub indexed_at: i64,
    pub body: String,
    pub aliases: Vec<String>,
    pub links: Vec<LinkRecord>,
    pub tags: Vec<TagRecord>,
    pub tasks: Vec<TaskRecord>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredFileMeta {
    pub id: i64,
    pub path: String,
    pub folded_path: String,
    pub disk_hash: DiskHash,
    pub mtime_ns: i64,
    pub ctime_ns: i64,
    pub size: u64,
    pub inode: u64,
    pub bom_len: u8,
    pub stale: bool,
    pub indexed_at: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexedTask {
    pub id: i64,
    pub file_id: i64,
    pub path: String,
    pub folded_path: String,
    pub byte_offset: usize,
    pub line_hash: [u8; 32],
    pub status: TaskState,
    pub text: String,
    pub parent_heading: Option<String>,
    pub dates: TaskDates,
    pub repeat: Option<RepeatRule>,
    pub priority: Option<Priority>,
    pub flagged: bool,
    pub inline_tags: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Backlink {
    pub id: i64,
    pub source_file_id: i64,
    pub source_path: String,
    pub source_folded_path: String,
    pub target_raw: String,
    pub target_folded: String,
    pub target_file_id: Option<i64>,
    pub label: String,
    pub byte_start: usize,
    pub byte_end: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutboundLink {
    pub id: i64,
    pub source_file_id: i64,
    pub target_raw: String,
    pub target_folded: String,
    pub target_file_id: Option<i64>,
    pub label: String,
    pub byte_start: usize,
    pub byte_end: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FtsHit {
    pub file_id: i64,
    pub path: String,
    pub snippet: String,
    pub rank: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileVersion {
    pub path: String,
    pub commit_oid: String,
    pub blob_oid: String,
    pub timestamp: i64,
    pub restore_point: bool,
}
