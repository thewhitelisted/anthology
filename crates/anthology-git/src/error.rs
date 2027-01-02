use std::path::PathBuf;

use thiserror::Error;

#[derive(Debug, Error)]
pub enum GitError {
    #[error("git error: {0}")]
    Git(#[from] git2::Error),
    #[error("i/o error: {0}")]
    Io(#[from] std::io::Error),
    #[error("stat cache serialization error: {0}")]
    CacheJson(#[from] serde_json::Error),
    #[error("linked git worktrees are not supported as vaults: {0}")]
    LinkedWorktree(PathBuf),
    #[error("vault root is not a directory: {0}")]
    InvalidVaultRoot(PathBuf),
    #[error("invalid relative path: {0}")]
    InvalidRelativePath(String),
    #[error("invalid git object id: {0}")]
    InvalidOid(String),
    #[error("blob {oid} is not valid UTF-8")]
    NonUtf8Blob { oid: String },
    #[error("compare-and-swap conflict on snapshot ref (expected {expected:?}, actual {actual:?})")]
    CasConflict {
        expected: Option<String>,
        actual: Option<String>,
    },
    #[error("snapshot timed out before ref update")]
    Timeout,
    #[error("snapshot was given up before its commit")]
    Abandoned,
    #[error("no version of {path} could be recorded before restoring it ({reason})")]
    RestorePointSkipped { path: String, reason: String },
    #[error("{path} has no text to record before restoring it")]
    RestorePointMissing { path: String },
    #[error("version sink error: {0}")]
    VersionSink(String),
}
