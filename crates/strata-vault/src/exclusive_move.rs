use std::io;
use std::path::{Path, PathBuf};

use rustix::fs::{CWD, RenameFlags, renameat_with, statfs};
use rustix::io::Errno;
use thiserror::Error;

use crate::save_batch::file_system_name;

const RENAMES_EXCLUSIVELY: [&str; 2] = ["apfs", "hfs"];

#[derive(Debug, Error)]
pub enum MoveError {
    #[error("{to} already exists")]
    TargetExists { to: PathBuf },
    #[error("{from} does not exist")]
    SourceMissing { from: PathBuf },
    #[error("the folder for {to} does not exist")]
    ParentMissing { to: PathBuf },
    #[error("{from} and {to} are on different volumes")]
    OtherVolume { from: PathBuf, to: PathBuf },
    #[error("{to} is on a volume ({file_system}) that cannot move without overwriting")]
    Unsupported { to: PathBuf, file_system: String },
    #[error("cannot move {from} to {to}: {source}")]
    Io {
        from: PathBuf,
        to: PathBuf,
        source: io::Error,
    },
}

pub fn move_without_overwriting(from: &Path, to: &Path) -> Result<(), MoveError> {
    let (from_path, to_path) = (|| from.to_path_buf(), || to.to_path_buf());
    let failed = |errno: Errno| MoveError::Io {
        from: from_path(),
        to: to_path(),
        source: errno.into(),
    };
    let parent = match to.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    let volume = statfs(parent.join(".")).map_err(|errno| match errno {
        Errno::NOENT | Errno::NOTDIR => MoveError::ParentMissing { to: to_path() },
        other => failed(other),
    })?;
    let file_system = file_system_name(&volume);
    if !RENAMES_EXCLUSIVELY.contains(&file_system.as_str()) {
        return Err(MoveError::Unsupported {
            to: to_path(),
            file_system,
        });
    }
    renameat_with(CWD, from, CWD, to, RenameFlags::NOREPLACE).map_err(|errno| match errno {
        Errno::EXIST => MoveError::TargetExists { to: to_path() },
        Errno::NOENT | Errno::NOTDIR => MoveError::SourceMissing { from: from_path() },
        Errno::XDEV => MoveError::OtherVolume {
            from: from_path(),
            to: to_path(),
        },
        Errno::NOTSUP => MoveError::Unsupported {
            to: to_path(),
            file_system,
        },
        other => failed(other),
    })
}
