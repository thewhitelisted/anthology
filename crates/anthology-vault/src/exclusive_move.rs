use std::io;
use std::path::{Path, PathBuf};

use rustix::fs::{CWD, RenameFlags, lstat, renameat_with, statfs};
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
    move_with(from, to, |from, to| {
        renameat_with(CWD, from, CWD, to, RenameFlags::NOREPLACE)
    })
}

fn move_with(
    from: &Path,
    to: &Path,
    rename: impl FnOnce(&Path, &Path) -> rustix::io::Result<()>,
) -> Result<(), MoveError> {
    let (from_path, to_path) = (|| from.to_path_buf(), || to.to_path_buf());
    let failed = |errno: Errno| MoveError::Io {
        from: from_path(),
        to: to_path(),
        source: errno.into(),
    };
    let target_volume = || {
        let parent = match to.parent() {
            Some(parent) if !parent.as_os_str().is_empty() => parent,
            _ => Path::new("."),
        };
        statfs(parent.join(".")).map_err(|errno| match errno {
            Errno::NOENT | Errno::NOTDIR => MoveError::ParentMissing { to: to_path() },
            other => failed(other),
        })
    };
    let file_system = file_system_name(&target_volume()?);
    if !RENAMES_EXCLUSIVELY.contains(&file_system.as_str()) {
        return Err(MoveError::Unsupported {
            to: to_path(),
            file_system,
        });
    }
    rename(from, to).map_err(|errno| match errno {
        Errno::EXIST => MoveError::TargetExists { to: to_path() },
        Errno::NOENT | Errno::NOTDIR => {
            let without_trailing_slash: PathBuf = from.components().collect();
            match lstat(&without_trailing_slash) {
                Ok(_) => target_volume().err().unwrap_or_else(|| failed(errno)),
                Err(Errno::NOENT | Errno::NOTDIR) => MoveError::SourceMissing { from: from_path() },
                Err(other) => failed(other),
            }
        }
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

#[cfg(test)]
mod tests {
    use std::fs;
    use std::os::unix::fs::symlink;

    use super::*;

    fn rename(from: &Path, to: &Path) -> rustix::io::Result<()> {
        renameat_with(CWD, from, CWD, to, RenameFlags::NOREPLACE)
    }

    #[test]
    fn what_disappears_just_before_the_rename_is_named() {
        for source_is_a_dangling_symlink in [false, true] {
            for (folder_goes, source_goes) in [(true, false), (false, true), (true, true)] {
                let dir = tempfile::tempdir().expect("temp dir");
                let from = dir.path().join("a.md");
                let folder = dir.path().join("sub");
                let to = folder.join("b.md");
                match source_is_a_dangling_symlink {
                    true => symlink("nowhere.md", &from).expect("source"),
                    false => fs::write(&from, "A").expect("source"),
                }
                fs::create_dir(&folder).expect("folder");
                let result = move_with(&from, &to, |from, to| {
                    if folder_goes {
                        fs::remove_dir(&folder).expect("the folder goes");
                    }
                    if source_goes {
                        fs::remove_file(from).expect("the source goes");
                    }
                    rename(from, to)
                });
                let named = match result.expect_err("something is missing") {
                    MoveError::SourceMissing { .. } => source_goes,
                    MoveError::ParentMissing { .. } => folder_goes && !source_goes,
                    _ => false,
                };
                assert!(
                    named,
                    "symlink: {source_is_a_dangling_symlink}, folder: {folder_goes}, \
                     source: {source_goes}"
                );
                assert_eq!(lstat(&from).is_ok(), !source_goes);
            }
        }
    }

    #[test]
    fn a_missing_name_that_exists_again_is_reported_as_the_system_said() {
        let dir = tempfile::tempdir().expect("temp dir");
        let from = dir.path().join("a.md");
        fs::write(&from, "A").expect("source");
        let result = move_with(&from, &dir.path().join("b.md"), |_, _| Err(Errno::NOENT));
        assert!(
            matches!(&result, Err(MoveError::Io { source, .. })
                if source.raw_os_error() == Some(libc::ENOENT)),
            "{result:?}"
        );
    }
}
