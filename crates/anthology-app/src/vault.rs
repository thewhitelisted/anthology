use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use anthology_vault::watcher::{is_hidden, is_vault_relative};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EntryKind {
    Folder,
    File,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Entry {
    pub path: PathBuf,
    pub kind: EntryKind,
}

impl Entry {
    pub fn name(&self) -> &OsStr {
        self.path.file_name().unwrap_or(self.path.as_os_str())
    }
}

#[derive(Debug)]
pub enum VaultError {
    NotAFolder(PathBuf),
    NotListed(PathBuf),
    Io { path: PathBuf, error: io::Error },
}

impl fmt::Display for VaultError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotAFolder(path) => write!(f, "{} is not a folder", path.display()),
            Self::NotListed(path) => write!(
                f,
                "{} is not a listed folder of the vault (hidden, a symlink or outside it)",
                path.display()
            ),
            Self::Io { path, error } => write!(f, "{}: {error}", path.display()),
        }
    }
}

impl std::error::Error for VaultError {}

pub trait VaultSource {
    fn root(&self) -> &Path;
    fn name(&self) -> &str;
    fn list(&self, folder: &Path) -> Result<Vec<Entry>, VaultError>;
}

pub const TEXT_SNIFF_LEN: usize = 8000;

pub fn is_text_file(bytes: &[u8]) -> bool {
    !bytes[..bytes.len().min(TEXT_SNIFF_LEN)].contains(&0) && std::str::from_utf8(bytes).is_ok()
}

pub fn is_listed(rel: &Path, is_symlink: bool) -> bool {
    !is_symlink && is_vault_relative(rel) && !is_hidden(rel)
}

#[derive(Debug, Clone)]
pub struct DiskVault {
    root: PathBuf,
    name: String,
}

impl DiskVault {
    pub fn open(root: &Path) -> Result<Self, VaultError> {
        let root = fs::canonicalize(root).map_err(|error| VaultError::Io {
            path: root.to_path_buf(),
            error,
        })?;
        if !root.is_dir() {
            return Err(VaultError::NotAFolder(root));
        }
        let name = root.file_name().map_or_else(
            || root.display().to_string(),
            |n| n.to_string_lossy().into_owned(),
        );
        Ok(Self { root, name })
    }

    fn folder_is_listed(&self, folder: &Path) -> Result<bool, VaultError> {
        let mut walked = PathBuf::new();
        for part in folder.components() {
            walked.push(part);
            let meta =
                fs::symlink_metadata(self.root.join(&walked)).map_err(|error| VaultError::Io {
                    path: walked.clone(),
                    error,
                })?;
            if !is_listed(&walked, meta.file_type().is_symlink()) || !meta.is_dir() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl VaultSource for DiskVault {
    fn root(&self) -> &Path {
        &self.root
    }

    fn name(&self) -> &str {
        &self.name
    }

    fn list(&self, folder: &Path) -> Result<Vec<Entry>, VaultError> {
        let at_root = folder.as_os_str().is_empty();
        if !at_root && !self.folder_is_listed(folder)? {
            return Err(VaultError::NotListed(folder.to_path_buf()));
        }
        let dir = self.root.join(folder);
        let io_error = |error| VaultError::Io {
            path: folder.to_path_buf(),
            error,
        };
        let mut entries = Vec::new();
        for item in fs::read_dir(&dir).map_err(io_error)? {
            let item = item.map_err(io_error)?;
            let file_type = item.file_type().map_err(io_error)?;
            let path = folder.join(item.file_name());
            if !is_listed(&path, file_type.is_symlink()) {
                continue;
            }
            let kind = if file_type.is_dir() {
                EntryKind::Folder
            } else if file_type.is_file() {
                EntryKind::File
            } else {
                continue;
            };
            entries.push(Entry { path, kind });
        }
        Ok(entries)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Launch {
    pub vault: PathBuf,
    pub open: Option<PathBuf>,
}

#[derive(Debug)]
pub enum LaunchError {
    Missing { path: PathBuf, error: io::Error },
    Symlink(PathBuf),
    NotAFileOrFolder(PathBuf),
}

impl fmt::Display for LaunchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing { path, error } => write!(f, "cannot open {}: {error}", path.display()),
            Self::Symlink(path) => write!(
                f,
                "{} is a symlink; Anthology never opens symlinked notes",
                path.display()
            ),
            Self::NotAFileOrFolder(path) => {
                write!(f, "{} is neither a file nor a folder", path.display())
            }
        }
    }
}

impl std::error::Error for LaunchError {}

pub fn resolve_launch(arg: &Path) -> Result<Launch, LaunchError> {
    let missing = |error| LaunchError::Missing {
        path: arg.to_path_buf(),
        error,
    };
    let meta = fs::metadata(arg).map_err(missing)?;
    if meta.is_dir() {
        return Ok(Launch {
            vault: fs::canonicalize(arg).map_err(missing)?,
            open: None,
        });
    }
    if fs::symlink_metadata(arg)
        .map_err(missing)?
        .file_type()
        .is_symlink()
    {
        return Err(LaunchError::Symlink(arg.to_path_buf()));
    }
    if !meta.is_file() {
        return Err(LaunchError::NotAFileOrFolder(arg.to_path_buf()));
    }
    let file = fs::canonicalize(arg).map_err(missing)?;
    match (file.parent(), file.file_name()) {
        (Some(parent), Some(name)) => Ok(Launch {
            vault: parent.to_path_buf(),
            open: Some(PathBuf::from(name)),
        }),
        _ => Err(LaunchError::NotAFileOrFolder(arg.to_path_buf())),
    }
}
