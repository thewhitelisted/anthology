use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Component, Path, PathBuf};

use super::RegistryError;
use super::store::VaultId;

pub const WORKTREE_TITLE: &str = "Linked worktrees can't be opened as vaults yet.";
pub const WORKTREE_BODY: &str = "Open the main working tree instead: {path}.";
pub const WORKTREE_BARE_BODY: &str =
    "Its main repository is bare, so there is no main working tree to open.";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FileId {
    pub dev: u64,
    pub ino: u64,
}

impl FileId {
    pub(crate) fn of(meta: &fs::Metadata) -> FileId {
        FileId {
            dev: meta.dev(),
            ino: meta.ino(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FolderIdentity {
    pub id: FileId,
    pub ancestors: Vec<FileId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Nesting {
    Inside,
    Contains,
}

pub fn nesting(chosen: &FolderIdentity, other: &FolderIdentity) -> Option<Nesting> {
    if chosen.id == other.id {
        None
    } else if chosen.ancestors.contains(&other.id) {
        Some(Nesting::Inside)
    } else if other.ancestors.contains(&chosen.id) {
        Some(Nesting::Contains)
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedWorktree {
    pub root: PathBuf,
    pub main_worktree: Option<PathBuf>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    NetworkVolume,
    LinkedWorktree(LinkedWorktree),
    Nested { other: VaultId, nesting: Nesting },
}

pub fn worktree_body(worktree: &LinkedWorktree) -> String {
    match &worktree.main_worktree {
        Some(path) => WORKTREE_BODY.replace("{path}", &path.display().to_string()),
        None => WORKTREE_BARE_BODY.to_owned(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FolderFacts {
    pub path: PathBuf,
    pub identity: FolderIdentity,
    pub local: bool,
    pub worktree: Option<LinkedWorktree>,
}

pub fn refusal(facts: &FolderFacts, live: &[(VaultId, FolderIdentity)]) -> Option<Refusal> {
    if !facts.local {
        return Some(Refusal::NetworkVolume);
    }
    if let Some(worktree) = &facts.worktree {
        return Some(Refusal::LinkedWorktree(worktree.clone()));
    }
    live.iter().find_map(|(other, identity)| {
        nesting(&facts.identity, identity).map(|nesting| Refusal::Nested {
            other: *other,
            nesting,
        })
    })
}

fn io_at(path: &Path) -> impl FnOnce(io::Error) -> RegistryError + '_ {
    move |source| RegistryError::Io {
        path: path.to_owned(),
        source,
    }
}

pub fn identify(folder: &Path) -> Result<(PathBuf, FolderIdentity), RegistryError> {
    let real = fs::canonicalize(folder).map_err(io_at(folder))?;
    let meta = fs::metadata(&real).map_err(io_at(&real))?;
    if !meta.is_dir() {
        return Err(RegistryError::NotAFolder(real));
    }
    let mut ancestors = Vec::new();
    for ancestor in real.ancestors().skip(1) {
        let meta = fs::metadata(ancestor).map_err(io_at(ancestor))?;
        ancestors.push(FileId::of(&meta));
    }
    Ok((
        real,
        FolderIdentity {
            id: FileId::of(&meta),
            ancestors,
        },
    ))
}

pub fn parse_git_file(contents: &str) -> Option<&str> {
    let line = contents.lines().next()?;
    let target = line.strip_prefix("gitdir:")?.trim();
    (!target.is_empty()).then_some(target)
}

fn normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => {}
            other => out.push(other),
        }
    }
    out
}

pub fn main_worktree_of(common_dir: &Path) -> Option<PathBuf> {
    if common_dir.file_name()? == ".git" {
        common_dir.parent().map(Path::to_owned)
    } else {
        None
    }
}

pub fn find_linked_worktree(real_folder: &Path) -> Result<Option<LinkedWorktree>, RegistryError> {
    for dir in real_folder.ancestors() {
        let marker = dir.join(".git");
        let meta = match fs::metadata(&marker) {
            Ok(meta) => meta,
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(source) => {
                return Err(RegistryError::Io {
                    path: marker,
                    source,
                });
            }
        };
        if meta.is_dir() {
            return Ok(None);
        }
        let contents = fs::read_to_string(&marker).map_err(io_at(&marker))?;
        let Some(target) = parse_git_file(&contents) else {
            return Ok(None);
        };
        let git_dir = normalize(&dir.join(target));
        let commondir_file = git_dir.join("commondir");
        let common = match fs::read_to_string(&commondir_file) {
            Ok(common) => common,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(source) => {
                return Err(RegistryError::Io {
                    path: commondir_file,
                    source,
                });
            }
        };
        let common_dir = normalize(&git_dir.join(common.trim_end_matches(['\n', '\r'])));
        return Ok(Some(LinkedWorktree {
            root: dir.to_owned(),
            main_worktree: main_worktree_of(&common_dir),
        }));
    }
    Ok(None)
}
