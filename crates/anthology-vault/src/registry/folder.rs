use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Component, Path, PathBuf};

use thiserror::Error;

use super::RegistryError;
use super::store::VaultId;

pub const WORKTREE_TITLE: &str = "Linked worktrees can't be opened as vaults yet.";
pub const WORKTREE_BODY: &str = "Open the main working tree instead: {path}.";
pub const WORKTREE_UNKNOWN_BODY: &str = "Open the main working tree instead.";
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

pub fn nesting_by_path(chosen: &Path, other: &Path) -> Option<Nesting> {
    if chosen == other {
        None
    } else if chosen.starts_with(other) {
        Some(Nesting::Inside)
    } else if other.starts_with(chosen) {
        Some(Nesting::Contains)
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MainWorktree {
    Path(PathBuf),
    Unknown,
    Bare,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedWorktree {
    pub root: PathBuf,
    pub main_worktree: MainWorktree,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    NetworkVolume,
    LinkedWorktree(LinkedWorktree),
    Nested { other: VaultId, nesting: Nesting },
}

pub fn worktree_body(worktree: &LinkedWorktree) -> String {
    match &worktree.main_worktree {
        MainWorktree::Path(path) => WORKTREE_BODY.replace("{path}", &path.display().to_string()),
        MainWorktree::Unknown => WORKTREE_UNKNOWN_BODY.to_owned(),
        MainWorktree::Bare => WORKTREE_BARE_BODY.to_owned(),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FolderFacts {
    pub path: PathBuf,
    pub identity: FolderIdentity,
    pub local: bool,
    pub worktree: Option<LinkedWorktree>,
}

pub fn refusal(
    facts: &FolderFacts,
    live: &[(VaultId, FolderIdentity)],
    unavailable: &[(VaultId, PathBuf)],
) -> Option<Refusal> {
    if !facts.local {
        return Some(Refusal::NetworkVolume);
    }
    if let Some(worktree) = &facts.worktree {
        return Some(Refusal::LinkedWorktree(worktree.clone()));
    }
    let nested = |other: &VaultId, nesting: Option<Nesting>| {
        nesting.map(|nesting| Refusal::Nested {
            other: *other,
            nesting,
        })
    };
    live.iter()
        .find_map(|(other, identity)| nested(other, nesting(&facts.identity, identity)))
        .or_else(|| {
            unavailable.iter().find_map(|(other, last_path)| {
                nested(other, nesting_by_path(&facts.path, last_path))
            })
        })
}

#[derive(Debug, Error)]
pub enum FolderError {
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
    #[error("{0} is not a folder")]
    NotAFolder(PathBuf),
}

impl From<FolderError> for RegistryError {
    fn from(error: FolderError) -> RegistryError {
        match error {
            FolderError::Io { path, source } => RegistryError::Io { path, source },
            FolderError::NotAFolder(path) => RegistryError::NotAFolder(path),
        }
    }
}

pub fn cannot_exist(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
    ) || error.raw_os_error() == Some(libc::ELOOP)
}

fn io_at(path: &Path) -> impl FnOnce(io::Error) -> FolderError + '_ {
    move |source| FolderError::Io {
        path: path.to_owned(),
        source,
    }
}

pub fn identify(folder: &Path) -> Result<(PathBuf, FolderIdentity), FolderError> {
    let real = fs::canonicalize(folder).map_err(io_at(folder))?;
    let meta = fs::metadata(&real).map_err(io_at(&real))?;
    if !meta.is_dir() {
        return Err(FolderError::NotAFolder(real));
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

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CoreConfig {
    pub bare: Option<bool>,
    pub worktree: Option<String>,
}

fn config_value(raw: &str) -> String {
    let mut out = String::new();
    let mut quoted = false;
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => quoted = !quoted,
            '\\' => match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('b') => out.push('\u{8}'),
                Some(other) => out.push(other),
                None => {}
            },
            '#' | ';' if !quoted => break,
            other => out.push(other),
        }
    }
    out.trim().to_owned()
}

fn config_bool(value: Option<&str>) -> Option<bool> {
    let Some(value) = value else {
        return Some(true);
    };
    match config_value(value).to_ascii_lowercase().as_str() {
        "true" | "yes" | "on" | "1" => Some(true),
        "false" | "no" | "off" | "0" | "" => Some(false),
        _ => None,
    }
}

pub fn parse_core_config(text: &str) -> CoreConfig {
    let mut core = CoreConfig::default();
    let mut in_core = false;
    for raw in text.lines() {
        let line = raw.trim();
        if let Some(header) = line.strip_prefix('[') {
            let name = header.split(']').next().unwrap_or_default().trim();
            in_core = name.eq_ignore_ascii_case("core");
            continue;
        }
        if !in_core {
            continue;
        }
        let (key, value) = match line.split_once('=') {
            Some((key, value)) => (key.trim(), Some(value)),
            None => (line, None),
        };
        if key.eq_ignore_ascii_case("bare") {
            core.bare = config_bool(value);
        } else if key.eq_ignore_ascii_case("worktree") {
            core.worktree = value.map(config_value);
        }
    }
    core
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

pub fn main_worktree_of(common_dir: &Path, core: &CoreConfig) -> MainWorktree {
    if core.bare == Some(true) {
        return MainWorktree::Bare;
    }
    if let Some(worktree) = &core.worktree {
        return MainWorktree::Path(normalize(&common_dir.join(worktree)));
    }
    match common_dir.parent() {
        Some(parent) if common_dir.file_name() == Some(OsStr::new(".git")) => {
            MainWorktree::Path(parent.to_owned())
        }
        _ => MainWorktree::Unknown,
    }
}

fn read_optional(path: &Path) -> Result<Option<String>, RegistryError> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(source) => Err(RegistryError::Io {
            path: path.to_owned(),
            source,
        }),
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
        let Some(common) = read_optional(&git_dir.join("commondir"))? else {
            return Ok(None);
        };
        let common_dir = normalize(&git_dir.join(common.trim_end_matches(['\n', '\r'])));
        let core = read_optional(&common_dir.join("config"))?
            .map(|text| parse_core_config(&text))
            .unwrap_or_default();
        return Ok(Some(LinkedWorktree {
            root: dir.to_owned(),
            main_worktree: main_worktree_of(&common_dir, &core),
        }));
    }
    Ok(None)
}
