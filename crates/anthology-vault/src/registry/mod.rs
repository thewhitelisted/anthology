pub mod folder;
pub mod overlap;
pub mod store;
pub mod system;

use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use thiserror::Error;

use folder::{
    FolderError, FolderFacts, FolderIdentity, Refusal, cannot_exist, find_linked_worktree,
    identify, refusal,
};
use overlap::{Overlap, folder_paths, overlap};
use store::{Entry, REGISTRY_FILE, Registry, RegistryLock, VaultId, lock_dir};
use system::{BookmarkError, Bookmarks, Volume};

#[derive(Debug, Error)]
pub enum RegistryError {
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
    #[error("{path} is corrupt and was left untouched: {detail}")]
    Corrupt { path: PathBuf, detail: String },
    #[error("{path} has schema version {found}, which this build cannot read")]
    UnsupportedSchema { path: PathBuf, found: u64 },
    #[error("{0} is not valid UTF-8 and cannot be stored in vaults.json")]
    NonUtf8Path(PathBuf),
    #[error("{0} is not a folder")]
    NotAFolder(PathBuf),
    #[error(transparent)]
    Bookmark(#[from] BookmarkError),
    #[error("no vault {0} in the registry")]
    UnknownVault(VaultId),
    #[error("vault {0} is not missing; its folder still resolves")]
    NotMissing(VaultId),
    #[error("vault {id} can't be checked right now: {error}")]
    Unavailable { id: VaultId, error: EntryError },
    #[error("several registered vaults resolve to the same folder: {ids:?}")]
    DuplicateFolder { ids: Vec<VaultId> },
    #[error("{path} resolves outside {base}; refusing to delete it")]
    OutsideBaseDir { path: PathBuf, base: PathBuf },
    #[error(
        "vault {id} was removed from the registry, but deleting its folders failed: {}",
        RemoveFailures(failures)
    )]
    RemoveDir {
        id: VaultId,
        failures: Vec<RemoveFailure>,
    },
}

#[derive(Debug)]
pub struct RemoveFailure {
    pub path: PathBuf,
    pub source: io::Error,
}

struct RemoveFailures<'a>(&'a [RemoveFailure]);

impl fmt::Display for RemoveFailures<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, failure) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str("; ")?;
            }
            write!(f, "{}: {}", failure.path.display(), failure.source)?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EntryError {
    #[error("bookmark data is malformed")]
    MalformedBookmark,
    #[error("{}: {}", path.display(), describe(*kind, *errno))]
    Io {
        path: PathBuf,
        kind: io::ErrorKind,
        errno: Option<i32>,
    },
}

fn describe(kind: io::ErrorKind, errno: Option<i32>) -> String {
    match errno {
        Some(code) => io::Error::from_raw_os_error(code).to_string(),
        None => kind.to_string(),
    }
}

impl EntryError {
    fn io(path: &Path, error: &io::Error) -> EntryError {
        EntryError::Io {
            path: path.to_owned(),
            kind: error.kind(),
            errno: error.raw_os_error(),
        }
    }
}

impl From<BookmarkError> for EntryError {
    fn from(error: BookmarkError) -> EntryError {
        match error {
            BookmarkError::Malformed => EntryError::MalformedBookmark,
            BookmarkError::Io { path, source } => EntryError::io(&path, &source),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dirs {
    pub app_support: PathBuf,
    pub caches: PathBuf,
}

impl Dirs {
    pub fn for_home(home: &Path) -> Dirs {
        Dirs {
            app_support: home.join("Library/Application Support/Anthology"),
            caches: home.join("Library/Caches/Anthology"),
        }
    }

    pub fn registry_file(&self) -> PathBuf {
        self.app_support.join(REGISTRY_FILE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VaultStatus {
    Live {
        path: PathBuf,
    },
    Missing {
        last_path: PathBuf,
    },
    Unavailable {
        last_path: PathBuf,
        error: EntryError,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OpenOutcome {
    Opened { id: VaultId, created: bool },
    Refused(Refusal),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LocateOutcome {
    Refused(Refusal),
    AlreadyRegistered { other: VaultId },
    LowOverlap { percent: u8 },
    Assigned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenOtherAction {
    OpenInstead,
    SwitchTo,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AlreadyRegisteredDialog {
    pub primary: OpenOtherAction,
    pub remove_enabled: bool,
}

pub fn already_registered_dialog(other_is_open: bool) -> AlreadyRegisteredDialog {
    AlreadyRegisteredDialog {
        primary: if other_is_open {
            OpenOtherAction::SwitchTo
        } else {
            OpenOtherAction::OpenInstead
        },
        remove_enabled: !other_is_open,
    }
}

struct LiveVault {
    id: VaultId,
    identity: FolderIdentity,
}

struct UnavailableVault {
    id: VaultId,
    last_path: PathBuf,
    error: EntryError,
}

struct Resolution {
    live: Vec<LiveVault>,
    unavailable: Vec<UnavailableVault>,
}

impl Resolution {
    fn others(&self, except: Option<VaultId>) -> Vec<(VaultId, FolderIdentity)> {
        self.live
            .iter()
            .filter(|v| Some(v.id) != except)
            .map(|v| (v.id, v.identity.clone()))
            .collect()
    }

    fn unavailable_paths(&self) -> Vec<(VaultId, PathBuf)> {
        self.unavailable
            .iter()
            .map(|u| (u.id, u.last_path.clone()))
            .collect()
    }

    fn unavailable_at(&self, path: &Path) -> Result<(), RegistryError> {
        match self.unavailable.iter().find(|u| u.last_path == path) {
            Some(u) => Err(RegistryError::Unavailable {
                id: u.id,
                error: u.error.clone(),
            }),
            None => Ok(()),
        }
    }
}

struct Found {
    path: PathBuf,
    identity: FolderIdentity,
    refreshed: Option<Vec<u8>>,
}

pub struct VaultRegistry<B, V> {
    dirs: Dirs,
    registry: Registry,
    bookmarks: B,
    volume: V,
}

fn io_at(path: &Path) -> impl FnOnce(io::Error) -> RegistryError + '_ {
    move |source| RegistryError::Io {
        path: path.to_owned(),
        source,
    }
}

impl<B: Bookmarks, V: Volume> VaultRegistry<B, V> {
    pub fn load(dirs: Dirs, bookmarks: B, volume: V) -> Result<Self, RegistryError> {
        let registry = Registry::load(&dirs.registry_file())?;
        Ok(VaultRegistry {
            dirs,
            registry,
            bookmarks,
            volume,
        })
    }

    pub fn registry(&self) -> &Registry {
        &self.registry
    }

    fn sync(&mut self) -> Result<RegistryLock, RegistryError> {
        let lock = lock_dir(&self.dirs.app_support)?;
        self.registry = Registry::load(&self.dirs.registry_file())?;
        Ok(lock)
    }

    fn commit(&mut self, next: Registry) -> Result<(), RegistryError> {
        next.save(&self.dirs.registry_file())?;
        self.registry = next;
        Ok(())
    }

    fn resolve_entry(&self, entry: &Entry) -> Result<Option<Found>, EntryError> {
        let Some(resolved) = self.bookmarks.resolve(&entry.bookmark)? else {
            return Ok(None);
        };
        let (path, identity) = match identify(&resolved.path) {
            Ok(found) => found,
            Err(FolderError::NotAFolder(_)) => return Ok(None),
            Err(FolderError::Io { source, .. }) if cannot_exist(&source) => return Ok(None),
            Err(FolderError::Io { path, source }) => return Err(EntryError::io(&path, &source)),
        };
        let refreshed = if resolved.stale {
            Some(self.bookmarks.create(&path)?)
        } else {
            None
        };
        Ok(Some(Found {
            path,
            identity,
            refreshed,
        }))
    }

    fn resolve_all(&mut self) -> Result<Resolution, RegistryError> {
        let mut resolution = Resolution {
            live: Vec::new(),
            unavailable: Vec::new(),
        };
        let mut next = self.registry.clone();
        for (id, entry) in &mut next.vaults {
            match self.resolve_entry(entry) {
                Ok(Some(found)) => {
                    if let Some(bookmark) = found.refreshed {
                        entry.bookmark = bookmark;
                    }
                    entry.last_path = found.path;
                    resolution.live.push(LiveVault {
                        id: *id,
                        identity: found.identity,
                    });
                }
                Ok(None) => {}
                Err(error) => resolution.unavailable.push(UnavailableVault {
                    id: *id,
                    last_path: entry.last_path.clone(),
                    error,
                }),
            }
        }
        if next != self.registry {
            self.commit(next)?;
        }
        Ok(resolution)
    }

    pub fn statuses(&mut self) -> Result<Vec<(VaultId, VaultStatus)>, RegistryError> {
        let _lock = self.sync()?;
        let resolution = self.resolve_all()?;
        Ok(self
            .registry
            .vaults
            .iter()
            .map(|(id, entry)| {
                let last_path = entry.last_path.clone();
                let status = if resolution.live.iter().any(|v| v.id == *id) {
                    VaultStatus::Live { path: last_path }
                } else if let Some(u) = resolution.unavailable.iter().find(|u| u.id == *id) {
                    VaultStatus::Unavailable {
                        last_path,
                        error: u.error.clone(),
                    }
                } else {
                    VaultStatus::Missing { last_path }
                };
                (*id, status)
            })
            .collect())
    }

    fn facts(&self, folder: &Path) -> Result<FolderFacts, RegistryError> {
        let (path, identity) = identify(folder)?;
        let local = self.volume.is_local(&path).map_err(io_at(&path))?;
        let worktree = find_linked_worktree(&path)?;
        Ok(FolderFacts {
            path,
            identity,
            local,
            worktree,
        })
    }

    fn same_folder(
        live: &[LiveVault],
        facts: &FolderFacts,
    ) -> Result<Option<VaultId>, RegistryError> {
        let ids: Vec<VaultId> = live
            .iter()
            .filter(|v| v.identity.id == facts.identity.id)
            .map(|v| v.id)
            .collect();
        match ids.as_slice() {
            [] => Ok(None),
            [one] => Ok(Some(*one)),
            _ => Err(RegistryError::DuplicateFolder { ids }),
        }
    }

    pub fn open_folder(&mut self, folder: &Path, now: i64) -> Result<OpenOutcome, RegistryError> {
        let _lock = self.sync()?;
        let facts = self.facts(folder)?;
        let resolution = self.resolve_all()?;
        let existing = Self::same_folder(&resolution.live, &facts)?;
        let others = resolution.others(existing);
        if let Some(refused) = refusal(&facts, &others, &resolution.unavailable_paths()) {
            return Ok(OpenOutcome::Refused(refused));
        }
        let mut next = self.registry.clone();
        let (id, created) = match existing {
            Some(id) => (id, false),
            None => {
                resolution.unavailable_at(&facts.path)?;
                let bookmark = self.bookmarks.create(&facts.path)?;
                let id = VaultId::fresh(&next.vaults, VaultId::random);
                next.vaults.insert(
                    id,
                    Entry {
                        bookmark,
                        last_path: facts.path.clone(),
                        last_opened: None,
                    },
                );
                (id, true)
            }
        };
        next.vaults
            .get_mut(&id)
            .expect("the id was just found live or inserted")
            .last_opened = Some(now);
        self.commit(next)?;
        Ok(OpenOutcome::Opened { id, created })
    }

    pub fn locate(
        &mut self,
        missing: VaultId,
        folder: &Path,
        snapshot: &[String],
        confirm_low_overlap: bool,
        now: i64,
    ) -> Result<LocateOutcome, RegistryError> {
        let _lock = self.sync()?;
        if !self.registry.vaults.contains_key(&missing) {
            return Err(RegistryError::UnknownVault(missing));
        }
        let resolution = self.resolve_all()?;
        if resolution.live.iter().any(|v| v.id == missing) {
            return Err(RegistryError::NotMissing(missing));
        }
        if let Some(u) = resolution.unavailable.iter().find(|u| u.id == missing) {
            return Err(RegistryError::Unavailable {
                id: missing,
                error: u.error.clone(),
            });
        }
        let facts = self.facts(folder)?;
        if let Some(refused) = refusal(
            &facts,
            &resolution.others(None),
            &resolution.unavailable_paths(),
        ) {
            return Ok(LocateOutcome::Refused(refused));
        }
        if let Some(other) = Self::same_folder(&resolution.live, &facts)? {
            return Ok(LocateOutcome::AlreadyRegistered { other });
        }
        resolution.unavailable_at(&facts.path)?;
        if !snapshot.is_empty() {
            let case_sensitive = self
                .volume
                .is_case_sensitive(&facts.path)
                .map_err(io_at(&facts.path))?;
            let paths = folder_paths(&facts.path).map_err(io_at(&facts.path))?;
            if let Overlap::Low { percent } = overlap(snapshot, &paths, case_sensitive)
                && !confirm_low_overlap
            {
                return Ok(LocateOutcome::LowOverlap { percent });
            }
        }
        let bookmark = self.bookmarks.create(&facts.path)?;
        let mut next = self.registry.clone();
        let entry = next
            .vaults
            .get_mut(&missing)
            .expect("checked present under the registry lock and nothing removed it since");
        entry.bookmark = bookmark;
        entry.last_path = facts.path;
        entry.last_opened = Some(now);
        self.commit(next)?;
        Ok(LocateOutcome::Assigned)
    }

    fn checked_target(base: &Path, relative: &Path) -> Result<Option<PathBuf>, RegistryError> {
        let target = base.join(relative);
        match fs::symlink_metadata(&target) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(source) => {
                return Err(RegistryError::Io {
                    path: target,
                    source,
                });
            }
            Ok(_) => {}
        }
        let real_base = fs::canonicalize(base).map_err(io_at(base))?;
        let real_target = fs::canonicalize(&target).map_err(io_at(&target))?;
        if real_target != real_base.join(relative) {
            return Err(RegistryError::OutsideBaseDir {
                path: target,
                base: base.to_owned(),
            });
        }
        Ok(Some(real_target))
    }

    pub fn remove_vault(&mut self, id: VaultId) -> Result<(), RegistryError> {
        let _lock = self.sync()?;
        if !self.registry.vaults.contains_key(&id) {
            return Err(RegistryError::UnknownVault(id));
        }
        let name = id.to_string();
        let targets = [
            Self::checked_target(&self.dirs.app_support, &Path::new("vaults").join(&name))?,
            Self::checked_target(&self.dirs.caches, Path::new(&name))?,
        ];
        let mut without = self.registry.clone();
        without.vaults.remove(&id);
        self.commit(without)?;
        let failures: Vec<RemoveFailure> = targets
            .into_iter()
            .flatten()
            .filter_map(|path| {
                fs::remove_dir_all(&path)
                    .err()
                    .map(|source| RemoveFailure { path, source })
            })
            .collect();
        if failures.is_empty() {
            Ok(())
        } else {
            Err(RegistryError::RemoveDir { id, failures })
        }
    }
}
