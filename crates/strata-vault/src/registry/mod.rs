pub mod folder;
pub mod overlap;
pub mod store;
pub mod system;

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use thiserror::Error;

use folder::{FolderFacts, FolderIdentity, Refusal, find_linked_worktree, identify, refusal};
use overlap::{Overlap, folder_paths, overlap};
use store::{Entry, REGISTRY_FILE, Registry, VaultId};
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
    #[error("several registered vaults resolve to the same folder: {ids:?}")]
    DuplicateFolder { ids: Vec<VaultId> },
    #[error("{path} resolves outside {base}; refusing to delete it")]
    OutsideBaseDir { path: PathBuf, base: PathBuf },
    #[error("vault {id} was removed from the registry, but deleting {path} failed: {source}")]
    RemoveDir {
        id: VaultId,
        path: PathBuf,
        source: io::Error,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dirs {
    pub app_support: PathBuf,
    pub caches: PathBuf,
}

impl Dirs {
    pub fn for_home(home: &Path) -> Dirs {
        Dirs {
            app_support: home.join("Library/Application Support/Strata"),
            caches: home.join("Library/Caches/Strata"),
        }
    }

    pub fn registry_file(&self) -> PathBuf {
        self.app_support.join(REGISTRY_FILE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VaultStatus {
    Live { path: PathBuf },
    Missing { last_path: PathBuf },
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

    fn commit(&mut self, next: Registry) -> Result<(), RegistryError> {
        next.save(&self.dirs.registry_file())?;
        self.registry = next;
        Ok(())
    }

    fn resolve_all(&mut self) -> Result<Vec<LiveVault>, RegistryError> {
        let mut live = Vec::new();
        let mut next = self.registry.clone();
        for (id, entry) in &mut next.vaults {
            let Some(resolved) = self.bookmarks.resolve(&entry.bookmark)? else {
                continue;
            };
            let (path, identity) = match identify(&resolved.path) {
                Ok(found) => found,
                Err(RegistryError::Io { source, .. })
                    if source.kind() == io::ErrorKind::NotFound =>
                {
                    continue;
                }
                Err(RegistryError::NotAFolder(_)) => continue,
                Err(error) => return Err(error),
            };
            if resolved.stale {
                entry.bookmark = self.bookmarks.create(&path)?;
            }
            entry.last_path = path;
            live.push(LiveVault { id: *id, identity });
        }
        if next != self.registry {
            self.commit(next)?;
        }
        Ok(live)
    }

    pub fn statuses(&mut self) -> Result<Vec<(VaultId, VaultStatus)>, RegistryError> {
        let live = self.resolve_all()?;
        Ok(self
            .registry
            .vaults
            .iter()
            .map(|(id, entry)| {
                let status = if live.iter().any(|v| v.id == *id) {
                    VaultStatus::Live {
                        path: entry.last_path.clone(),
                    }
                } else {
                    VaultStatus::Missing {
                        last_path: entry.last_path.clone(),
                    }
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
        let facts = self.facts(folder)?;
        let live = self.resolve_all()?;
        let existing = Self::same_folder(&live, &facts)?;
        let others: Vec<(VaultId, FolderIdentity)> = live
            .into_iter()
            .filter(|v| Some(v.id) != existing)
            .map(|v| (v.id, v.identity))
            .collect();
        if let Some(refused) = refusal(&facts, &others) {
            return Ok(OpenOutcome::Refused(refused));
        }
        let mut next = self.registry.clone();
        let (id, created) = match existing {
            Some(id) => (id, false),
            None => {
                let bookmark = self.bookmarks.create(&facts.path)?;
                let id = VaultId::random();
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
        if !self.registry.vaults.contains_key(&missing) {
            return Err(RegistryError::UnknownVault(missing));
        }
        let live = self.resolve_all()?;
        if live.iter().any(|v| v.id == missing) {
            return Err(RegistryError::NotMissing(missing));
        }
        let facts = self.facts(folder)?;
        let others: Vec<(VaultId, FolderIdentity)> =
            live.iter().map(|v| (v.id, v.identity.clone())).collect();
        if let Some(refused) = refusal(&facts, &others) {
            return Ok(LocateOutcome::Refused(refused));
        }
        if let Some(other) = Self::same_folder(&live, &facts)? {
            return Ok(LocateOutcome::AlreadyRegistered { other });
        }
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
            .expect("checked present at the start and nothing removed it since");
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
        for path in targets.into_iter().flatten() {
            fs::remove_dir_all(&path).map_err(|source| RegistryError::RemoveDir {
                id,
                path: path.clone(),
                source,
            })?;
        }
        Ok(())
    }
}
