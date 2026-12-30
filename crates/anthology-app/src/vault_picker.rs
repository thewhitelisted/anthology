use std::env;
use std::fs::OpenOptions;
use std::io;
use std::path::{Path, PathBuf};

use anthology_git::{external_repo_path, last_snapshot_paths_at, snapshot_count_at};
use anthology_vault::registry::folder::{LinkedWorktree, Refusal, WORKTREE_TITLE, worktree_body};
use anthology_vault::registry::store::VaultId;
use anthology_vault::registry::system::{
    BookmarkError, Bookmarks, PathBookmarks, Resolved, SystemVolume, Volume,
};
use anthology_vault::registry::{
    Dirs, LocateOutcome, OpenOtherAction, OpenOutcome, RegistryError, VaultRegistry, VaultStatus,
    already_registered_dialog,
};

use crate::fuzzy_finder::collect_vault_notes;
use crate::session::SESSION_FILE_NAME;
use crate::vault::DiskVault;

pub const PICKER_HEADER: &str = "Open a vault \u{00B7} One vault per window";
pub const MISSING_LABEL: &str = "folder not found";
pub const SHEET_W: f32 = 420.0;
pub const PICKER_W: f32 = 580.0;
pub const VAULT_PICKER_WIN_W: f32 = 680.0;
pub const VAULT_PICKER_WIN_H: f32 = 500.0;
pub const VAULT_PICKER_MIN_W: f32 = 640.0;
pub const VAULT_PICKER_MIN_H: f32 = 440.0;
pub const VAULT_PICKER_SIDEBAR_W: f32 = 260.0;
pub const VAULT_PICKER_TITLEBAR_H: f32 = 40.0;
pub const EMPTY_VAULT_HELPER: &str =
    "Create a note or add Markdown files to this folder to get started.";

pub struct DynBookmarks(pub Box<dyn Bookmarks>);

impl Bookmarks for DynBookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        self.0.create(folder)
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        self.0.resolve(data)
    }

    fn start_access(&self, folder: &Path) -> bool {
        self.0.start_access(folder)
    }

    fn stop_access(&self, folder: &Path) {
        self.0.stop_access(folder);
    }
}

pub struct DynVolume(pub Box<dyn Volume>);

impl Volume for DynVolume {
    fn is_local(&self, folder: &Path) -> io::Result<bool> {
        self.0.is_local(folder)
    }

    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool> {
        self.0.is_case_sensitive(folder)
    }
}

pub trait SnapshotInspector {
    fn snapshot_count(&self, dirs: &Dirs, id: VaultId, vault_path: Option<&Path>) -> usize;
    fn last_snapshot_paths(
        &self,
        dirs: &Dirs,
        id: VaultId,
        vault_path: Option<&Path>,
    ) -> Vec<String>;
}

#[derive(Debug, Clone, Copy, Default)]
pub struct DiskSnapshotInspector;

impl SnapshotInspector for DiskSnapshotInspector {
    fn snapshot_count(&self, dirs: &Dirs, id: VaultId, vault_path: Option<&Path>) -> usize {
        let external = external_repo_path(&dirs.app_support, &id.to_string());
        snapshot_count_at(&external, vault_path)
    }

    fn last_snapshot_paths(
        &self,
        dirs: &Dirs,
        id: VaultId,
        vault_path: Option<&Path>,
    ) -> Vec<String> {
        let external = external_repo_path(&dirs.app_support, &id.to_string());
        last_snapshot_paths_at(&external, vault_path)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VaultPaths {
    pub session_path: PathBuf,
    pub external_repo_dir: PathBuf,
    pub db_path: PathBuf,
    pub stat_cache_path: PathBuf,
}

pub fn vault_paths_for_id(dirs: &Dirs, id: VaultId) -> VaultPaths {
    let name = id.to_string();
    let support_dir = dirs.app_support.join("vaults").join(&name);
    let cache_dir = dirs.caches.join(&name);
    VaultPaths {
        session_path: support_dir.join(SESSION_FILE_NAME),
        external_repo_dir: support_dir.join("repo.git"),
        db_path: cache_dir.join("index.db"),
        stat_cache_path: cache_dir.join("stat_cache.json"),
    }
}

pub fn vault_display_name(path: &Path) -> String {
    path.file_name().map_or_else(
        || path.display().to_string(),
        |n| n.to_string_lossy().into_owned(),
    )
}

pub fn shorten_path_with_home(path: &Path, home: Option<&Path>) -> String {
    if let Some(home) = home {
        if path == home {
            return "~".to_owned();
        }
        if let Ok(rel) = path.strip_prefix(home) {
            return format!("~/{}", rel.display());
        }
    }
    path.display().to_string()
}

pub fn shorten_home_path(path: &Path) -> String {
    let home = env::var_os("HOME").map(PathBuf::from);
    shorten_path_with_home(path, home.as_deref())
}

pub fn format_with_commas(n: usize) -> String {
    let digits = n.to_string();
    let len = digits.len();
    if len <= 3 {
        return digits;
    }
    let mut out = String::with_capacity(len + (len - 1) / 3);
    for (idx, ch) in digits.chars().enumerate() {
        if idx > 0 && (len - idx).is_multiple_of(3) {
            out.push(',');
        }
        out.push(ch);
    }
    out
}

pub fn format_last_opened(last_opened: Option<i64>, now: i64) -> String {
    let Some(ts) = last_opened else {
        return "Never opened".to_owned();
    };
    let delta = now.saturating_sub(ts);
    if delta < 60 {
        "Just now".to_owned()
    } else if delta < 3600 {
        format!("{}m ago", delta / 60)
    } else if delta < 86_400 {
        format!("{}h ago", delta / 3600)
    } else {
        format!("{}d ago", delta / 86_400)
    }
}

pub fn create_new_note_in_dir(dir: &Path) -> io::Result<PathBuf> {
    let mut attempt = 1usize;
    loop {
        let file_name = if attempt == 1 {
            "Untitled.md".to_owned()
        } else {
            format!("Untitled {attempt}.md")
        };
        let path = dir.join(file_name);
        match OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(_) => return Ok(path),
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                attempt += 1;
            }
            Err(err) => return Err(err),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecentVaultItem {
    pub id: VaultId,
    pub name: String,
    pub path: PathBuf,
    pub note_count: usize,
    pub last_opened: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MissingVaultItem {
    pub id: VaultId,
    pub name: String,
    pub last_path: PathBuf,
    pub last_opened: Option<i64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FolderPickOrigin {
    OpenFolder,
    NewVault,
    Locate(VaultId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RefusalKind {
    Nested { other_name: String },
    NetworkVolume,
    LinkedWorktree(LinkedWorktree),
}

impl RefusalKind {
    pub fn title(&self) -> String {
        match self {
            Self::Nested { other_name } => {
                format!("This folder is inside, or contains, the vault '{other_name}'.")
            }
            Self::NetworkVolume => "Anthology can't watch network folders reliably.".to_owned(),
            Self::LinkedWorktree(_) => WORKTREE_TITLE.to_owned(),
        }
    }

    pub fn body(&self) -> String {
        match self {
            Self::Nested { .. } => {
                "Vaults can't overlap, because both would track the same files.".to_owned()
            }
            Self::NetworkVolume => {
                "Changes from other machines could be missed. Use a folder on this Mac, including a synced folder like iCloud Drive."
                    .to_owned()
            }
            Self::LinkedWorktree(worktree) => worktree_body(worktree),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VaultSheet {
    ConfirmRemoveMissing {
        vault_id: VaultId,
        vault_name: String,
        folder_path: PathBuf,
    },
    Refusal {
        kind: RefusalKind,
        folder_path: PathBuf,
        origin: FolderPickOrigin,
    },
    AlreadyRegistered {
        missing_id: VaultId,
        missing_name: String,
        other_id: VaultId,
        other_name: String,
        other_path: PathBuf,
        other_is_open: bool,
        other_snapshot_count: usize,
        folder_path: PathBuf,
    },
    LowOverlap {
        missing_id: VaultId,
        missing_name: String,
        folder_path: PathBuf,
        percent: u8,
    },
}

impl VaultSheet {
    pub fn folder_path(&self) -> &Path {
        match self {
            Self::ConfirmRemoveMissing { folder_path, .. }
            | Self::Refusal { folder_path, .. }
            | Self::AlreadyRegistered { folder_path, .. }
            | Self::LowOverlap { folder_path, .. } => folder_path,
        }
    }

    pub fn title(&self) -> String {
        match self {
            Self::ConfirmRemoveMissing { vault_name, .. } => {
                format!("Remove '{vault_name}' from Anthology?")
            }
            Self::Refusal { kind, .. } => kind.title(),
            Self::AlreadyRegistered { other_name, .. } => {
                format!("This folder is already the vault '{other_name}'.")
            }
            Self::LowOverlap { missing_name, .. } => {
                format!("This folder doesn't look like '{missing_name}'.")
            }
        }
    }

    pub fn body(&self) -> String {
        match self {
            Self::ConfirmRemoveMissing { vault_name, .. } => format!(
                "Remove '{vault_name}' from Anthology? Its snapshot history will be permanently deleted and can't be recovered. The folder and its Git history aren't touched, if you find them later."
            ),
            Self::Refusal { kind, .. } => kind.body(),
            Self::AlreadyRegistered {
                missing_name,
                other_name,
                other_is_open,
                ..
            } => {
                if *other_is_open {
                    format!(
                        "You're locating '{missing_name}', but this folder belongs to '{other_name}', which is open in another window."
                    )
                } else {
                    format!(
                        "You're locating '{missing_name}', but this folder belongs to '{other_name}'."
                    )
                }
            }
            Self::LowOverlap {
                missing_name,
                percent,
                ..
            } => format!(
                "This folder doesn't look like '{missing_name}'. Only {percent}% of its files match the last snapshot."
            ),
        }
    }

    pub fn already_registered_primary_label(&self) -> Option<String> {
        let Self::AlreadyRegistered {
            other_name,
            other_is_open,
            ..
        } = self
        else {
            return None;
        };
        let dialog = already_registered_dialog(*other_is_open);
        let label = match dialog.primary {
            OpenOtherAction::SwitchTo => format!("Switch to '{other_name}'"),
            OpenOtherAction::OpenInstead => format!("Open '{other_name}' instead"),
        };
        Some(label)
    }

    pub fn already_registered_remove_label(&self) -> Option<String> {
        let Self::AlreadyRegistered {
            other_name,
            other_snapshot_count,
            ..
        } = self
        else {
            return None;
        };
        let noun = if *other_snapshot_count == 1 {
            "snapshot"
        } else {
            "snapshots"
        };
        Some(format!(
            "Remove '{other_name}' (deletes {other_snapshot_count} {noun})"
        ))
    }

    pub fn already_registered_remove_enabled(&self) -> bool {
        match self {
            Self::AlreadyRegistered { other_is_open, .. } => {
                already_registered_dialog(*other_is_open).remove_enabled
            }
            _ => false,
        }
    }

    pub fn already_registered_disabled_hint(&self) -> Option<String> {
        let Self::AlreadyRegistered {
            other_name,
            other_is_open,
            ..
        } = self
        else {
            return None;
        };
        if *other_is_open {
            Some(format!(
                "Close the '{other_name}' window first to remove it."
            ))
        } else {
            None
        }
    }
}

pub struct VaultRegistryController {
    dirs: Dirs,
    registry: VaultRegistry<DynBookmarks, DynVolume>,
    inspector: Box<dyn SnapshotInspector>,
}

impl VaultRegistryController {
    pub fn load_default(dirs: Dirs) -> Result<Self, RegistryError> {
        Self::load_with(
            dirs,
            Box::new(PathBookmarks),
            Box::new(SystemVolume),
            Box::new(DiskSnapshotInspector),
        )
    }

    pub fn load_with(
        dirs: Dirs,
        bookmarks: Box<dyn Bookmarks>,
        volume: Box<dyn Volume>,
        inspector: Box<dyn SnapshotInspector>,
    ) -> Result<Self, RegistryError> {
        let registry =
            VaultRegistry::load(dirs.clone(), DynBookmarks(bookmarks), DynVolume(volume))?;
        Ok(Self {
            dirs,
            registry,
            inspector,
        })
    }

    pub fn dirs(&self) -> &Dirs {
        &self.dirs
    }

    pub fn vault_paths(&self, id: VaultId) -> VaultPaths {
        vault_paths_for_id(&self.dirs, id)
    }

    pub fn vault_name(&self, id: VaultId) -> String {
        self.registry
            .registry()
            .vaults
            .get(&id)
            .map(|entry| vault_display_name(&entry.last_path))
            .unwrap_or_else(|| id.to_string())
    }

    pub fn vault_last_path(&self, id: VaultId) -> Option<PathBuf> {
        self.registry
            .registry()
            .vaults
            .get(&id)
            .map(|entry| entry.last_path.clone())
    }

    pub fn list_vaults(
        &mut self,
    ) -> Result<(Vec<RecentVaultItem>, Vec<MissingVaultItem>), RegistryError> {
        let statuses = self.registry.statuses()?;
        let mut recent = Vec::new();
        let mut missing = Vec::new();
        for (id, status) in statuses {
            let last_opened = self
                .registry
                .registry()
                .vaults
                .get(&id)
                .and_then(|e| e.last_opened);
            match status {
                VaultStatus::Live { path } => {
                    let note_count = DiskVault::open(&path)
                        .map(|vault| collect_vault_notes(&vault).len())
                        .unwrap_or(0);
                    recent.push(RecentVaultItem {
                        id,
                        name: vault_display_name(&path),
                        path,
                        note_count,
                        last_opened,
                    });
                }
                VaultStatus::Missing { last_path } => {
                    missing.push(MissingVaultItem {
                        id,
                        name: vault_display_name(&last_path),
                        last_path,
                        last_opened,
                    });
                }
                VaultStatus::Unavailable { last_path, .. } => {
                    missing.push(MissingVaultItem {
                        id,
                        name: vault_display_name(&last_path),
                        last_path,
                        last_opened,
                    });
                }
            }
        }
        recent.sort_by(|a, b| {
            b.last_opened
                .cmp(&a.last_opened)
                .then_with(|| a.name.cmp(&b.name))
                .then_with(|| a.path.cmp(&b.path))
        });
        missing.sort_by(|a, b| {
            b.last_opened
                .cmp(&a.last_opened)
                .then_with(|| a.name.cmp(&b.name))
                .then_with(|| a.last_path.cmp(&b.last_path))
        });
        Ok((recent, missing))
    }

    pub fn last_opened_live_vault(&mut self) -> Result<Option<(VaultId, PathBuf)>, RegistryError> {
        let (recent, _) = self.list_vaults()?;
        Ok(recent
            .into_iter()
            .find(|item| item.last_opened.is_some())
            .map(|item| (item.id, item.path)))
    }

    pub fn open_folder(
        &mut self,
        folder: &Path,
        now: i64,
    ) -> Result<Result<(VaultId, PathBuf, bool), RefusalKind>, RegistryError> {
        match self.registry.open_folder(folder, now)? {
            OpenOutcome::Opened { id, created } => {
                let path = self
                    .vault_last_path(id)
                    .unwrap_or_else(|| folder.to_path_buf());
                Ok(Ok((id, path, created)))
            }
            OpenOutcome::Refused(refusal) => Ok(Err(self.describe_refusal(refusal))),
        }
    }

    pub fn locate_folder(
        &mut self,
        missing_id: VaultId,
        folder: &Path,
        confirm_low_overlap: bool,
        now: i64,
        other_is_open: impl Fn(VaultId) -> bool,
    ) -> Result<LocateAction, RegistryError> {
        let missing_name = self.vault_name(missing_id);
        let snapshot_paths = self
            .inspector
            .last_snapshot_paths(&self.dirs, missing_id, None);
        match self.registry.locate(
            missing_id,
            folder,
            &snapshot_paths,
            confirm_low_overlap,
            now,
        )? {
            LocateOutcome::Refused(refusal) => {
                let kind = self.describe_refusal(refusal);
                Ok(LocateAction::ShowSheet(VaultSheet::Refusal {
                    kind,
                    folder_path: folder.to_path_buf(),
                    origin: FolderPickOrigin::Locate(missing_id),
                }))
            }
            LocateOutcome::AlreadyRegistered { other } => {
                let other_path = self
                    .vault_last_path(other)
                    .unwrap_or_else(|| folder.to_path_buf());
                let other_name = vault_display_name(&other_path);
                let other_snapshot_count =
                    self.inspector
                        .snapshot_count(&self.dirs, other, Some(&other_path));
                Ok(LocateAction::ShowSheet(VaultSheet::AlreadyRegistered {
                    missing_id,
                    missing_name,
                    other_id: other,
                    other_name,
                    other_path,
                    other_is_open: other_is_open(other),
                    other_snapshot_count,
                    folder_path: folder.to_path_buf(),
                }))
            }
            LocateOutcome::LowOverlap { percent } => {
                Ok(LocateAction::ShowSheet(VaultSheet::LowOverlap {
                    missing_id,
                    missing_name,
                    folder_path: folder.to_path_buf(),
                    percent,
                }))
            }
            LocateOutcome::Assigned => {
                let path = self
                    .vault_last_path(missing_id)
                    .unwrap_or_else(|| folder.to_path_buf());
                Ok(LocateAction::Assigned {
                    id: missing_id,
                    path,
                })
            }
        }
    }

    pub fn remove_vault(&mut self, id: VaultId) -> Result<(), RegistryError> {
        self.registry.remove_vault(id)
    }

    fn describe_refusal(&self, refusal: Refusal) -> RefusalKind {
        match refusal {
            Refusal::NetworkVolume => RefusalKind::NetworkVolume,
            Refusal::LinkedWorktree(worktree) => RefusalKind::LinkedWorktree(worktree),
            Refusal::Nested { other, .. } => RefusalKind::Nested {
                other_name: self.vault_name(other),
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LocateAction {
    ShowSheet(VaultSheet),
    Assigned { id: VaultId, path: PathBuf },
}

#[derive(Debug, Clone, Default)]
pub struct VaultPickerState {
    pub recent: Vec<RecentVaultItem>,
    pub missing: Vec<MissingVaultItem>,
    pub selected_recent: usize,
    pub can_dismiss: bool,
    pub sheet: Option<VaultSheet>,
    pub error: Option<String>,
}

impl VaultPickerState {
    pub fn new(
        recent: Vec<RecentVaultItem>,
        missing: Vec<MissingVaultItem>,
        can_dismiss: bool,
    ) -> Self {
        Self {
            recent,
            missing,
            selected_recent: 0,
            can_dismiss,
            sheet: None,
            error: None,
        }
    }

    pub fn refresh(&mut self, recent: Vec<RecentVaultItem>, missing: Vec<MissingVaultItem>) {
        self.recent = recent;
        self.missing = missing;
        if self.recent.is_empty() {
            self.selected_recent = 0;
        } else if self.selected_recent >= self.recent.len() {
            self.selected_recent = self.recent.len() - 1;
        }
    }

    pub fn selected_vault(&self) -> Option<&RecentVaultItem> {
        self.recent.get(self.selected_recent)
    }

    pub fn move_up(&mut self) {
        if self.recent.is_empty() {
            self.selected_recent = 0;
            return;
        }
        if self.selected_recent == 0 {
            self.selected_recent = self.recent.len() - 1;
        } else {
            self.selected_recent -= 1;
        }
    }

    pub fn move_down(&mut self) {
        if self.recent.is_empty() {
            self.selected_recent = 0;
            return;
        }
        self.selected_recent = (self.selected_recent + 1) % self.recent.len();
    }

    pub fn select_recent(&mut self, index: usize) {
        if index < self.recent.len() {
            self.selected_recent = index;
        }
    }

    pub fn primary_open_label(&self) -> String {
        match self.selected_vault() {
            Some(item) => format!("Open {}", item.name),
            None => "Open".to_owned(),
        }
    }
}
