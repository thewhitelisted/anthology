use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use anthology_git::Cause;
use anthology_vault::disk_guard::{self, DiskHash, GuardedRead};
use gpui::{App, Context, Entity, Focusable, Global, Subscription, Task, Window};

use crate::editor_state::{EditStamp, OldText, ReloadError};
use crate::editor_view::{EditorView, Replacement};
use crate::note_views::NoteText;
use crate::vault_picker::VaultPaths;
use crate::vault_versions::{VaultVersions, VersionsEvent};
use crate::version_queue::{RequestId, Settlement};
use crate::versions::{QUIT_SNAPSHOT_TIMEOUT, SnapshotService};
use crate::workspace::TabState;

use super::WorkspaceView;

const MAX_RESTORE_TRIES: u32 = 3;
const LONGEST_HOLD: Duration = Duration::from_secs(20);

const RESTORE_BUSY: &str = "Another restore is still running, so nothing was restored";
const RESTORE_UNSAVED: &str = "This note could not be saved first, so nothing was restored";
const RESTORE_UNRECORDED: &str =
    "The current version could not be recorded, so nothing was restored";
const RESTORE_MOVING: &str = "The note kept changing, so nothing was restored";
const REPLACE_UNRECORDED: &str = "Your version could not be recorded, so your text was kept";
const REPLACE_UNVERSIONED: &str =
    "This note can\u{2019}t have versions, so no version was kept. Undo brings your text back";
const REPLACE_WITHOUT_VERSIONS: &str =
    "Versions are not available, so no version was kept. Undo brings your text back";
const REPLACE_NOT_TEXT: &str =
    "The file on disk is not text and no version can be kept, so your text was kept";
const VERSION_SAVED: &str = "Version saved";
const VERSION_UNCHANGED: &str = "No changes since the last version";
const VERSION_FAILED: &str = "The version could not be saved";
const NO_VERSIONS_HERE: &str = "Versions are not available here";

struct QuitDeadline(Instant);

impl Global for QuitDeadline {}

pub(super) fn begin_quit(cx: &mut App) {
    cx.set_global(QuitDeadline(Instant::now() + QUIT_SNAPSHOT_TIMEOUT));
}

pub(super) fn continue_quit(cx: &mut App) {
    if !cx.has_global::<QuitDeadline>() {
        begin_quit(cx);
    }
}

pub(super) fn end_quit(cx: &mut App) {
    if cx.has_global::<QuitDeadline>() {
        cx.remove_global::<QuitDeadline>();
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Seen {
    stamp: Option<EditStamp>,
    disk_hash: Option<DiskHash>,
}

impl Seen {
    fn of(editor: &Entity<EditorView>, cx: &App) -> Self {
        let text = editor.read(cx).note().text();
        Self {
            stamp: text.edit_stamp(),
            disk_hash: text.disk_hash(),
        }
    }

    fn still_holds(self, editor: &Entity<EditorView>, cx: &App) -> bool {
        let text = editor.read(cx).note().text();
        let on_disk = text
            .file_path()
            .and_then(|path| disk_guard::read_guarded(path).ok())
            .map(|read| read.disk_hash);
        text.close_state() == TabState::Clean
            && self == Self::of(editor, cx)
            && self.disk_hash == on_disk
    }
}

fn changed_on_disk(text: &NoteText<'_>) -> Option<GuardedRead> {
    let read = disk_guard::read_guarded(text.file_path()?).ok()?;
    (text.disk_hash() != Some(read.disk_hash)).then_some(read)
}

fn editable_text(editor: &Entity<EditorView>, cx: &App) -> Option<Vec<u8>> {
    let text = editor.read(cx).note().text();
    text.content().map(|content| content.to_bytes())
}

pub(crate) struct Restore {
    pub(crate) editor: Entity<EditorView>,
    pub(crate) rel_path: String,
    pub(crate) text: String,
}

struct PendingRestore {
    request: RequestId,
    restore: Restore,
    seen: Seen,
    tries: u32,
    _expiry: Task<()>,
}

struct PendingReplace {
    request: RequestId,
    editor: Entity<EditorView>,
    rel_path: String,
    replacement: Replacement,
    stamp: Option<EditStamp>,
    _expiry: Task<()>,
}

#[derive(Default)]
pub(crate) struct VersionFlow {
    versions: Option<Entity<VaultVersions>>,
    _events: Option<Subscription>,
    restore: Option<PendingRestore>,
    replaces: Vec<PendingReplace>,
    manual: Vec<RequestId>,
    from_outside: HashMap<String, Option<EditStamp>>,
}

impl WorkspaceView {
    pub fn init_vault_snapshots(
        &mut self,
        paths: &VaultPaths,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<(), String> {
        self.vault_db_path = Some(paths.db_path.clone());
        self.open_versions(
            |root| {
                SnapshotService::open_for_vault(
                    root,
                    &paths.external_repo_dir,
                    &paths.db_path,
                    Some(paths.stat_cache_path.clone()),
                )
            },
            window,
            cx,
        )
    }

    pub fn init_snapshots_in_memory(
        &mut self,
        external_repo_dir: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<(), String> {
        self.open_versions(
            |root| SnapshotService::open_in_memory_db(root, external_repo_dir),
            window,
            cx,
        )
    }

    fn open_versions(
        &mut self,
        open_service: impl FnOnce(&Path) -> Result<SnapshotService, String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<(), String> {
        let root = self
            .vault
            .as_ref()
            .ok_or_else(|| "no active vault".to_owned())?
            .root()
            .to_path_buf();
        let versions = VaultVersions::open(&root, || open_service(&root), cx)?;
        self.version_flow._events =
            Some(cx.subscribe_in(&versions, window, Self::on_versions_event));
        self.version_flow.versions = Some(versions);
        Ok(())
    }

    pub fn vault_versions(&self) -> Option<&Entity<VaultVersions>> {
        self.version_flow.versions.as_ref()
    }

    pub(crate) fn version_service(&self, cx: &App) -> Option<Arc<Mutex<SnapshotService>>> {
        self.vault_versions()
            .map(|versions| versions.read(cx).shared_service())
    }

    pub fn snapshot_service<'a>(&self, cx: &'a App) -> Option<MutexGuard<'a, SnapshotService>> {
        self.vault_versions()
            .and_then(|versions| versions.read(cx).service())
    }

    pub(super) fn refresh_version_branch(&self, cx: &mut Context<Self>) {
        if let Some(versions) = self.vault_versions().cloned() {
            versions.update(cx, |versions, _| versions.refresh_branch());
        }
    }

    pub(super) fn version_status_label(&self, now_secs: i64, cx: &App) -> String {
        self.vault_versions().map_or_else(
            || super::NO_SNAPSHOTS.to_owned(),
            |versions| versions.read(cx).status().label(now_secs),
        )
    }

    pub fn mark_path_dirty(&self, rel_path: impl Into<String>, cx: &mut Context<Self>) {
        if let Some(versions) = self.vault_versions().cloned() {
            versions.update(cx, |versions, cx| versions.edit(rel_path, cx));
        }
    }

    pub(super) fn mark_editor_dirty(&self, editor: &Entity<EditorView>, cx: &mut Context<Self>) {
        if let Some(rel) = self.editor_rel_path(editor, cx) {
            self.mark_path_dirty(rel, cx);
        }
    }

    pub(super) fn trigger_version(&self, cause: Cause, cx: &mut Context<Self>) {
        if let Some(versions) = self.vault_versions().cloned() {
            versions.update(cx, |versions, cx| versions.trigger(cause, cx));
        }
    }

    pub(super) fn finish_versions_before(&self, cause: Cause, cx: &mut Context<Self>) -> bool {
        let Some(versions) = self.vault_versions().cloned() else {
            return true;
        };
        let (cause, deadline) = match cx.try_global::<QuitDeadline>() {
            Some(quit) => (Cause::Quit, quit.0),
            None => (cause, Instant::now() + QUIT_SNAPSHOT_TIMEOUT),
        };
        versions.update(cx, |versions, cx| {
            versions.finish_before(cause, deadline, cx)
        })
    }

    pub fn save_version(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let Some(versions) = self.vault_versions().cloned() else {
            self.show_error_toast(NO_VERSIONS_HERE, window, cx);
            return;
        };
        for editor in self.open_editors() {
            editor.update(cx, |editor, cx| editor.flush_autosave(cx));
        }
        cx.defer_in(window, move |view, _, cx| {
            let request = versions.update(cx, |versions, cx| versions.save_now(cx));
            view.version_flow.manual.push(request);
        });
    }

    pub(super) fn open_editors(&self) -> Vec<Entity<EditorView>> {
        self.workspace
            .panes()
            .iter()
            .flat_map(|pane| pane.tabs().iter())
            .map(|tab| tab.editor.clone())
            .collect()
    }

    fn is_open(&self, editor: &Entity<EditorView>) -> bool {
        self.workspace
            .position_of(|tab| tab.editor == *editor)
            .is_some()
    }

    fn editor_rel_path(&self, editor: &Entity<EditorView>, cx: &App) -> Option<String> {
        let root = self.vault.as_ref()?.root();
        let text = editor.read(cx).note().text();
        Self::vault_rel_path(root, text.file_path()?)
    }

    fn on_versions_event(
        &mut self,
        _: &Entity<VaultVersions>,
        event: &VersionsEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        match event {
            VersionsEvent::Changed => {
                if self.versions.is_open() {
                    self.refresh_versions_panel(cx);
                }
                cx.notify();
            }
            VersionsEvent::Settled {
                request,
                settlement,
            } => self.on_version_settled(*request, *settlement, window, cx),
        }
    }

    fn on_version_settled(
        &mut self,
        request: RequestId,
        settlement: Settlement,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(at) = self
            .version_flow
            .manual
            .iter()
            .position(|manual| *manual == request)
        {
            self.version_flow.manual.remove(at);
            match settlement {
                Settlement::Recorded => self.show_toast(VERSION_SAVED, window, cx),
                Settlement::Unchanged | Settlement::NeverVersioned => {
                    self.show_toast(VERSION_UNCHANGED, window, cx)
                }
                Settlement::Failed => self.show_error_toast(VERSION_FAILED, window, cx),
            }
        } else if let Some(pending) = self
            .version_flow
            .restore
            .take_if(|pending| pending.request == request)
        {
            self.finish_restore(pending, settlement, window, cx);
        } else if let Some(at) = self
            .version_flow
            .replaces
            .iter()
            .position(|pending| pending.request == request)
        {
            let pending = self.version_flow.replaces.remove(at);
            self.finish_replace(pending, settlement, window, cx);
        }
    }

    fn expire_later(
        &self,
        request: RequestId,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Task<()> {
        cx.spawn_in(window, async move |this, cx| {
            cx.background_executor().timer(LONGEST_HOLD).await;
            let _ = this.update_in(cx, |view, window, cx| {
                view.on_version_settled(request, Settlement::Failed, window, cx);
            });
        })
    }

    pub(crate) fn restore_version(
        &mut self,
        restore: Restore,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        self.ask_to_restore(restore, 1, window, cx)
    }

    fn ask_to_restore(
        &mut self,
        restore: Restore,
        tries: u32,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(versions) = self.vault_versions().cloned() else {
            return false;
        };
        let held = restore.editor.read(cx).note().text().is_held();
        if self.version_flow.restore.is_some() || held {
            self.show_error_toast(RESTORE_BUSY, window, cx);
            return false;
        }
        if restore
            .editor
            .update(cx, |editor, cx| editor.flush_autosave(cx))
        {
            self.mark_editor_dirty(&restore.editor, cx);
        }
        if restore.editor.read(cx).note().text().close_state() != TabState::Clean {
            self.show_error_toast(RESTORE_UNSAVED, window, cx);
            return false;
        }
        let request = versions.update(cx, |versions, cx| {
            versions.before_restore(restore.rel_path.clone(), cx)
        });
        let Some(request) = request else {
            self.show_error_toast(RESTORE_BUSY, window, cx);
            return false;
        };
        restore
            .editor
            .update(cx, |editor, cx| editor.hold_typing(cx));
        self.version_flow.restore = Some(PendingRestore {
            request,
            seen: Seen::of(&restore.editor, cx),
            restore,
            tries,
            _expiry: self.expire_later(request, window, cx),
        });
        true
    }

    fn finish_restore(
        &mut self,
        pending: PendingRestore,
        settlement: Settlement,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let PendingRestore {
            restore,
            seen,
            tries,
            ..
        } = pending;
        let editor = restore.editor.clone();
        editor.update(cx, |editor, cx| editor.release_typing(cx));
        if settlement != Settlement::Recorded {
            self.show_error_toast(RESTORE_UNRECORDED, window, cx);
            self.follow_missed_change(&editor, window, cx);
            return;
        }
        if !self.is_open(&editor) {
            return;
        }
        if seen.still_holds(&editor, cx) {
            self.apply_restore(&restore, window, cx);
        } else if self.follow_missed_change(&editor, window, cx) {
            self.show_error_toast(RESTORE_MOVING, window, cx);
        } else if tries < MAX_RESTORE_TRIES {
            self.ask_to_restore(restore, tries + 1, window, cx);
        } else {
            self.show_error_toast(RESTORE_MOVING, window, cx);
        }
    }

    fn follow_missed_change(
        &mut self,
        editor: &Entity<EditorView>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let missed = {
            let text = editor.read(cx).note().text();
            text.close_state() == TabState::Clean && changed_on_disk(&text).is_some()
        };
        if missed && self.is_open(editor) {
            self.before_replace(editor, Replacement::FollowDisk, window, cx);
            return true;
        }
        false
    }

    fn apply_restore(&mut self, restore: &Restore, window: &mut Window, cx: &mut Context<Self>) {
        let editor = &restore.editor;
        let applied = editor.update(cx, |editor, cx| {
            editor.apply_restored_text(&restore.text, cx)
        });
        if applied {
            for sibling in self.open_editors() {
                let shared = sibling != *editor
                    && sibling
                        .read(cx)
                        .note()
                        .shows_same_note(editor.read(cx).note());
                if shared {
                    sibling.update(cx, |editor, cx| editor.sync_after_shared_restore(cx));
                }
            }
        }
        if self.versions.is_open() {
            self.refresh_versions_panel(cx);
        }
        window.focus(&editor.focus_handle(cx));
        cx.notify();
    }

    pub(super) fn before_replace(
        &mut self,
        editor: &Entity<EditorView>,
        replacement: Replacement,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let rel_path = self.editor_rel_path(editor, cx);
        let came_from_outside = replacement == Replacement::FollowDisk
            && rel_path.as_ref().is_some_and(|rel_path| {
                self.version_flow.from_outside.get(rel_path)
                    == Some(&editor.read(cx).note().text().edit_stamp())
            });
        if came_from_outside {
            let replaced = self.replace_editor_text(editor, replacement, OldText::OnlyUndo, cx);
            if !matches!(replaced, Err(ReloadError::NotText)) {
                return;
            }
        }
        let text = editable_text(editor, cx).map(|text| Arc::from(text.as_slice()));
        let (Some(versions), Some(rel_path), Some(text)) =
            (self.vault_versions().cloned(), rel_path, text)
        else {
            self.replace_if_kept(editor, replacement, Some(OldText::OnlyUndo), window, cx);
            return;
        };
        if replacement != Replacement::FollowDisk {
            self.version_flow.replaces.retain(|pending| {
                pending.rel_path != rel_path || pending.replacement != Replacement::FollowDisk
            });
        }
        let busy = editor.read(cx).note().text().is_held()
            || self
                .version_flow
                .replaces
                .iter()
                .any(|pending| pending.rel_path == rel_path);
        if busy {
            return;
        }
        if replacement != Replacement::FollowDisk {
            editor.update(cx, |editor, cx| editor.hold_typing(cx));
        }
        let stamp = editor.read(cx).note().text().edit_stamp();
        let request = versions.update(cx, |versions, cx| {
            versions.before_replace(rel_path.clone(), text, cx)
        });
        self.version_flow.replaces.push(PendingReplace {
            request,
            editor: editor.clone(),
            rel_path,
            replacement,
            stamp,
            _expiry: self.expire_later(request, window, cx),
        });
    }

    fn finish_replace(
        &mut self,
        pending: PendingReplace,
        settlement: Settlement,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let PendingReplace {
            editor,
            replacement,
            stamp,
            ..
        } = pending;
        let old_text = match settlement {
            Settlement::Recorded | Settlement::Unchanged => Some(OldText::HasVersion),
            Settlement::NeverVersioned => Some(OldText::OnlyUndo),
            Settlement::Failed => None,
        };
        if replacement != Replacement::FollowDisk {
            editor.update(cx, |editor, cx| editor.release_typing(cx));
        }
        if !self.is_open(&editor) {
            return;
        }
        let edited = editor.read(cx).note().text().edit_stamp() != stamp;
        let ask_again = match replacement {
            Replacement::FollowDisk => edited && old_text.is_some(),
            Replacement::TakeTheirs | Replacement::Reload => old_text.is_none(),
        };
        if ask_again && self.follow_missed_change(&editor, window, cx) {
            return;
        }
        self.replace_if_kept(&editor, replacement, old_text, window, cx);
        self.follow_missed_change(&editor, window, cx);
    }

    fn replace_if_kept(
        &mut self,
        editor: &Entity<EditorView>,
        replacement: Replacement,
        old_text: Option<OldText>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let on_disk = changed_on_disk(&editor.read(cx).note().text());
        let state = editor.read(cx).note().text().close_state();
        let follows = replacement == Replacement::FollowDisk;
        if follows && (state == TabState::Conflicted || on_disk.is_none()) {
            return;
        }
        let before = editable_text(editor, cx);
        let refusal = match old_text {
            None => Some(REPLACE_UNRECORDED),
            Some(_) if follows && state != TabState::Clean => None,
            Some(old_text) => match self.replace_editor_text(editor, replacement, old_text, cx) {
                Ok(()) => {
                    let text_changed = before.is_some() && before != editable_text(editor, cx);
                    if old_text == OldText::OnlyUndo && text_changed {
                        let notice = if self.vault_versions().is_some() {
                            REPLACE_UNVERSIONED
                        } else {
                            REPLACE_WITHOUT_VERSIONS
                        };
                        self.show_toast(notice, window, cx);
                    }
                    return;
                }
                Err(ReloadError::NotText) => Some(REPLACE_NOT_TEXT),
                Err(ReloadError::Read(_)) => return,
            },
        };
        if let Some(refusal) = refusal {
            self.show_error_toast(refusal, window, cx);
        }
        if follows && let Some(on_disk) = on_disk {
            editor.update(cx, |editor, cx| {
                editor.cancel_autosave();
                editor.state().trigger_external_conflict(on_disk.bytes);
                cx.notify();
            });
        }
    }

    fn replace_editor_text(
        &mut self,
        editor: &Entity<EditorView>,
        replacement: Replacement,
        old_text: OldText,
        cx: &mut Context<Self>,
    ) -> Result<(), ReloadError> {
        let replaced = editor.update(cx, |editor, cx| {
            editor.replace_now(replacement, old_text, cx)
        })?;
        if replaced && let Some(rel_path) = self.editor_rel_path(editor, cx) {
            let stamp = editor.read(cx).note().text().edit_stamp();
            self.version_flow
                .from_outside
                .insert(rel_path.clone(), stamp);
            self.mark_path_dirty(rel_path, cx);
        }
        Ok(())
    }
}
