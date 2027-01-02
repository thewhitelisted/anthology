use std::collections::{BTreeSet, HashSet};
use std::path::{Path, PathBuf};

use anthology_git::Cause;
use anthology_vim::NoteId;
use gpui::{App, Context, Entity, SharedString, Window, div, prelude::*, px};

use super::{ToastKind, WorkspaceView, vault_relative_path};
use crate::a11y::a11y_tooltip;
use crate::draft_recovery::{
    DraftRecoveryStore, RecoveryProblem, ReopenedDrafts, StoredDraft, is_same_folder,
};
use crate::editor_state::EditorState;
use crate::editor_view::EditorView;
use crate::note_views::NoteView;
use crate::vault_picker::vault_display_name;

const REOPENED_DRAFT_STATUS: &str = "Recovered draft, not saved to the vault yet";

fn joined(names: &BTreeSet<String>) -> String {
    names.iter().cloned().collect::<Vec<_>>().join(", ")
}

impl WorkspaceView {
    fn next_draft_display_name(&self, base: &str, cx: &App) -> String {
        let mut used = HashSet::new();
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                if let Some(name) = tab.editor.read(cx).note().text().draft_display_name() {
                    used.insert(name.to_owned());
                }
            }
        }
        let mut attempt = 1usize;
        loop {
            let candidate = if attempt == 1 {
                base.to_owned()
            } else {
                format!("{base} {attempt}")
            };
            if !used.contains(&candidate) {
                return candidate;
            }
            attempt += 1;
        }
    }

    fn open_draft_in_dir(
        &mut self,
        vault_root: PathBuf,
        target_dir: PathBuf,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> String {
        let display_name = self.next_draft_display_name("Untitled", cx);
        let state = EditorState::new_draft(vault_root, target_dir, display_name.clone());
        self.open_draft_state(state, window, cx);
        display_name
    }

    fn open_draft_state(
        &mut self,
        state: EditorState,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let note = NoteView::open(state);
        let tab = self.make_tab(note, window, cx);
        self.trigger_version(Cause::TabSwitch, cx);
        self.versions.clear_preview();
        self.agenda.set_open(false);
        self.workspace.open_tab(tab);
        self.scroll_active_tab_into_view(self.workspace.focused_pane());
        if self.versions.is_open() {
            self.refresh_versions_panel(cx);
        }
        self.refresh_backlinks_for_active(cx);
        self.focus_current(window, cx);
        self.save_session(cx);
        cx.notify();
    }

    pub fn new_note_in_folder(
        &mut self,
        folder_rel: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<String> {
        let vault_root = self.vault.as_ref()?.root().to_path_buf();
        if !folder_rel.as_os_str().is_empty()
            && (!anthology_vault::watcher::is_vault_relative(folder_rel)
                || anthology_vault::watcher::is_hidden(folder_rel))
        {
            return None;
        }
        let target_dir = if folder_rel.as_os_str().is_empty() {
            vault_root.clone()
        } else {
            vault_root.join(folder_rel)
        };
        Some(self.open_draft_in_dir(vault_root, target_dir, window, cx))
    }

    pub fn create_new_note(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<String> {
        let vault_root = self.vault.as_ref()?.root().to_path_buf();
        let target_dir = if !self.agenda.is_open()
            && let Some(editor) = self.workspace.focused_tab().map(|tab| &tab.editor)
        {
            let text = editor.read(cx).note().text();
            if let Some(file_path) = text.file_path()
                && let Some(parent) = file_path.parent()
                && parent.starts_with(&vault_root)
            {
                parent.to_path_buf()
            } else if let Some(draft_dir) = text.draft_target_dir()
                && draft_dir.starts_with(&vault_root)
            {
                draft_dir.to_path_buf()
            } else {
                vault_root.clone()
            }
        } else {
            vault_root.clone()
        };
        Some(self.open_draft_in_dir(vault_root, target_dir, window, cx))
    }

    pub(super) fn active_link_base_rel(&self, cx: &App) -> Option<PathBuf> {
        let vault_root = self.vault.as_ref()?.root();
        let base = self
            .focused_editor()?
            .read(cx)
            .note()
            .text()
            .link_base_path()?;
        vault_relative_path(vault_root, &base)
    }

    pub(super) fn note_id_of_open_view(&self, note: &NoteView, cx: &App) -> Option<NoteId> {
        self.workspace
            .panes()
            .iter()
            .flat_map(|pane| pane.tabs())
            .map(|tab| tab.editor.read(cx))
            .find(|editor| editor.note().shows_same_note(note))
            .map(EditorView::note_id)
    }

    pub(super) fn retarget_drafts(&self, from_rel: &Path, to_rel: &Path, cx: &mut Context<Self>) {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return;
        };
        let (from, to) = (vault_root.join(from_rel), vault_root.join(to_rel));
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                if tab.editor.read(cx).note().text().is_draft() {
                    tab.editor
                        .update(cx, |editor, _| editor.state().retarget_draft(&from, &to));
                }
            }
        }
    }

    pub(super) fn adopt_materialized_draft(
        &mut self,
        editor: &Entity<EditorView>,
        cx: &App,
    ) -> bool {
        let (note_id, canonical) = {
            let view = editor.read(cx);
            let text = view.note().text();
            let Some(canonical) = text.canonical_path().map(Path::to_path_buf) else {
                return false;
            };
            (view.note_id(), canonical)
        };
        if self.note_paths.contains_key(&note_id) {
            return false;
        }
        self.note_ids.insert(canonical.clone(), note_id);
        self.note_paths.insert(note_id, canonical);
        true
    }

    pub(super) fn reveal_materialized_draft(
        &mut self,
        editor: &Entity<EditorView>,
        cx: &mut Context<Self>,
    ) {
        self.refresh_vault_note_count();
        let rel = {
            let text = editor.read(cx).note().text();
            self.vault
                .as_ref()
                .zip(text.file_path())
                .and_then(|(vault, path)| vault_relative_path(vault.root(), path))
        };
        if let Some(rel) = rel {
            self.sidebar
                .refresh_and_reveal_if_open(&rel, self.vault.as_deref());
        }
        if self.versions.is_open() {
            self.refresh_versions_panel(cx);
        }
    }

    pub fn enable_draft_recovery(
        &mut self,
        store: DraftRecoveryStore,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let mut messages: Vec<String> = Vec::new();
        if store.take_lost_marker() {
            self.add_draft_notice("Unsaved text was lost at an earlier quit");
            messages.push(
                "Unsaved draft text was lost at an earlier quit because it could not be written to disk."
                    .to_owned(),
            );
        }
        match store.prepare() {
            Ok(()) => {}
            Err(RecoveryProblem::DiskFull) => {
                store.log_failure("no space could be reserved for drafts: the disk is full");
                self.add_draft_notice("Disk is full: unsaved drafts may be lost at quit");
                messages.push("The disk is full. Unsaved drafts may be lost at quit.".to_owned());
            }
            Err(RecoveryProblem::Unusable(err)) => {
                store.log_failure(&format!("the draft recovery folder cannot be used: {err}"));
                self.add_draft_notice("Draft recovery folder cannot be used");
                messages.push(format!("The draft recovery folder cannot be used. {err}"));
            }
        }
        let mut is_error = !messages.is_empty();
        is_error |= self.reopen_stored_drafts(&store, &mut messages, window, cx);
        if !messages.is_empty()
            && self.toast_kind == ToastKind::Error
            && let Some(shown) = self.toast_message.take()
        {
            messages.insert(0, shown);
            is_error = true;
        }
        if is_error {
            self.show_error_toast(messages.join(" "), window, cx);
        } else if !messages.is_empty() {
            self.show_toast(messages.join(" "), window, cx);
        }
        self.draft_recovery = Some(store);
    }

    fn reopen_stored_drafts(
        &mut self,
        store: &DraftRecoveryStore,
        notice: &mut Vec<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return false;
        };
        let mut reopened = 0usize;
        let mut unreadable = 0usize;
        let mut waiting: BTreeSet<String> = BTreeSet::new();
        let mut moved_from: BTreeSet<String> = BTreeSet::new();
        for (path, record) in store.pending() {
            if cx.default_global::<ReopenedDrafts>().0.contains(&path) {
                continue;
            }
            let Some(mut record) = record else {
                unreadable += 1;
                continue;
            };
            let home = PathBuf::from(&record.vault_root);
            let mut status = REOPENED_DRAFT_STATUS.to_owned();
            let mut target_dir = vault_root.clone();
            if is_same_folder(&home, &vault_root) {
                if let Ok(below) = Path::new(&record.target_dir).strip_prefix(&home) {
                    target_dir.extend(below);
                }
                record.vault_root = vault_root.to_string_lossy().into_owned();
                record.target_dir = target_dir.to_string_lossy().into_owned();
            } else {
                let name = vault_display_name(&home);
                if home.is_dir() {
                    waiting.insert(name);
                    continue;
                }
                status = format!("Recovered draft from {name}, not saved to this vault yet");
                moved_from.insert(name);
            }
            cx.default_global::<ReopenedDrafts>().0.insert(path.clone());
            let name = self.next_draft_display_name("Recovered draft", cx);
            let stored = StoredDraft { path, record };
            let mut state =
                EditorState::reopened_draft(vault_root.clone(), target_dir, name, stored);
            state.set_status_message(status);
            self.open_draft_state(state, window, cx);
            reopened += 1;
        }
        if reopened > 0 {
            notice.push(match reopened {
                1 => {
                    "Recovered 1 unsaved draft from an earlier quit. Save it to keep it.".to_owned()
                }
                n => format!(
                    "Recovered {n} unsaved drafts from an earlier quit. Save them to keep them."
                ),
            });
        }
        if !moved_from.is_empty() {
            notice.push(format!(
                "This includes drafts from a vault that was not found: {}.",
                joined(&moved_from)
            ));
        }
        if !waiting.is_empty() {
            notice.push(format!(
                "Unsaved drafts are waiting in: {}.",
                joined(&waiting)
            ));
            self.add_draft_notice(match waiting.len() {
                1 => format!("Drafts waiting in {}", joined(&waiting)),
                n => format!("Drafts waiting in {n} other vaults"),
            });
        }
        if unreadable > 0 {
            self.add_draft_notice("Some recovered drafts could not be read");
            notice.push(format!(
                "Some recovered drafts ({unreadable}) could not be read. They are kept in {}.",
                store.dir().display()
            ));
        }
        unreadable > 0
    }

    fn add_draft_notice(&mut self, notice: impl Into<SharedString>) {
        self.draft_notices.push(notice.into());
    }

    pub fn draft_notices(&self) -> &[SharedString] {
        &self.draft_notices
    }

    pub(super) fn render_draft_notice(
        &self,
        notice: SharedString,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        div()
            .id(notice.clone())
            .debug_selector(|| "statusbar-draft-notice".to_owned())
            .max_w(px(300.0))
            .truncate()
            .cursor_pointer()
            .tooltip(a11y_tooltip(notice.clone(), self.theme.clone()))
            .text_color(self.theme.text_secondary)
            .child(notice.clone())
            .on_click(cx.listener(move |this, _, _, cx| {
                cx.stop_propagation();
                this.draft_notices.retain(|shown| *shown != notice);
                cx.notify();
            }))
    }

    pub(super) fn keep_drafts_on_forced_quit(&mut self, cx: &mut Context<Self>) {
        let store = self.draft_recovery.as_ref();
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let was_draft = tab.editor.read(cx).note().text().is_draft();
                let kept = tab.editor.update(cx, |editor, cx| {
                    cx.notify();
                    editor.state().keep_draft_for_next_launch(store)
                });
                if was_draft {
                    self.mark_editor_dirty(&tab.editor, cx);
                }
                if let Err(reason) = kept {
                    let message =
                        format!("the latest text of an unsaved draft was lost at quit: {reason}");
                    match store {
                        Some(store) => store.report_lost_draft(&message),
                        None => eprintln!("anthology-app: {message}"),
                    }
                }
            }
        }
    }

    pub(super) fn forget_discarded_draft(&self, closed: &Entity<EditorView>, cx: &mut App) {
        let still_open = self
            .note_id_of_open_view(closed.read(cx).note(), cx)
            .is_some();
        if !still_open {
            closed.update(cx, |editor, _| editor.state().forget_stored_draft());
        }
    }
}
