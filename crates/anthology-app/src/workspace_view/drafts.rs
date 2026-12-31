use std::collections::HashSet;
use std::path::{Path, PathBuf};

use anthology_vim::NoteId;
use gpui::{App, Context, Entity, Window};

use super::{WorkspaceView, vault_relative_path};
use crate::editor_state::EditorState;
use crate::editor_view::EditorView;
use crate::note_views::NoteView;

impl WorkspaceView {
    fn next_draft_display_name(&self, cx: &App) -> String {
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
                "Untitled".to_owned()
            } else {
                format!("Untitled {attempt}")
            };
            if !used.contains(&candidate) {
                return candidate;
            }
            attempt += 1;
        }
    }

    fn open_draft_in_dir(
        &mut self,
        target_dir: PathBuf,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> String {
        let display_name = self.next_draft_display_name(cx);
        let state = EditorState::new_draft(target_dir, display_name.clone());
        let note = NoteView::open(state);
        let tab = self.make_tab(note, window, cx);
        self.trigger_snapshot_if_dirty(None, cx);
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
        display_name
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
            vault_root
        } else {
            vault_root.join(folder_rel)
        };
        Some(self.open_draft_in_dir(target_dir, window, cx))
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
                vault_root
            }
        } else {
            vault_root
        };
        Some(self.open_draft_in_dir(target_dir, window, cx))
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

    pub(super) fn reveal_materialized_draft(&mut self, editor: &Entity<EditorView>, cx: &App) {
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
}
