use gpui::Context;

use super::{EditorEvent, EditorView};
use crate::editor_state::{OldText, ReloadError};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Replacement {
    TakeTheirs,
    Reload,
    FollowDisk,
}

impl EditorView {
    pub fn set_asks_before_replacing(&mut self, asks: bool) {
        self.asks_before_replacing = asks;
    }

    pub fn ask_to_replace(&mut self, replacement: Replacement, cx: &mut Context<Self>) {
        if self.asks_before_replacing {
            cx.emit(EditorEvent::BeforeReplace(replacement));
        } else {
            let _ = self.replace_now(replacement, OldText::OnlyUndo, cx);
        }
    }

    pub fn replace_now(
        &mut self,
        replacement: Replacement,
        old_text: OldText,
        cx: &mut Context<Self>,
    ) -> Result<bool, ReloadError> {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.snippets.clear();
        let reloaded = self.note.state().reload_replacing(old_text);
        cx.notify();
        let Some(applied) = reloaded? else {
            return Ok(false);
        };
        self.autosave_task = None;
        self.vim.notify_edited(&applied);
        self.vim.settle_normal_caret(&mut self.note.state());
        self.last_autosave_stamp = self.note.state().edit_stamp();
        if replacement == Replacement::TakeTheirs {
            self.conflict_diff_expanded = true;
        }
        Ok(true)
    }

    pub fn hold_typing(&mut self, cx: &mut Context<Self>) {
        self.autosave_task = None;
        self.note.state().set_held(true);
        cx.notify();
    }

    pub fn release_typing(&mut self, cx: &mut Context<Self>) {
        let was_held = self.note.state().is_held();
        self.note.state().set_held(false);
        if was_held && self.note.state().should_autosave() {
            self.last_autosave_stamp = None;
        }
        cx.notify();
    }
}
