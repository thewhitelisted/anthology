use gpui::Context;

use super::{EditorEvent, EditorView};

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
            self.replace_now(replacement, cx);
        }
    }

    pub fn replace_now(&mut self, replacement: Replacement, cx: &mut Context<Self>) {
        match replacement {
            Replacement::TakeTheirs => {
                self.resolve_conflict_take_theirs(cx);
            }
            Replacement::Reload => self.reload_now(cx),
            Replacement::FollowDisk => {
                self.apply_external_reload(cx);
            }
        }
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
