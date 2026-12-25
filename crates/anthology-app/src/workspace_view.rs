use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anthology_vim::CommandName;
use gpui::{
    Animation, AnimationExt, App, Context, Entity, FocusHandle, Focusable, FontWeight, IntoElement,
    KeyBinding, KeyDownEvent, MouseButton, SharedString, Subscription, Task, Window, actions, div,
    ease_out_quint, prelude::*, px, rgba,
};

use crate::caret_blink::CaretBlink;
use crate::command_registry::{CommandAction, CommandRegistry};
use crate::editor_state::EditorState;
use crate::editor_view::{EditorEvent, EditorView, Quit};
use crate::full_text_search::{FullTextSearchState, VaultSearchIndex};
use crate::note_views::NoteView;
use crate::quick_open::{QuickOpenMode, QuickOpenState};
use crate::session::{Session, SessionPane, SessionTab, relative_session_path, resolve_session};
use crate::theme::EditorTheme;
use crate::vault::VaultSource;
use crate::workspace::{Closing, TabState, Workspace};

actions!(
    anthology_workspace,
    [
        SplitRight,
        CloseActiveTab,
        OpenFileFinder,
        OpenCommandPalette,
        OpenFullTextSearch,
    ]
);

pub const TITLEBAR_H: f32 = 40.0;
pub const PANE_TAB_H: f32 = 24.0;
pub const STATUSBAR_H: f32 = 26.0;
pub const TRAFFIC_LIGHTS_W: f32 = 78.0;
pub const INACTIVE_PANE_OPACITY: f32 = 0.92;
pub const PALETTE_W: f32 = 640.0;
pub const SEARCH_W: f32 = 760.0;
pub const MODAL_TOP: f32 = 68.0;
pub const MODAL_INPUT_H: f32 = 48.0;
pub const MODAL_ROW_H: f32 = 34.0;
pub const MODAL_VISIBLE_ROWS: usize = 10;
pub const MODAL_ANIM_MS: u64 = 140;
pub const MODAL_ANIM_SLIDE_PX: f32 = -10.0;
pub const NO_SNAPSHOTS: &str = "No snapshots yet";
pub const LIVE_PREVIEW: &str = "Live preview";
pub const UNSAVED_DOT: &str = "\u{25CF}";
pub const CLOSE_CROSS: &str = "\u{00D7}";
pub const UNSAVED_CLOSE_VIM: &str = "Unsaved changes (use :w to save or :q! to discard)";
pub const UNSAVED_CLOSE: &str = "Unsaved changes. Save with \u{2318}S";
pub const CONFLICTED_CLOSE: &str = "Cannot close: unresolved conflict banner";

pub fn bind_workspace_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new("cmd-\\", SplitRight, None),
        KeyBinding::new("cmd-w", CloseActiveTab, None),
        KeyBinding::new("cmd-p", OpenFileFinder, None),
        KeyBinding::new("cmd-o", OpenFileFinder, None),
        KeyBinding::new("cmd-shift-p", OpenCommandPalette, None),
        KeyBinding::new("cmd-shift-f", OpenFullTextSearch, None),
    ]);
}

pub fn bind_quit(cx: &mut App) {
    cx.on_action(|_: &Quit, cx| {
        cx.defer(|cx| {
            if allows_quit(cx) {
                cx.quit();
            }
        });
    });
}

pub fn allows_quit(cx: &mut App) -> bool {
    let active = cx.active_window();
    let mut windows = cx.windows();
    windows.sort_by_key(|window| Some(*window) != active);
    for window in windows {
        let Some(workspace) = window.downcast::<WorkspaceView>() else {
            continue;
        };
        let allowed = workspace
            .update(cx, |view, window, cx| {
                let allowed = view.allows_window_close(window, cx);
                if !allowed {
                    window.activate_window();
                }
                allowed
            })
            .expect("a listed window is open and not mid-update outside its own handlers");
        if !allowed {
            return false;
        }
    }
    true
}

pub fn tab_title(file: Option<&Path>) -> String {
    match file.and_then(Path::file_name) {
        Some(name) => {
            let name = name.to_string_lossy();
            name.strip_suffix(".md").unwrap_or(&name).to_owned()
        }
        None => "Scratch".to_owned(),
    }
}

pub fn status_fields(
    vault_name: Option<&str>,
    line: usize,
    column: usize,
    message: &str,
) -> Vec<String> {
    let mut fields: Vec<String> = vault_name.map(str::to_owned).into_iter().collect();
    fields.push(NO_SNAPSHOTS.to_owned());
    fields.push(format!("Ln {line}, Col {column}"));
    fields.push(LIVE_PREVIEW.to_owned());
    if !message.is_empty() {
        fields.push(message.to_owned());
    }
    fields
}

pub fn empty_status_fields(vault_name: Option<&str>, notice: Option<&str>) -> Vec<String> {
    vault_name
        .into_iter()
        .chain([NO_SNAPSHOTS])
        .chain(notice)
        .map(str::to_owned)
        .collect()
}

pub fn refused_close_message(closing: Closing, vim_enabled: bool) -> Option<&'static str> {
    match closing {
        Closing::KeepUnsaved { .. } if vim_enabled => Some(UNSAVED_CLOSE_VIM),
        Closing::KeepUnsaved { .. } => Some(UNSAVED_CLOSE),
        Closing::KeepConflicted { .. } => Some(CONFLICTED_CLOSE),
        Closing::Tab { .. } | Closing::Window => None,
    }
}

pub fn tab_marker(dirty: bool) -> &'static str {
    if dirty { UNSAVED_DOT } else { CLOSE_CROSS }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActiveModal {
    QuickOpen,
    FullTextSearch,
}

enum ModalOverlay {
    QuickOpen(QuickOpenState),
    FullTextSearch(FullTextSearchState),
}

struct Tab {
    editor: Entity<EditorView>,
    _subscriptions: [Subscription; 2],
}

impl Tab {
    fn state(&self, cx: &App) -> TabState {
        self.editor.read(cx).note().text().close_state()
    }

    fn shows_same_note(&self, other: &Tab, cx: &App) -> bool {
        self.editor
            .read(cx)
            .note()
            .shows_same_note(other.editor.read(cx).note())
    }
}

pub struct WorkspaceView {
    vault: Option<Box<dyn VaultSource>>,
    workspace: Workspace<Tab>,
    notice: Option<String>,
    theme: EditorTheme,
    focus_handle: FocusHandle,
    modal_focus: FocusHandle,
    modal: Option<ModalOverlay>,
    modal_open_id: u64,
    modal_blink: CaretBlink,
    modal_blink_task: Option<Task<()>>,
    registry: CommandRegistry,
    search_index: Option<VaultSearchIndex>,
    session_path: Option<PathBuf>,
}

impl WorkspaceView {
    pub fn new(
        vault: Option<Box<dyn VaultSource>>,
        initial: Option<EditorState>,
        notice: Option<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let this = cx.weak_entity();
        window.on_window_should_close(cx, move |window, cx| {
            this.update(cx, |view, cx| view.allows_window_close(window, cx))
                .unwrap_or(true)
        });
        let mut view = Self {
            vault,
            workspace: Workspace::new(),
            notice,
            theme: EditorTheme::default(),
            focus_handle: cx.focus_handle(),
            modal_focus: cx.focus_handle(),
            modal: None,
            modal_open_id: 0,
            modal_blink: CaretBlink::new(Instant::now()),
            modal_blink_task: None,
            registry: CommandRegistry::new(),
            search_index: None,
            session_path: None,
        };
        if let Some(state) = initial {
            let tab = view.make_tab(NoteView::open(state), window, cx);
            view.workspace.open_tab(tab);
        }
        view
    }

    pub fn vault(&self) -> Option<&dyn VaultSource> {
        self.vault.as_deref()
    }

    pub fn focused_editor(&self) -> Option<&Entity<EditorView>> {
        self.workspace.focused_tab().map(|tab| &tab.editor)
    }

    pub fn tab_count(&self) -> usize {
        self.workspace
            .panes()
            .iter()
            .map(|pane| pane.tabs().len())
            .sum()
    }

    pub fn pane_count(&self) -> usize {
        self.workspace.panes().len()
    }

    pub fn active_modal(&self) -> Option<ActiveModal> {
        self.modal.as_ref().map(|modal| match modal {
            ModalOverlay::QuickOpen(_) => ActiveModal::QuickOpen,
            ModalOverlay::FullTextSearch(_) => ActiveModal::FullTextSearch,
        })
    }

    pub fn quick_open_mode(&self) -> Option<QuickOpenMode> {
        match self.modal.as_ref() {
            Some(ModalOverlay::QuickOpen(state)) => Some(state.mode()),
            _ => None,
        }
    }

    pub fn modal_query(&self) -> Option<&str> {
        self.modal.as_ref().map(|modal| match modal {
            ModalOverlay::QuickOpen(state) => state.query(),
            ModalOverlay::FullTextSearch(state) => state.query(),
        })
    }

    pub fn modal_selected_index(&self) -> Option<usize> {
        self.modal.as_ref().map(|modal| match modal {
            ModalOverlay::QuickOpen(state) => state.selected_index(),
            ModalOverlay::FullTextSearch(state) => state.selected_index(),
        })
    }

    pub fn modal_result_count(&self) -> usize {
        self.modal.as_ref().map_or(0, |modal| match modal {
            ModalOverlay::QuickOpen(state) => state.result_count(),
            ModalOverlay::FullTextSearch(state) => state.matches().len(),
        })
    }

    pub fn modal_caret_visible(&self, at: Instant) -> bool {
        self.modal.is_some() && self.modal_blink.visible(at)
    }

    pub fn set_search_index(&mut self, index: VaultSearchIndex) {
        self.search_index = Some(index);
    }

    pub fn set_session_path(&mut self, path: PathBuf) {
        self.session_path = Some(path);
    }

    pub fn session_snapshot(&self, cx: &App) -> Option<Session> {
        let vault_root = self.vault.as_ref()?.root();
        let mut panes = Vec::new();
        let mut focused_pane = 0usize;

        for (pane_idx, pane) in self.workspace.panes().iter().enumerate() {
            let mut tabs = Vec::new();
            let active_orig = pane.active_index().unwrap_or(0);
            let mut active_tab = 0usize;

            for (tab_idx, tab) in pane.tabs().iter().enumerate() {
                let editor = tab.editor.read(cx);
                let text = editor.note().text();
                let Some(file_path) = text.file_path() else {
                    continue;
                };
                let Some(rel) = relative_session_path(vault_root, file_path) else {
                    continue;
                };
                if tab_idx == active_orig {
                    active_tab = tabs.len();
                }
                tabs.push(SessionTab {
                    path: rel,
                    cursor_offset: text.cursor_offset(),
                });
            }

            if tabs.is_empty() {
                continue;
            }
            if active_tab >= tabs.len() {
                active_tab = tabs.len() - 1;
            }
            if pane_idx == self.workspace.focused_pane() {
                focused_pane = panes.len();
            }
            panes.push(SessionPane { active_tab, tabs });
        }

        if focused_pane >= panes.len() {
            focused_pane = panes.len().saturating_sub(1);
        }

        Some(Session {
            version: crate::session::SESSION_VERSION,
            focused_pane,
            panes,
        })
    }

    pub fn save_session(&self, cx: &App) {
        let Some(path) = self.session_path.as_ref() else {
            return;
        };
        let Some(session) = self.session_snapshot(cx) else {
            return;
        };
        let _ = session.save(path);
    }

    pub fn restore_session(
        &mut self,
        session: &Session,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> usize {
        let Some(vault_root) = self.vault.as_ref().map(|vault| vault.root().to_path_buf()) else {
            return 0;
        };
        let restored = resolve_session(session, &vault_root);
        let mut shared_views: HashMap<PathBuf, Entity<EditorView>> = HashMap::new();
        let mut built_panes: Vec<(Vec<Tab>, usize)> = Vec::new();

        for pane in restored.panes {
            let mut tabs = Vec::new();
            for item in pane.tabs {
                let note = if let Some(existing) = shared_views.get(&item.canonical_path) {
                    let mut view = existing.read(cx).note().another_view();
                    view.state().set_caret(item.cursor_offset);
                    view
                } else {
                    NoteView::open(item.state)
                };
                let tab = self.make_tab(note, window, cx);
                shared_views
                    .entry(item.canonical_path)
                    .or_insert_with(|| tab.editor.clone());
                tabs.push(tab);
            }
            if !tabs.is_empty() {
                built_panes.push((tabs, pane.active_tab));
            }
        }

        if !built_panes.is_empty() {
            self.workspace
                .replace_panes(built_panes, restored.focused_pane);
            self.focus_current(window, cx);
            cx.notify();
        }
        restored.skipped
    }

    pub fn restore_session_file(
        &mut self,
        path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> usize {
        let Some(session) = Session::load(path) else {
            return 0;
        };
        self.restore_session(&session, window, cx)
    }

    pub fn open_note_path(
        &mut self,
        rel_or_abs: &Path,
        split: bool,
        caret_offset: Option<usize>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let full_path = if rel_or_abs.is_absolute() {
            rel_or_abs.to_path_buf()
        } else if let Some(vault) = self.vault.as_ref() {
            vault.root().join(rel_or_abs)
        } else {
            return false;
        };
        let canonical = fs::canonicalize(&full_path).unwrap_or(full_path);

        if !split && let Some((pane, index)) = self.find_tab_by_path(&canonical, cx) {
            self.workspace.activate_tab(pane, index);
            if let Some(offset) = caret_offset {
                let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
                editor.update(cx, |editor, cx| editor.jump_to_offset(offset, cx));
            }
            self.focus_current(window, cx);
            self.save_session(cx);
            cx.notify();
            return true;
        }

        let note = if let Some((pane, index)) = self.find_tab_by_path(&canonical, cx) {
            let mut view = self.workspace.panes()[pane].tabs()[index]
                .editor
                .read(cx)
                .note()
                .another_view();
            if let Some(offset) = caret_offset {
                view.state().set_caret(offset);
            }
            view
        } else {
            let Ok(mut state) = EditorState::open_file(&canonical) else {
                return false;
            };
            if let Some(offset) = caret_offset {
                state.set_caret(offset);
            }
            NoteView::open(state)
        };

        let tab = self.make_tab(note, window, cx);
        if split && self.workspace.focused_tab().is_some() {
            self.workspace.split_right(move |_| tab);
        } else {
            self.workspace.open_tab(tab);
        }
        self.focus_current(window, cx);
        self.save_session(cx);
        cx.notify();
        true
    }

    fn find_tab_by_path(&self, canonical: &Path, cx: &App) -> Option<(usize, usize)> {
        self.workspace.position_of(|tab| {
            tab.editor
                .read(cx)
                .note()
                .text()
                .file_path()
                .is_some_and(|open| {
                    open == canonical
                        || fs::canonicalize(open).is_ok_and(|resolved| resolved == canonical)
                })
        })
    }

    pub fn allows_window_close(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let closing = self.workspace.closing_window(|tab| tab.state(cx));
        let (Closing::KeepUnsaved { pane, index } | Closing::KeepConflicted { pane, index }) =
            closing
        else {
            self.save_session(cx);
            return true;
        };
        self.workspace.activate_tab(pane, index);
        self.focus_current(window, cx);
        self.refuse(pane, index, closing, cx);
        false
    }

    pub fn focus_current(&self, window: &mut Window, cx: &mut App) {
        if self.modal.is_some() {
            window.focus(&self.modal_focus);
            return;
        }
        match self.workspace.focused_tab() {
            Some(tab) => window.focus(&tab.editor.focus_handle(cx)),
            None => window.focus(&self.focus_handle),
        }
    }

    fn ensure_search_index(&mut self) {
        if self.search_index.is_none()
            && let Some(vault) = self.vault.as_deref()
            && let Ok(index) = VaultSearchIndex::build_for_vault(vault)
        {
            self.search_index = Some(index);
        }
    }

    fn reset_modal_blink(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let now = Instant::now();
        self.modal_blink.set_focused(true, now);
        self.modal_blink.input(now);
        self.schedule_modal_blink(now, window, cx);
    }

    fn stop_modal_blink(&mut self) {
        self.modal_blink.set_focused(false, Instant::now());
        self.modal_blink_task = None;
    }

    fn schedule_modal_blink(&mut self, now: Instant, window: &mut Window, cx: &mut Context<Self>) {
        self.modal_blink_task = if self.modal.is_some() {
            self.modal_blink.next_change(now).map(|delay| {
                cx.spawn_in(window, async move |this, cx| {
                    cx.background_executor().timer(delay).await;
                    let _ = this.update(cx, |_, cx| cx.notify());
                })
            })
        } else {
            None
        };
    }

    fn open_quick_open(
        &mut self,
        mode: QuickOpenMode,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(ModalOverlay::QuickOpen(state)) = self.modal.as_mut() {
            if state.mode() == mode {
                self.close_modal(window, cx);
                return;
            }
            match mode {
                QuickOpenMode::Files => state.set_query(""),
                QuickOpenMode::Commands => state.set_query(">"),
            }
            self.reset_modal_blink(window, cx);
            window.focus(&self.modal_focus);
            cx.notify();
            return;
        }
        let initial_query = match mode {
            QuickOpenMode::Files => "",
            QuickOpenMode::Commands => ">",
        };
        let state =
            QuickOpenState::from_workspace(self.vault.as_deref(), &self.registry, initial_query);
        self.modal_open_id = self.modal_open_id.wrapping_add(1);
        self.modal = Some(ModalOverlay::QuickOpen(state));
        self.reset_modal_blink(window, cx);
        window.focus(&self.modal_focus);
        cx.notify();
    }

    fn open_full_text_search(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if matches!(self.modal, Some(ModalOverlay::FullTextSearch(_))) {
            self.close_modal(window, cx);
            return;
        }
        self.ensure_search_index();
        self.modal_open_id = self.modal_open_id.wrapping_add(1);
        self.modal = Some(ModalOverlay::FullTextSearch(FullTextSearchState::new()));
        self.reset_modal_blink(window, cx);
        window.focus(&self.modal_focus);
        cx.notify();
    }

    fn close_modal(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.modal.take().is_some() {
            self.stop_modal_blink();
            self.focus_current(window, cx);
            cx.notify();
        }
    }

    fn on_open_file_finder(
        &mut self,
        _: &OpenFileFinder,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_quick_open(QuickOpenMode::Files, window, cx);
    }

    fn on_open_command_palette(
        &mut self,
        _: &OpenCommandPalette,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_quick_open(QuickOpenMode::Commands, window, cx);
    }

    fn on_open_full_text_search(
        &mut self,
        _: &OpenFullTextSearch,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_full_text_search(window, cx);
    }

    fn execute_command_name(
        &mut self,
        name: &CommandName,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        match name.as_str() {
            "finder.open" => {
                self.open_quick_open(QuickOpenMode::Files, window, cx);
                return;
            }
            "palette.open" => {
                self.open_quick_open(QuickOpenMode::Commands, window, cx);
                return;
            }
            "search.open" => {
                self.open_full_text_search(window, cx);
                return;
            }
            "workspace.split_right" => {
                self.on_split_right(&SplitRight, window, cx);
                return;
            }
            _ => {}
        }
        if let Some(editor) = self.workspace.focused_tab().map(|tab| tab.editor.clone()) {
            editor.update(cx, |editor, cx| editor.execute_command(name, cx));
        }
    }

    fn confirm_modal(&mut self, split: bool, window: &mut Window, cx: &mut Context<Self>) {
        let Some(modal) = self.modal.take() else {
            return;
        };
        self.stop_modal_blink();
        match modal {
            ModalOverlay::QuickOpen(state) => match state.mode() {
                QuickOpenMode::Files => {
                    if let Some(entry) = state.selected_file() {
                        let path = entry.path.clone();
                        self.open_note_path(&path, split, None, window, cx);
                    } else {
                        self.focus_current(window, cx);
                        cx.notify();
                    }
                }
                QuickOpenMode::Commands => {
                    self.focus_current(window, cx);
                    if let Some(name) = state.selected_command().cloned() {
                        self.execute_command_name(&name, window, cx);
                    }
                    cx.notify();
                }
            },
            ModalOverlay::FullTextSearch(state) => {
                if let Some(hit) = state.selected_match() {
                    let path = hit.path.clone();
                    let offset = hit.byte_offset;
                    self.open_note_path(&path, split, Some(offset), window, cx);
                } else {
                    self.focus_current(window, cx);
                    cx.notify();
                }
            }
        }
    }

    fn on_modal_key_down(
        &mut self,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.modal.is_none() {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if key == "escape" {
            self.close_modal(window, cx);
            cx.stop_propagation();
            return;
        }

        if key == "enter" {
            self.confirm_modal(mods.platform, window, cx);
            cx.stop_propagation();
            return;
        }

        if mods.platform {
            return;
        }

        self.reset_modal_blink(window, cx);

        if key == "up" || (mods.control && key == "p") {
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_up(),
                    ModalOverlay::FullTextSearch(state) => state.move_up(),
                }
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" || (mods.control && key == "n") {
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_down(),
                    ModalOverlay::FullTextSearch(state) => state.move_down(),
                }
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "backspace" {
            let search_index = self.search_index.as_ref();
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => {
                        state.pop_char();
                    }
                    ModalOverlay::FullTextSearch(state) => {
                        state.pop_char(search_index);
                    }
                }
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if mods.alt && key.eq_ignore_ascii_case("c") {
            let search_index = self.search_index.as_ref();
            if let Some(ModalOverlay::FullTextSearch(state)) = self.modal.as_mut() {
                state.toggle_case_sensitive(search_index);
                cx.stop_propagation();
                cx.notify();
                return;
            }
        }

        if !mods.control
            && !mods.alt
            && let Some(text) = printable_input(keystroke)
        {
            let search_index = self.search_index.as_ref();
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.push_str(&text),
                    ModalOverlay::FullTextSearch(state) => state.push_str(&text, search_index),
                }
            }
            cx.stop_propagation();
            cx.notify();
        }
    }

    fn make_tab(&mut self, note: NoteView, window: &mut Window, cx: &mut Context<Self>) -> Tab {
        let editor = cx.new(|cx| EditorView::new(note, cx));
        let closing = cx.subscribe_in(&editor, window, Self::on_editor_event);
        let focus = editor.focus_handle(cx);
        let watched = editor.clone();
        let focusing = cx.on_focus_in(&focus, window, move |this, _, cx| {
            if let Some((pane, _)) = this.workspace.position_of(|tab| tab.editor == watched) {
                this.workspace.focus_pane(pane);
                cx.notify();
            }
        });
        Tab {
            editor,
            _subscriptions: [closing, focusing],
        }
    }

    fn on_editor_event(
        &mut self,
        editor: &Entity<EditorView>,
        event: &EditorEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        match event {
            EditorEvent::CloseRequested { force } => {
                let Some((pane, index)) = self.workspace.position_of(|tab| tab.editor == *editor)
                else {
                    return;
                };
                if *force {
                    self.close_tab(pane, index, window, cx);
                } else if let Some(closing) = self.closing_tab(pane, index, cx) {
                    self.close(closing, window, cx);
                }
            }
            EditorEvent::Saved => {
                if let (Some(vault), Some(index)) =
                    (self.vault.as_deref(), self.search_index.as_mut())
                    && let Some(path) = editor
                        .read(cx)
                        .note()
                        .text()
                        .file_path()
                        .map(Path::to_path_buf)
                    && let Ok(rel) = path.strip_prefix(vault.root())
                {
                    let _ = index.upsert_file(rel, &path);
                }
                self.save_session(cx);
            }
            EditorEvent::Action(action) => match action {
                CommandAction::OpenFileFinder => {
                    self.open_quick_open(QuickOpenMode::Files, window, cx);
                }
                CommandAction::OpenCommandPalette => {
                    self.open_quick_open(QuickOpenMode::Commands, window, cx);
                }
                CommandAction::OpenFullTextSearch => self.open_full_text_search(window, cx),
                CommandAction::SplitRight => self.on_split_right(&SplitRight, window, cx),
                CommandAction::ToggleVim
                | CommandAction::CloseTab
                | CommandAction::ForceCloseTab => {}
            },
        }
    }

    fn closing_tab(&self, pane: usize, index: usize, cx: &App) -> Option<Closing> {
        self.workspace.closing_tab(
            pane,
            index,
            |tab| tab.state(cx),
            |a, b| a.shows_same_note(b, cx),
        )
    }

    fn on_close_active_tab(
        &mut self,
        _: &CloseActiveTab,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let closing = self
            .workspace
            .closing_focused(|tab| tab.state(cx), |a, b| a.shows_same_note(b, cx));
        self.close(closing, window, cx);
    }

    fn close(&mut self, closing: Closing, window: &mut Window, cx: &mut Context<Self>) {
        match closing {
            Closing::Tab { pane, index } => self.close_tab(pane, index, window, cx),
            Closing::KeepUnsaved { pane, index } | Closing::KeepConflicted { pane, index } => {
                self.refuse(pane, index, closing, cx)
            }
            Closing::Window => {
                self.save_session(cx);
                window.remove_window();
            }
        }
    }

    fn refuse(&mut self, pane: usize, index: usize, closing: Closing, cx: &mut Context<Self>) {
        let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
        editor.update(cx, |editor, cx| {
            if let Some(message) = refused_close_message(closing, editor.vim().is_enabled()) {
                editor.state().set_status_message(message);
            }
            cx.notify();
        });
        cx.notify();
    }

    fn close_tab(
        &mut self,
        pane: usize,
        index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.workspace.close_tab(pane, index).is_some() {
            self.focus_current(window, cx);
            self.save_session(cx);
            cx.notify();
        }
    }

    fn on_split_right(&mut self, _: &SplitRight, window: &mut Window, cx: &mut Context<Self>) {
        let Some(note) = self
            .workspace
            .focused_tab()
            .map(|tab| tab.editor.read(cx).note().another_view())
        else {
            return;
        };
        let tab = self.make_tab(note, window, cx);
        if self.workspace.split_right(move |_| tab) {
            self.focus_current(window, cx);
            self.save_session(cx);
            cx.notify();
        }
    }

    fn render_tab_strip(&self, pane: usize, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let mut strip = div()
            .id(("tab-strip", pane))
            .flex()
            .flex_row()
            .items_center()
            .gap(px(2.0))
            .h(px(TITLEBAR_H))
            .flex_none()
            .px(px(8.0))
            .bg(theme.chrome)
            .border_b_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .on_click(|event, window, _| {
                if event.click_count() == 2 {
                    window.titlebar_double_click();
                }
            });
        if pane == 0 {
            strip = strip.pl(px(TRAFFIC_LIGHTS_W));
        }
        let pane_ref = &self.workspace.panes()[pane];
        let active = pane_ref.active_index();
        for (index, tab) in pane_ref.tabs().iter().enumerate() {
            let editor = tab.editor.read(cx);
            let (title, dirty) = {
                let text = editor.note().text();
                (tab_title(text.file_path()), text.is_dirty())
            };
            let is_active = active == Some(index);
            let target = tab.editor.clone();
            let close_target = tab.editor.clone();
            let marker = if dirty {
                div()
                    .id(("tab-dirty", index))
                    .text_color(theme.text_muted)
                    .child(tab_marker(dirty))
            } else {
                div()
                    .id(("tab-close", index))
                    .text_color(theme.text_muted)
                    .child(tab_marker(dirty))
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        if let Some((pane, index)) =
                            this.workspace.position_of(|tab| tab.editor == close_target)
                        {
                            this.close_tab(pane, index, window, cx);
                        }
                    }))
            };
            strip = strip.child(
                div()
                    .id(("tab", index))
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .h(px(PANE_TAB_H))
                    .px(px(10.0))
                    .rounded(px(6.0))
                    .text_size(px(12.5))
                    .font_weight(FontWeight::MEDIUM)
                    .when(is_active, |tab| tab.bg(theme.bg).text_color(theme.text))
                    .when(!is_active, |tab| tab.text_color(theme.text_muted))
                    .child(SharedString::from(title))
                    .child(marker)
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        if let Some((pane, index)) =
                            this.workspace.position_of(|tab| tab.editor == target)
                        {
                            this.workspace.activate_tab(pane, index);
                            this.focus_current(window, cx);
                            this.save_session(cx);
                            cx.notify();
                        }
                    })),
            );
        }
        strip
    }

    fn render_status_bar(&self, cx: &mut App) -> impl IntoElement {
        let theme = &self.theme;
        let mut bar = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(12.0))
            .w_full()
            .h(px(STATUSBAR_H))
            .flex_none()
            .px(px(16.0))
            .bg(theme.chrome)
            .border_t_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .text_color(theme.text_muted)
            .text_size(px(11.5))
            .overflow_hidden()
            .whitespace_nowrap();
        let vault_name = self.vault.as_ref().map(|vault| vault.name());
        let Some(tab) = self.workspace.focused_tab() else {
            let fields = empty_status_fields(vault_name, self.notice.as_deref());
            return bar.child(fields.join(" \u{00B7} "));
        };
        let status = tab.editor.update(cx, |editor, _| editor.status());
        if let Some(mode) = status.vim_mode {
            bar = bar.child(
                div()
                    .px(px(6.0))
                    .rounded(px(4.0))
                    .bg(theme.accent_soft)
                    .text_color(theme.accent)
                    .child(mode),
            );
        }
        if let Some(command_line) = status.vim_command_line {
            bar = bar.child(div().text_color(theme.text).child(command_line));
        }
        if !status.vim_pending.is_empty() {
            bar = bar.child(div().text_color(theme.accent).child(status.vim_pending));
        }
        let fields = status_fields(vault_name, status.line, status.column, &status.message);
        bar.child(fields.join(" \u{00B7} "))
    }

    fn render_modal(&self, now: Instant, cx: &mut Context<Self>) -> Option<impl IntoElement> {
        let modal = self.modal.as_ref()?;
        let theme = &self.theme;
        let caret_visible = self.modal_blink.visible(now);
        let caret_color = theme.caret;
        let caret_bar = move || {
            div()
                .w(px(1.5))
                .h(px(18.0))
                .when(caret_visible, |el| el.bg(caret_color))
        };
        let (width, placeholder, count_label, query, footer) = match modal {
            ModalOverlay::QuickOpen(state) => match state.mode() {
                QuickOpenMode::Files => (
                    PALETTE_W,
                    "Find a note or type > for commands\u{2026}",
                    format!(
                        "{} of {} notes",
                        state.file_matches().len(),
                        state.total_files()
                    ),
                    state.query(),
                    "\u{2191}\u{2193} navigate \u{00B7} \u{21A9} open \u{00B7} \u{2318}\u{21A9} split \u{00B7} > commands \u{00B7} esc close",
                ),
                QuickOpenMode::Commands => (
                    PALETTE_W,
                    "Type a command\u{2026}",
                    format!(
                        "{} of {} commands",
                        state.command_matches().len(),
                        state.total_commands()
                    ),
                    state.query(),
                    "\u{2191}\u{2193} navigate \u{00B7} \u{21A9} run \u{00B7} \u{232B} files \u{00B7} esc close",
                ),
            },
            ModalOverlay::FullTextSearch(state) => (
                SEARCH_W,
                "Search vault notes\u{2026}",
                format!(
                    "{} matches in {} notes",
                    state.matches().len(),
                    state.note_count()
                ),
                state.query(),
                "\u{2191}\u{2193} navigate \u{00B7} \u{21A9} jump \u{00B7} \u{2325}C case \u{00B7} esc close",
            ),
        };

        let is_bare_command_prefix = matches!(modal, ModalOverlay::QuickOpen(_)) && query == ">";

        let mut input_row = div()
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .h(px(MODAL_INPUT_H))
            .px(px(16.0))
            .border_b_1()
            .border_color(theme.border)
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(2.0))
                    .text_size(px(16.0))
                    .when(query.is_empty(), |el| {
                        el.child(caret_bar())
                            .child(div().text_color(theme.text_muted).child(placeholder))
                    })
                    .when(!query.is_empty(), |el| {
                        el.text_color(theme.text)
                            .child(SharedString::from(query.to_owned()))
                            .child(caret_bar())
                            .when(is_bare_command_prefix, |el| {
                                el.child(
                                    div()
                                        .pl(px(4.0))
                                        .text_color(theme.text_muted)
                                        .child(placeholder),
                                )
                            })
                    }),
            );

        let mut right_controls = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(8.0))
            .text_size(px(12.0))
            .text_color(theme.text_muted);

        if let ModalOverlay::FullTextSearch(state) = modal {
            let case_sensitive = state.case_sensitive();
            right_controls = right_controls.child(
                div()
                    .id("search-case-toggle")
                    .px(px(6.0))
                    .py(px(2.0))
                    .rounded(px(4.0))
                    .border_1()
                    .when(case_sensitive, |el| {
                        el.bg(theme.accent_soft)
                            .border_color(theme.accent_line)
                            .text_color(theme.accent)
                    })
                    .when(!case_sensitive, |el| {
                        el.border_color(theme.border).text_color(theme.text_muted)
                    })
                    .child("Aa")
                    .on_click(cx.listener(|this, _, _, cx| {
                        cx.stop_propagation();
                        let index = this.search_index.as_ref();
                        if let Some(ModalOverlay::FullTextSearch(state)) = this.modal.as_mut() {
                            state.toggle_case_sensitive(index);
                            cx.notify();
                        }
                    })),
            );
        }

        right_controls = right_controls.child(SharedString::from(count_label));
        input_row = input_row.child(right_controls);

        let mut list = div().flex().flex_col().py(px(4.0));
        match modal {
            ModalOverlay::QuickOpen(state) => match state.mode() {
                QuickOpenMode::Files => {
                    let matches = state.file_matches();
                    let (start, end) = visible_window(state.selected_index(), matches.len());
                    if matches.is_empty() {
                        list = list.child(empty_modal_row(theme, "No matching notes"));
                    } else {
                        for (idx, item) in matches[start..end].iter().enumerate() {
                            let abs_idx = start + idx;
                            let selected = abs_idx == state.selected_index();
                            list = list.child(
                                div()
                                    .id(("finder-row", abs_idx))
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .justify_between()
                                    .h(px(MODAL_ROW_H))
                                    .px(px(14.0))
                                    .mx(px(6.0))
                                    .rounded(px(6.0))
                                    .when(selected, |row| row.bg(theme.accent_soft))
                                    .child(
                                        div()
                                            .flex()
                                            .flex_row()
                                            .items_center()
                                            .gap(px(8.0))
                                            .text_size(px(13.5))
                                            .child(render_highlighted_chars(
                                                &item.entry.display,
                                                &item.indices,
                                                theme,
                                            )),
                                    )
                                    .when(!item.entry.folder.is_empty(), |row| {
                                        row.child(
                                            div()
                                                .text_size(px(12.0))
                                                .text_color(theme.text_muted)
                                                .child(SharedString::from(
                                                    item.entry.folder.clone(),
                                                )),
                                        )
                                    })
                                    .on_click(cx.listener(move |this, _, window, cx| {
                                        cx.stop_propagation();
                                        if let Some(ModalOverlay::QuickOpen(state)) =
                                            this.modal.as_mut()
                                        {
                                            state.select(abs_idx);
                                        }
                                        this.confirm_modal(false, window, cx);
                                    })),
                            );
                        }
                    }
                }
                QuickOpenMode::Commands => {
                    let matches = state.command_matches();
                    let (start, end) = visible_window(state.selected_index(), matches.len());
                    if matches.is_empty() {
                        list = list.child(empty_modal_row(theme, "No matching commands"));
                    } else {
                        for (idx, item) in matches[start..end].iter().enumerate() {
                            let abs_idx = start + idx;
                            let selected = abs_idx == state.selected_index();
                            list = list.child(
                                div()
                                    .id(("palette-row", abs_idx))
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .justify_between()
                                    .h(px(MODAL_ROW_H))
                                    .px(px(14.0))
                                    .mx(px(6.0))
                                    .rounded(px(6.0))
                                    .when(selected, |row| row.bg(theme.accent_soft))
                                    .child(
                                        div()
                                            .flex()
                                            .flex_row()
                                            .items_center()
                                            .gap(px(8.0))
                                            .text_size(px(13.5))
                                            .child(render_highlighted_chars(
                                                &item.info.label,
                                                &item.label_indices,
                                                theme,
                                            ))
                                            .child(
                                                div()
                                                    .text_size(px(11.5))
                                                    .text_color(theme.text_muted)
                                                    .child(SharedString::from(
                                                        item.info.name.as_str().to_owned(),
                                                    )),
                                            ),
                                    )
                                    .when_some(item.info.shortcut.clone(), |row, shortcut| {
                                        row.child(
                                            div()
                                                .px(px(6.0))
                                                .py(px(1.0))
                                                .rounded(px(4.0))
                                                .border_1()
                                                .border_color(theme.border)
                                                .text_size(px(11.0))
                                                .text_color(theme.text_secondary)
                                                .child(SharedString::from(shortcut)),
                                        )
                                    })
                                    .on_click(cx.listener(move |this, _, window, cx| {
                                        cx.stop_propagation();
                                        if let Some(ModalOverlay::QuickOpen(state)) =
                                            this.modal.as_mut()
                                        {
                                            state.select(abs_idx);
                                        }
                                        this.confirm_modal(false, window, cx);
                                    })),
                            );
                        }
                    }
                }
            },
            ModalOverlay::FullTextSearch(state) => {
                let (start, end) = visible_window(state.selected_index(), state.matches().len());
                if state.query().trim().is_empty() {
                    list = list.child(empty_modal_row(theme, "Type to search notes"));
                } else if state.matches().is_empty() {
                    list = list.child(empty_modal_row(theme, "No matching notes"));
                } else {
                    for (idx, item) in state.matches()[start..end].iter().enumerate() {
                        let abs_idx = start + idx;
                        let selected = abs_idx == state.selected_index();
                        list = list.child(
                            div()
                                .id(("search-row", abs_idx))
                                .flex()
                                .flex_col()
                                .justify_center()
                                .gap(px(2.0))
                                .px(px(14.0))
                                .py(px(6.0))
                                .mx(px(6.0))
                                .rounded(px(6.0))
                                .when(selected, |row| row.bg(theme.accent_soft))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .justify_between()
                                        .text_size(px(12.5))
                                        .child(
                                            div()
                                                .font_weight(FontWeight::SEMIBOLD)
                                                .text_color(theme.text)
                                                .child(SharedString::from(
                                                    item.display_path.clone(),
                                                )),
                                        )
                                        .child(
                                            div()
                                                .text_size(px(11.5))
                                                .text_color(theme.text_muted)
                                                .child(SharedString::from(format!(
                                                    "Ln {}",
                                                    item.line
                                                ))),
                                        ),
                                )
                                .child(render_highlighted_snippet(
                                    &item.snippet,
                                    item.highlight.as_ref(),
                                    theme,
                                ))
                                .on_click(cx.listener(move |this, _, window, cx| {
                                    cx.stop_propagation();
                                    if let Some(ModalOverlay::FullTextSearch(state)) =
                                        this.modal.as_mut()
                                    {
                                        state.select(abs_idx);
                                    }
                                    this.confirm_modal(false, window, cx);
                                })),
                        );
                    }
                }
            }
        }

        let card = div()
            .id("workspace-modal-card")
            .w(px(width))
            .bg(theme.surface)
            .border_1()
            .border_color(theme.border_strong)
            .rounded(px(10.0))
            .shadow_lg()
            .font_family(theme.ui_font_family)
            .track_focus(&self.modal_focus)
            .on_key_down(cx.listener(Self::on_modal_key_down))
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .child(input_row)
            .child(list)
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .h(px(30.0))
                    .px(px(14.0))
                    .border_t_1()
                    .border_color(theme.border)
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .child(footer),
            )
            .with_animation(
                ("modal-card-open", self.modal_open_id),
                Animation::new(Duration::from_millis(MODAL_ANIM_MS)).with_easing(ease_out_quint()),
                |card, delta| {
                    let offset_y = MODAL_ANIM_SLIDE_PX * (1.0 - delta);
                    card.mt(px(offset_y)).opacity(0.25 + 0.75 * delta)
                },
            );

        Some(
            div()
                .id("workspace-modal-scrim")
                .absolute()
                .inset_0()
                .flex()
                .flex_col()
                .items_center()
                .pt(px(MODAL_TOP))
                .bg(rgba(0xF0EFEC73))
                .on_mouse_down(
                    MouseButton::Left,
                    cx.listener(|this, _, window, cx| {
                        this.close_modal(window, cx);
                    }),
                )
                .child(card)
                .with_animation(
                    ("modal-scrim-open", self.modal_open_id),
                    Animation::new(Duration::from_millis(MODAL_ANIM_MS))
                        .with_easing(ease_out_quint()),
                    |scrim, delta| scrim.opacity(delta),
                ),
        )
    }
}

fn empty_modal_row(theme: &EditorTheme, message: &'static str) -> impl IntoElement {
    div()
        .flex()
        .items_center()
        .h(px(MODAL_ROW_H))
        .px(px(16.0))
        .text_size(px(13.0))
        .text_color(theme.text_muted)
        .child(message)
}

fn visible_window(selected: usize, total: usize) -> (usize, usize) {
    if total <= MODAL_VISIBLE_ROWS {
        return (0, total);
    }
    let half = MODAL_VISIBLE_ROWS / 2;
    let start = selected
        .saturating_sub(half)
        .min(total - MODAL_VISIBLE_ROWS);
    (start, start + MODAL_VISIBLE_ROWS)
}

fn render_highlighted_chars(text: &str, indices: &[u32], theme: &EditorTheme) -> impl IntoElement {
    let mut row = div().flex().flex_row().items_center();
    let mut current = String::new();
    let mut in_match = false;

    for (char_idx, ch) in text.chars().enumerate() {
        let matched = indices.binary_search(&(char_idx as u32)).is_ok();
        if matched != in_match && !current.is_empty() {
            row = push_styled_run(row, std::mem::take(&mut current), in_match, theme);
        }
        in_match = matched;
        current.push(ch);
    }
    if !current.is_empty() {
        row = push_styled_run(row, current, in_match, theme);
    }
    row
}

fn push_styled_run(
    row: gpui::Div,
    segment: String,
    highlighted: bool,
    theme: &EditorTheme,
) -> gpui::Div {
    if highlighted {
        row.child(
            div()
                .font_weight(FontWeight::SEMIBOLD)
                .text_color(theme.accent)
                .child(SharedString::from(segment)),
        )
    } else {
        row.child(
            div()
                .text_color(theme.text)
                .child(SharedString::from(segment)),
        )
    }
}

fn render_highlighted_snippet(
    snippet: &str,
    highlight: Option<&std::ops::Range<usize>>,
    theme: &EditorTheme,
) -> impl IntoElement {
    let base = div()
        .flex()
        .flex_row()
        .items_center()
        .text_size(px(12.0))
        .text_color(theme.text_secondary)
        .overflow_hidden()
        .whitespace_nowrap();

    let Some(range) = highlight else {
        return base.child(SharedString::from(snippet.to_owned()));
    };
    if range.start > range.end
        || range.end > snippet.len()
        || !snippet.is_char_boundary(range.start)
        || !snippet.is_char_boundary(range.end)
    {
        return base.child(SharedString::from(snippet.to_owned()));
    }

    let before = &snippet[..range.start];
    let matched = &snippet[range.start..range.end];
    let after = &snippet[range.end..];

    base.when(!before.is_empty(), |el| {
        el.child(SharedString::from(before.to_owned()))
    })
    .child(
        div()
            .bg(theme.selection)
            .text_color(theme.text)
            .font_weight(FontWeight::SEMIBOLD)
            .rounded(px(2.0))
            .child(SharedString::from(matched.to_owned())),
    )
    .when(!after.is_empty(), |el| {
        el.child(SharedString::from(after.to_owned()))
    })
}

fn printable_input(keystroke: &gpui::Keystroke) -> Option<String> {
    if let Some(ch) = keystroke.key_char.as_deref()
        && !ch.is_empty()
        && !ch.chars().any(char::is_control)
    {
        return Some(ch.to_owned());
    }
    if keystroke.key == "space" {
        return Some(" ".to_owned());
    }
    let mut chars = keystroke.key.chars();
    let first = chars.next()?;
    if chars.next().is_none() && !first.is_control() {
        if keystroke.modifiers.shift {
            Some(first.to_uppercase().collect())
        } else {
            Some(first.to_string())
        }
    } else {
        None
    }
}

impl Focusable for WorkspaceView {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus_handle.clone()
    }
}

impl Render for WorkspaceView {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let now = Instant::now();
        self.schedule_modal_blink(now, window, cx);
        let theme = self.theme.clone();
        let focused = self.workspace.focused_pane();
        let mut panes = div().flex().flex_row().flex_1().w_full().min_h_0();
        for pane in 0..self.workspace.panes().len() {
            let strip = self.render_tab_strip(pane, cx);
            let content = div()
                .flex_1()
                .min_h_0()
                .w_full()
                .bg(theme.bg)
                .when(pane != focused, |content| {
                    content.opacity(INACTIVE_PANE_OPACITY)
                })
                .when_some(self.workspace.panes()[pane].active_tab(), |content, tab| {
                    content.child(tab.editor.clone())
                });
            panes = panes.child(
                div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .h_full()
                    .when(pane > 0, |column| {
                        column.border_l_1().border_color(theme.border)
                    })
                    .child(strip)
                    .child(content),
            );
        }
        div()
            .relative()
            .flex()
            .flex_col()
            .size_full()
            .bg(theme.bg)
            .text_color(theme.text)
            .key_context("AnthologyWorkspace")
            .track_focus(&self.focus_handle)
            .on_action(cx.listener(Self::on_split_right))
            .on_action(cx.listener(Self::on_close_active_tab))
            .on_action(cx.listener(Self::on_open_file_finder))
            .on_action(cx.listener(Self::on_open_command_palette))
            .on_action(cx.listener(Self::on_open_full_text_search))
            .child(panes)
            .child(self.render_status_bar(cx))
            .children(self.render_modal(now, cx))
    }
}
