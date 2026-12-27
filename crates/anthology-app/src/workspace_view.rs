use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use anthology_git::{DEFAULT_HEAD_HISTORY_LIMIT, VersionSource};
use anthology_vault::agenda::{Priority, SectionKind};
use anthology_vault::dates::MONTHS;
use anthology_vim::CommandName;
use gpui::{
    Animation, AnimationExt, App, Context, Entity, FocusHandle, Focusable, FontWeight, IntoElement,
    KeyBinding, KeyDownEvent, Menu, MenuItem, MouseButton, MouseMoveEvent, MouseUpEvent, OsAction,
    SharedString, Subscription, Task, Window, WindowControlArea, actions, div, ease_out_quint,
    prelude::*, px,
};
use jiff::civil::Date;

use crate::agenda_view::{AgendaNavItem, AgendaState, section_title};
use crate::backlinks::{BacklinksPanelState, VaultBacklinksIndex};
use crate::caret_blink::CaretBlink;
use crate::clock::local_now;
use crate::command_registry::{CommandAction, CommandRegistry, TaskCommand};
use crate::editor_state::EditorState;
use crate::editor_view::{
    Copy, Cut, EditorEvent, EditorView, Paste, Quit, Redo, Save, SelectAll, Undo,
};
use crate::file_tree::{
    FileTreeRow, FileTreeState, SIDEBAR_W_DEFAULT, TREE_HOVER_EXPAND_MS, TREE_ICON, TREE_INDENT,
    TREE_ROW_H, clamp_sidebar_width,
};
use crate::full_text_search::{FullTextSearchState, VaultSearchIndex};
use crate::links_ui::{
    LinkPickerContext, LinkPickerItem, LinkPickerState, RenameError, RenameModalState,
    RenameOutcome, create_note_in_folder, find_link_at_caret, format_note_link, format_url_link,
    rename_note_in_vault, rename_note_in_vault_to_rel,
};
use crate::note_views::NoteView;
use crate::pill::PillState;
use crate::quick_open::{QuickOpenMode, QuickOpenState};
use crate::session::{Session, SessionPane, SessionTab, relative_session_path, resolve_session};
use crate::theme::EditorTheme;
use crate::vault::VaultSource;
use crate::versions::{
    IDLE_SNAPSHOT_DELAY, PANEL_HEADER_H, QUIT_SNAPSHOT_TIMEOUT, SnapshotService, VERSION_ROW_H,
    VersionListItem, VersionsPanelState, format_byte_size, format_version_timestamp,
    now_epoch_secs,
};
use crate::workspace::{Closing, TabState, Workspace};

actions!(
    anthology_workspace,
    [
        SplitRight,
        CloseActiveTab,
        OpenFileFinder,
        OpenCommandPalette,
        OpenFullTextSearch,
        OpenLinkPicker,
        RenameNote,
        NewNote,
        ToggleSidebar,
        RevealCurrentNote,
        ToggleTheme,
        ToggleVersionsPanel,
        ToggleAgenda,
        ToggleBacklinks,
    ]
);

pub const TITLEBAR_H: f32 = 40.0;
pub const PANE_TAB_H: f32 = 24.0;
pub const STATUSBAR_H: f32 = 26.0;
pub const TRAFFIC_LIGHTS_W: f32 = 78.0;
pub const INACTIVE_PANE_OPACITY: f32 = 0.92;
pub const PALETTE_W: f32 = 640.0;
pub const SEARCH_W: f32 = 760.0;
pub const SIDE_PANEL_W: f32 = 300.0;
pub const AGENDA_MAX_W: f32 = 860.0;
pub const AGENDA_ROW_H: f32 = 34.0;
pub const AGENDA_SECTION_H: f32 = 30.0;
pub const AGENDA_CHECKBOX_SIZE: f32 = 14.0;
pub const MODAL_TOP: f32 = 68.0;
pub const MODAL_INPUT_H: f32 = 48.0;
pub const MODAL_ROW_H: f32 = 34.0;
pub const MODAL_VISIBLE_ROWS: usize = 10;
pub const MODAL_ANIM_MS: u64 = 140;
pub const MODAL_ANIM_SLIDE_PX: f32 = -10.0;
pub const TOAST_H: f32 = 38.0;
pub const WORKSPACE_TOAST_MS: u64 = 4000;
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
        KeyBinding::new("cmd-n", NewNote, None),
        KeyBinding::new("ctrl-cmd-s", ToggleSidebar, None),
        KeyBinding::new("cmd-p", OpenFileFinder, None),
        KeyBinding::new("cmd-o", OpenFileFinder, None),
        KeyBinding::new("cmd-shift-p", OpenCommandPalette, None),
        KeyBinding::new("cmd-shift-f", OpenFullTextSearch, None),
        KeyBinding::new("cmd-k", OpenLinkPicker, None),
        KeyBinding::new("f2", RenameNote, None),
        KeyBinding::new("cmd-alt-h", ToggleVersionsPanel, None),
        KeyBinding::new("cmd-j", ToggleAgenda, None),
        KeyBinding::new("cmd-shift-a", ToggleAgenda, None),
        KeyBinding::new("cmd-alt-b", ToggleBacklinks, None),
    ]);
}

pub fn register_app_menus(cx: &mut App) {
    cx.set_menus(vec![
        Menu {
            name: "Anthology".into(),
            items: vec![MenuItem::action("Quit Anthology", Quit)],
        },
        Menu {
            name: "File".into(),
            items: vec![
                MenuItem::action("New Note", NewNote),
                MenuItem::action("Find File\u{2026}", OpenFileFinder),
                MenuItem::separator(),
                MenuItem::action("Save", Save),
                MenuItem::action("Rename Note", RenameNote),
                MenuItem::separator(),
                MenuItem::action("Close Tab", CloseActiveTab),
            ],
        },
        Menu {
            name: "Edit".into(),
            items: vec![
                MenuItem::os_action("Undo", Undo, OsAction::Undo),
                MenuItem::os_action("Redo", Redo, OsAction::Redo),
                MenuItem::separator(),
                MenuItem::os_action("Cut", Cut, OsAction::Cut),
                MenuItem::os_action("Copy", Copy, OsAction::Copy),
                MenuItem::os_action("Paste", Paste, OsAction::Paste),
                MenuItem::os_action("Select All", SelectAll, OsAction::SelectAll),
            ],
        },
        Menu {
            name: "View".into(),
            items: vec![
                MenuItem::action("Toggle File Tree", ToggleSidebar),
                MenuItem::action("Reveal Current Note", RevealCurrentNote),
                MenuItem::separator(),
                MenuItem::action("Toggle Agenda", ToggleAgenda),
                MenuItem::action("Toggle Backlinks", ToggleBacklinks),
                MenuItem::action("Toggle Previous Versions", ToggleVersionsPanel),
                MenuItem::separator(),
                MenuItem::action("Split Right", SplitRight),
                MenuItem::action("Toggle Dark Mode", ToggleTheme),
            ],
        },
        Menu {
            name: "Window".into(),
            items: vec![MenuItem::action("Close Tab", CloseActiveTab)],
        },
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
    cx.on_app_quit(|cx| {
        prepare_app_quit(cx);
        async {}
    })
    .detach();
}

pub fn prepare_app_quit(cx: &mut App) -> bool {
    let active = cx.active_window();
    let mut windows = cx.windows();
    windows.sort_by_key(|window| Some(*window) != active);
    let mut all_clean = true;
    for window in windows {
        let Some(workspace) = window.downcast::<WorkspaceView>() else {
            continue;
        };
        if let Ok(clean) =
            workspace.update(cx, |view, window, cx| view.prepare_for_app_quit(window, cx))
            && !clean
        {
            all_clean = false;
        }
    }
    all_clean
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
    status_fields_with_snapshot(vault_name, NO_SNAPSHOTS, line, column, message)
}

pub fn status_fields_with_snapshot(
    vault_name: Option<&str>,
    snapshot_label: &str,
    line: usize,
    column: usize,
    message: &str,
) -> Vec<String> {
    let mut fields: Vec<String> = vault_name.map(str::to_owned).into_iter().collect();
    fields.push(snapshot_label.to_owned());
    fields.push(format!("Ln {line}, Col {column}"));
    fields.push(LIVE_PREVIEW.to_owned());
    if !message.is_empty() {
        fields.push(message.to_owned());
    }
    fields
}

pub fn empty_status_fields(vault_name: Option<&str>, notice: Option<&str>) -> Vec<String> {
    empty_status_fields_with_snapshot(vault_name, NO_SNAPSHOTS, notice)
}

pub fn empty_status_fields_with_snapshot(
    vault_name: Option<&str>,
    snapshot_label: &str,
    notice: Option<&str>,
) -> Vec<String> {
    vault_name
        .into_iter()
        .chain([snapshot_label])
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
    LinkPicker,
    RenameNote,
    ConfirmCloseTab,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfirmCloseState {
    pub pane: usize,
    pub index: usize,
    pub title: String,
}

#[derive(Debug, Clone)]
struct DraggedNote {
    rel_path: PathBuf,
    label: String,
}

struct DraggedNoteGhost {
    label: String,
    bg: gpui::Hsla,
    border: gpui::Hsla,
    text: gpui::Hsla,
    font: &'static str,
}

impl Render for DraggedNoteGhost {
    fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
        div()
            .px(px(10.0))
            .py(px(4.0))
            .rounded(px(6.0))
            .bg(self.bg)
            .border_1()
            .border_color(self.border)
            .shadow_md()
            .font_family(self.font)
            .text_size(px(12.5))
            .text_color(self.text)
            .child(SharedString::from(self.label.clone()))
    }
}

enum ModalOverlay {
    QuickOpen(QuickOpenState),
    FullTextSearch(FullTextSearchState),
    LinkPicker(LinkPickerState),
    RenameNote(RenameModalState),
    ConfirmCloseTab(ConfirmCloseState),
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

struct VersionPreview {
    rel_path: String,
    target_editor: Entity<EditorView>,
    preview_editor: Entity<EditorView>,
    _subscription: Subscription,
    entry: VersionListItem,
}

pub struct WorkspaceView {
    vault: Option<Box<dyn VaultSource>>,
    workspace: Workspace<Tab>,
    notice: Option<String>,
    theme: EditorTheme,
    theme_override: Option<bool>,
    _appearance_sub: Subscription,
    focus_handle: FocusHandle,
    modal_focus: FocusHandle,
    modal: Option<ModalOverlay>,
    modal_open_id: u64,
    modal_blink: CaretBlink,
    modal_blink_task: Option<Task<()>>,
    registry: CommandRegistry,
    search_index: Option<VaultSearchIndex>,
    session_path: Option<PathBuf>,
    snapshots: Option<SnapshotService>,
    sidebar_open: bool,
    sidebar_width: f32,
    sidebar_resizing: bool,
    file_tree: FileTreeState,
    file_tree_focus: FocusHandle,
    tree_drag_source: Option<PathBuf>,
    tree_hover_expand_folder: Option<PathBuf>,
    tree_hover_expand_task: Option<Task<()>>,
    versions_panel_open: bool,
    versions_panel: VersionsPanelState,
    versions_panel_focus: FocusHandle,
    version_preview: Option<VersionPreview>,
    idle_snapshot_delay: Duration,
    idle_snapshot_task: Option<Task<()>>,
    _window_activation_sub: Subscription,
    today_override: Option<Date>,
    agenda_open: bool,
    agenda_focus: FocusHandle,
    agenda_state: Option<AgendaState>,
    backlinks_open: bool,
    backlinks_focus: FocusHandle,
    backlinks_index: Option<VaultBacklinksIndex>,
    backlinks_state: BacklinksPanelState,
    toast_message: Option<String>,
    toast_task: Option<Task<()>>,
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
        let window_activation_sub = cx.observe_window_activation(window, |view, window, cx| {
            if !window.is_window_active() {
                view.trigger_snapshot_if_dirty(None, cx);
            }
        });
        let appearance_sub = cx.observe_window_appearance(window, |view, window, cx| {
            view.sync_system_appearance(window, cx);
        });
        let initial_theme = EditorTheme::for_appearance(window.appearance());
        let mut view = Self {
            vault,
            workspace: Workspace::new(),
            notice,
            theme: initial_theme,
            theme_override: None,
            _appearance_sub: appearance_sub,
            focus_handle: cx.focus_handle(),
            modal_focus: cx.focus_handle(),
            modal: None,
            modal_open_id: 0,
            modal_blink: CaretBlink::new(Instant::now()),
            modal_blink_task: None,
            registry: CommandRegistry::new(),
            search_index: None,
            session_path: None,
            snapshots: None,
            sidebar_open: false,
            sidebar_width: SIDEBAR_W_DEFAULT,
            sidebar_resizing: false,
            file_tree: FileTreeState::new(),
            file_tree_focus: cx.focus_handle(),
            tree_drag_source: None,
            tree_hover_expand_folder: None,
            tree_hover_expand_task: None,
            versions_panel_open: false,
            versions_panel: VersionsPanelState::new(),
            versions_panel_focus: cx.focus_handle(),
            version_preview: None,
            idle_snapshot_delay: IDLE_SNAPSHOT_DELAY,
            idle_snapshot_task: None,
            _window_activation_sub: window_activation_sub,
            today_override: None,
            agenda_open: false,
            agenda_focus: cx.focus_handle(),
            agenda_state: None,
            backlinks_open: false,
            backlinks_focus: cx.focus_handle(),
            backlinks_index: None,
            backlinks_state: BacklinksPanelState::new(),
            toast_message: None,
            toast_task: None,
        };
        if let Some(state) = initial {
            let tab = view.make_tab(NoteView::open(state), window, cx);
            view.workspace.open_tab(tab);
        }
        view.refresh_backlinks_for_active(cx);
        view
    }

    pub fn theme(&self) -> &EditorTheme {
        &self.theme
    }

    pub fn toggle_theme(&mut self, _window: &mut Window, cx: &mut Context<Self>) {
        let next_dark = !self.theme.is_dark;
        self.theme_override = Some(next_dark);
        let theme = if next_dark {
            EditorTheme::dark()
        } else {
            EditorTheme::light()
        };
        self.apply_theme(theme, cx);
    }

    fn sync_system_appearance(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.theme_override.is_some() {
            return;
        }
        let theme = EditorTheme::for_appearance(window.appearance());
        self.apply_theme(theme, cx);
    }

    fn apply_theme(&mut self, theme: EditorTheme, cx: &mut Context<Self>) {
        self.theme = theme.clone();
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let t = theme.clone();
                tab.editor.update(cx, |ed, cx| ed.set_theme(t, cx));
            }
        }
        if let Some(preview) = self.version_preview.as_ref() {
            let t = theme.clone();
            preview
                .preview_editor
                .update(cx, |ed, cx| ed.set_theme(t, cx));
        }
        cx.notify();
    }

    pub fn is_sidebar_open(&self) -> bool {
        self.sidebar_open
    }

    pub fn sidebar_width(&self) -> f32 {
        self.sidebar_width
    }

    pub fn set_sidebar_width(&mut self, width: f32, cx: &mut Context<Self>) {
        self.sidebar_width = clamp_sidebar_width(width);
        self.save_session(cx);
        cx.notify();
    }

    pub fn file_tree(&self) -> &FileTreeState {
        &self.file_tree
    }

    pub fn file_tree_mut(&mut self) -> &mut FileTreeState {
        &mut self.file_tree
    }

    pub fn focus_file_tree(&self, window: &mut Window) {
        if self.sidebar_open {
            window.focus(&self.file_tree_focus);
        }
    }

    pub fn is_file_tree_focused(&self, window: &Window) -> bool {
        self.file_tree_focus.is_focused(window)
    }

    pub fn toggle_sidebar_all_files(&mut self, cx: &mut Context<Self>) {
        self.file_tree.toggle_show_all_files(self.vault.as_deref());
        cx.notify();
    }

    pub fn toggle_sidebar(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.sidebar_open = !self.sidebar_open;
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            if let Some(rel) = self.active_note_rel_path(cx) {
                self.file_tree.expand_ancestors(&rel, self.vault.as_deref());
            }
        } else if self.file_tree_focus.is_focused(window) {
            self.focus_current(window, cx);
        }
        self.save_session(cx);
        cx.notify();
    }

    pub fn reveal_current_note(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let Some(rel) = self.active_note_rel_path(cx) else {
            return false;
        };
        if !self.sidebar_open {
            self.sidebar_open = true;
        }
        self.file_tree.refresh(self.vault.as_deref());
        let found = self.file_tree.reveal_path(&rel, self.vault.as_deref());
        window.focus(&self.file_tree_focus);
        self.save_session(cx);
        cx.notify();
        found
    }

    pub fn new_note_in_folder(
        &mut self,
        folder_rel: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<PathBuf> {
        let vault_root = self.vault.as_ref()?.root().to_path_buf();
        let created = create_note_in_folder(&vault_root, folder_rel, "Untitled").ok()?;
        self.refresh_vault_file(&created.rel_path, cx);
        self.open_note_path(&created.rel_path, false, None, window, cx);
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            self.file_tree
                .reveal_path(&created.rel_path, self.vault.as_deref());
        }
        Some(created.rel_path)
    }

    pub fn confirm_close_state(&self) -> Option<&ConfirmCloseState> {
        match self.modal.as_ref() {
            Some(ModalOverlay::ConfirmCloseTab(state)) => Some(state),
            _ => None,
        }
    }

    pub fn confirm_close_save(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let Some(ModalOverlay::ConfirmCloseTab(state)) = self.modal.take() else {
            return false;
        };
        self.stop_modal_blink();
        let Some(tab) = self
            .workspace
            .panes()
            .get(state.pane)
            .and_then(|pane| pane.tabs().get(state.index))
        else {
            self.focus_current(window, cx);
            cx.notify();
            return false;
        };
        let editor = tab.editor.clone();
        let save_res = editor.update(cx, |ed, cx| {
            let res = ed.state().save();
            cx.notify();
            res
        });
        match save_res {
            Ok(_) => {
                self.close_tab(state.pane, state.index, window, cx);
                true
            }
            Err(_) => {
                self.focus_current(window, cx);
                cx.notify();
                false
            }
        }
    }

    pub fn confirm_close_discard(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let Some(ModalOverlay::ConfirmCloseTab(state)) = self.modal.take() else {
            return false;
        };
        self.stop_modal_blink();
        self.close_tab(state.pane, state.index, window, cx);
        true
    }

    pub fn confirm_close_cancel(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        if matches!(self.modal, Some(ModalOverlay::ConfirmCloseTab(_))) {
            self.modal = None;
            self.stop_modal_blink();
            self.focus_current(window, cx);
            cx.notify();
            true
        } else {
            false
        }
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
            ModalOverlay::LinkPicker(_) => ActiveModal::LinkPicker,
            ModalOverlay::RenameNote(_) => ActiveModal::RenameNote,
            ModalOverlay::ConfirmCloseTab(_) => ActiveModal::ConfirmCloseTab,
        })
    }

    pub fn toast_message(&self) -> Option<&str> {
        self.toast_message.as_deref()
    }

    pub fn show_toast(
        &mut self,
        message: impl Into<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toast_message = Some(message.into());
        self.toast_task = Some(cx.spawn_in(window, async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(WORKSPACE_TOAST_MS))
                .await;
            let _ = this.update(cx, |view, cx| {
                view.toast_message = None;
                view.toast_task = None;
                cx.notify();
            });
        }));
        cx.notify();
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
            ModalOverlay::LinkPicker(state) => state.query(),
            ModalOverlay::RenameNote(state) => state.query.as_str(),
            ModalOverlay::ConfirmCloseTab(_) => "",
        })
    }

    pub fn modal_selected_index(&self) -> Option<usize> {
        self.modal.as_ref().map(|modal| match modal {
            ModalOverlay::QuickOpen(state) => state.selected_index(),
            ModalOverlay::FullTextSearch(state) => state.selected_index(),
            ModalOverlay::LinkPicker(state) => state.selected_index(),
            ModalOverlay::RenameNote(_) | ModalOverlay::ConfirmCloseTab(_) => 0,
        })
    }

    pub fn modal_result_count(&self) -> usize {
        self.modal.as_ref().map_or(0, |modal| match modal {
            ModalOverlay::QuickOpen(state) => state.result_count(),
            ModalOverlay::FullTextSearch(state) => state.matches().len(),
            ModalOverlay::LinkPicker(state) => state.items().len(),
            ModalOverlay::RenameNote(_) => 1,
            ModalOverlay::ConfirmCloseTab(_) => 0,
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

    pub fn init_snapshots(
        &mut self,
        external_repo_dir: &Path,
        db_path: &Path,
        stat_cache_path: Option<PathBuf>,
    ) -> Result<(), String> {
        let vault_root = self
            .vault
            .as_ref()
            .ok_or_else(|| "no active vault".to_owned())?
            .root()
            .to_path_buf();
        let service = SnapshotService::open_for_vault(
            &vault_root,
            external_repo_dir,
            db_path,
            stat_cache_path,
        )?;
        self.snapshots = Some(service);
        Ok(())
    }

    pub fn init_snapshots_in_memory(&mut self, external_repo_dir: &Path) -> Result<(), String> {
        let vault_root = self
            .vault
            .as_ref()
            .ok_or_else(|| "no active vault".to_owned())?
            .root()
            .to_path_buf();
        let service = SnapshotService::open_in_memory_db(&vault_root, external_repo_dir)?;
        self.snapshots = Some(service);
        Ok(())
    }

    pub fn set_snapshot_service(&mut self, service: SnapshotService) {
        self.snapshots = Some(service);
    }

    pub fn snapshot_service(&self) -> Option<&SnapshotService> {
        self.snapshots.as_ref()
    }

    pub fn snapshot_service_mut(&mut self) -> Option<&mut SnapshotService> {
        self.snapshots.as_mut()
    }

    pub fn set_idle_snapshot_delay(&mut self, delay: Duration) {
        self.idle_snapshot_delay = delay;
    }

    pub fn versions_panel_open(&self) -> bool {
        self.versions_panel_open
    }

    pub fn versions_panel(&self) -> &VersionsPanelState {
        &self.versions_panel
    }

    pub fn is_previewing_version(&self) -> bool {
        self.version_preview.is_some()
    }

    pub fn preview_editor(&self) -> Option<&Entity<EditorView>> {
        self.version_preview
            .as_ref()
            .map(|preview| &preview.preview_editor)
    }

    pub fn previewed_version(&self) -> Option<&VersionListItem> {
        self.version_preview.as_ref().map(|preview| &preview.entry)
    }

    pub fn mark_path_dirty(
        &mut self,
        rel_path: impl Into<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(service) = self.snapshots.as_mut() {
            service.mark_dirty_file(rel_path);
            self.schedule_idle_snapshot(window, cx);
        }
    }

    fn schedule_idle_snapshot(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let delay = self.idle_snapshot_delay;
        self.idle_snapshot_task = Some(cx.spawn_in(window, async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let _ = this.update(cx, |view, cx| {
                view.trigger_snapshot_if_dirty(None, cx);
            });
        }));
    }

    pub fn trigger_snapshot_if_dirty(
        &mut self,
        timeout: Option<Duration>,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(service) = self.snapshots.as_mut() else {
            return false;
        };
        if !service.has_dirty_paths() {
            return false;
        }
        let Ok(Some(outcome)) = service.snapshot_dirty_now(timeout) else {
            return false;
        };
        self.idle_snapshot_task = None;
        if self.versions_panel_open {
            self.refresh_versions_panel(cx);
        }
        cx.notify();
        outcome.commit_oid.is_some()
    }

    fn vault_rel_path(vault_root: &Path, file_path: &Path) -> Option<String> {
        vault_relative_path(vault_root, file_path)
            .map(|rel| rel.to_string_lossy().replace('\\', "/"))
    }

    fn focused_rel_path(&self, cx: &App) -> Option<String> {
        let vault_root = self.vault.as_ref()?.root();
        let editor = self.workspace.focused_tab()?.editor.read(cx);
        let text = editor.note().text();
        let file_path = text.file_path()?;
        Self::vault_rel_path(vault_root, file_path)
    }

    pub fn set_today(&mut self, today: Date) {
        self.today_override = Some(today);
        self.registry.set_today(today);
        if let Some(agenda) = self.agenda_state.as_mut() {
            agenda.set_today(today);
        }
    }

    pub fn sync_today_to_editors(&mut self, cx: &mut Context<Self>) {
        if let Some(today) = self.today_override {
            for pane in self.workspace.panes() {
                for tab in pane.tabs() {
                    tab.editor
                        .update(cx, |editor, _| editor.set_today_override(today));
                }
            }
        }
    }

    fn current_today(&self) -> Date {
        self.today_override.unwrap_or_else(|| local_now().date())
    }

    pub fn is_agenda_open(&self) -> bool {
        self.agenda_open
    }

    pub fn is_backlinks_open(&self) -> bool {
        self.backlinks_open
    }

    pub fn agenda_state(&self) -> Option<&AgendaState> {
        self.agenda_state.as_ref()
    }

    pub fn agenda_state_mut(&mut self) -> Option<&mut AgendaState> {
        self.agenda_state.as_mut()
    }

    pub fn backlinks_state(&self) -> &BacklinksPanelState {
        &self.backlinks_state
    }

    pub fn focus_backlinks(&self, window: &mut Window) {
        if self.backlinks_open {
            window.focus(&self.backlinks_focus);
        }
    }

    fn ensure_agenda_state(&mut self) {
        let today = self.current_today();
        if let Some(agenda) = self.agenda_state.as_mut() {
            if agenda.today() != today {
                agenda.set_today(today);
            }
            return;
        }
        let state = match self.vault.as_deref() {
            Some(vault) => AgendaState::build_for_vault(vault, today),
            None => AgendaState::empty(today),
        };
        self.agenda_state = Some(state);
    }

    fn ensure_backlinks_index(&mut self) {
        if self.backlinks_index.is_none()
            && let Some(vault) = self.vault.as_deref()
        {
            self.backlinks_index = Some(VaultBacklinksIndex::build_for_vault(vault));
        }
    }

    fn active_note_rel_path(&self, cx: &App) -> Option<PathBuf> {
        let vault_root = self.vault.as_ref()?.root();
        let editor = self.workspace.focused_tab()?.editor.read(cx);
        let text = editor.note().text();
        let file_path = text.file_path()?;
        vault_relative_path(vault_root, file_path)
    }

    pub fn refresh_versions_panel(&mut self, cx: &App) {
        let rel_path = self.focused_rel_path(cx);
        let Some(rel) = rel_path else {
            self.versions_panel
                .set_entries(None, Vec::new(), Vec::new(), Vec::new());
            return;
        };
        let Some(service) = self.snapshots.as_mut() else {
            self.versions_panel
                .set_entries(Some(rel), Vec::new(), Vec::new(), Vec::new());
            return;
        };
        let large = service.large_skipped_files().to_vec();
        match service.load_versions_for_path(&rel, DEFAULT_HEAD_HISTORY_LIMIT) {
            Ok((snapshots, git_commits)) => {
                self.versions_panel.set_indexing(false);
                self.versions_panel
                    .set_entries(Some(rel), snapshots, git_commits, large);
            }
            Err(_) => {
                self.versions_panel.set_indexing(false);
                self.versions_panel
                    .set_entries(Some(rel), Vec::new(), Vec::new(), large);
            }
        }
    }

    fn refresh_backlinks_for_active(&mut self, cx: &App) {
        self.ensure_backlinks_index();
        let active = self.active_note_rel_path(cx);
        self.backlinks_state
            .refresh(active.as_deref(), self.backlinks_index.as_ref());
    }

    pub fn refresh_vault_file(&mut self, rel_path: &Path, cx: &mut Context<Self>) {
        if let Some(vault) = self.vault.as_deref() {
            let root = vault.root().to_path_buf();
            let full = root.join(rel_path);
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.refresh_file_from_disk(&root, rel_path);
            }
            if let Some(index) = self.backlinks_index.as_mut() {
                index.upsert_file_from_disk(rel_path, &full);
            }
            if let Some(search) = self.search_index.as_mut() {
                let _ = search.upsert_file(rel_path, &full);
            }
        }
        self.refresh_backlinks_for_active(cx);
        cx.notify();
    }

    fn sync_open_tabs_into_agenda(&mut self, cx: &App) {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return;
        };
        let Some(agenda) = self.agenda_state.as_mut() else {
            return;
        };
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let editor = tab.editor.read(cx);
                let text = editor.note().text();
                let Some(file_path) = text.file_path() else {
                    continue;
                };
                if let Some(rel) = vault_relative_path(&vault_root, file_path) {
                    let body = text.text();
                    agenda.refresh_file_from_text(&rel, &body);
                }
            }
        }
    }

    pub fn toggle_versions_panel(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.versions_panel_open = !self.versions_panel_open;
        if self.versions_panel_open {
            self.refresh_versions_panel(cx);
            window.focus(&self.versions_panel_focus);
        } else {
            self.focus_current(window, cx);
        }
        cx.notify();
    }

    pub fn toggle_agenda(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.agenda_open {
            self.agenda_open = false;
            self.focus_current(window, cx);
            cx.notify();
            return;
        }
        self.modal = None;
        self.stop_modal_blink();
        self.ensure_agenda_state();
        self.sync_open_tabs_into_agenda(cx);
        if let Some(agenda) = self.agenda_state.as_mut() {
            agenda.select_first_task_or_header();
        }
        self.agenda_open = true;
        window.focus(&self.agenda_focus);
        cx.notify();
    }

    pub fn toggle_backlinks(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.backlinks_open = !self.backlinks_open;
        if self.backlinks_open {
            self.refresh_backlinks_for_active(cx);
            if self.modal.is_none() && !self.agenda_open {
                window.focus(&self.backlinks_focus);
            }
        } else {
            self.focus_current(window, cx);
        }
        cx.notify();
    }

    fn on_toggle_versions_panel(
        &mut self,
        _: &ToggleVersionsPanel,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toggle_versions_panel(window, cx);
    }

    pub fn preview_selected_version(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(entry) = self.versions_panel.selected_item().cloned() else {
            return false;
        };
        self.open_version_preview(entry, window, cx)
    }

    pub fn open_version_preview(
        &mut self,
        entry: VersionListItem,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(target_editor) = self.workspace.focused_tab().map(|tab| tab.editor.clone()) else {
            return false;
        };
        let Some(service) = self.snapshots.as_ref() else {
            return false;
        };
        let Ok(bytes) = service.read_version_bytes(&entry.blob_oid) else {
            return false;
        };
        let vim_enabled = target_editor.read(cx).vim().is_enabled();
        let mut state = EditorState::from_bytes(bytes);
        state.set_read_only(true);
        state.set_status_message("Read-only preview");
        let preview_theme = self.theme.clone();
        let preview_editor = cx.new(|cx| {
            let mut view = EditorView::new(NoteView::open(state), cx);
            view.set_theme(preview_theme, cx);
            view.set_vim_enabled(vim_enabled, cx);
            view
        });
        let subscription = cx.subscribe_in(
            &preview_editor,
            window,
            |this, _, event: &EditorEvent, window, cx| match event {
                EditorEvent::EscapeUnhandled => {
                    this.exit_version_preview(window, cx);
                }
                EditorEvent::Action(CommandAction::ToggleVersions) => {
                    this.toggle_versions_panel(window, cx);
                }
                _ => {}
            },
        );
        let rel_path = entry.path.clone();
        self.version_preview = Some(VersionPreview {
            rel_path,
            target_editor,
            preview_editor: preview_editor.clone(),
            _subscription: subscription,
            entry,
        });
        window.focus(&preview_editor.focus_handle(cx));
        cx.notify();
        true
    }

    pub fn exit_version_preview(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.version_preview.take().is_some() {
            self.focus_current(window, cx);
            cx.notify();
        }
    }

    pub fn restore_previewed_version(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(preview) = self.version_preview.take() else {
            return false;
        };
        let restored_text = match self
            .snapshots
            .as_ref()
            .map(|service| service.read_version_utf8(&preview.entry.blob_oid))
        {
            Some(Ok(text)) => text,
            _ => {
                self.focus_current(window, cx);
                cx.notify();
                return false;
            }
        };

        let should_save_before_snapshot = preview.target_editor.read_with(cx, |editor, _| {
            let text = editor.note().text();
            text.close_state() == TabState::Unsaved && text.file_path().is_some()
        });
        if should_save_before_snapshot {
            let _ = preview
                .target_editor
                .update(cx, |editor, _| editor.state().save());
        }

        if let Some(service) = self.snapshots.as_mut() {
            service.mark_dirty_file(preview.rel_path.clone());
            let _ = service.snapshot_dirty_now(None);
        }

        let applied = preview.target_editor.update(cx, |editor, cx| {
            editor.apply_restored_text(&restored_text, cx)
        });
        if self.versions_panel_open {
            self.refresh_versions_panel(cx);
        }
        window.focus(&preview.target_editor.focus_handle(cx));
        cx.notify();
        applied
    }

    fn on_versions_panel_key_down(
        &mut self,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if !self.versions_panel_open {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if mods.platform {
            return;
        }

        if key == "escape" {
            self.focus_current(window, cx);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "enter" {
            self.preview_selected_version(window, cx);
            cx.stop_propagation();
            return;
        }

        if key == "down" || (!mods.shift && !mods.control && !mods.alt && key == "j") {
            self.versions_panel.move_down();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "up" || (!mods.shift && !mods.control && !mods.alt && key == "k") {
            self.versions_panel.move_up();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "home" || (!mods.shift && !mods.control && !mods.alt && key == "g") {
            self.versions_panel.select_first();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "end" || (mods.shift && !mods.control && !mods.alt && key == "g") {
            self.versions_panel.select_last();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "left" || (!mods.shift && !mods.control && !mods.alt && key == "h") {
            self.versions_panel.collapse_large_files();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "right" || (!mods.shift && !mods.control && !mods.alt && key == "l") {
            self.versions_panel.expand_large_files();
            cx.stop_propagation();
            cx.notify();
        }
    }

    pub fn toggle_agenda_task(
        &mut self,
        rel_path: &Path,
        byte_offset: usize,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return false;
        };
        let full_path = vault_root.join(rel_path);
        let canonical = fs::canonicalize(&full_path).unwrap_or(full_path.clone());
        let today = self.current_today();
        self.registry.set_today(today);

        let updated_text = if let Some((pane, index)) = self.find_tab_by_path(&canonical, cx) {
            let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
            let mutated = editor.update(cx, |editor, cx| {
                editor.toggle_task_at(byte_offset, Some(today), cx)
            });
            if !mutated {
                return false;
            }
            Some(editor.read(cx).note().text().text())
        } else {
            let Ok(mut state) = EditorState::open_file(&canonical) else {
                return false;
            };
            let result =
                self.registry
                    .execute_task_at(TaskCommand::Toggle, byte_offset, &mut state);
            if !result.mutated {
                return false;
            }
            if state.save().is_err() {
                return false;
            }
            Some(state.text())
        };

        if let Some(body) = updated_text {
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.refresh_file_from_text(rel_path, &body);
            }
            if let Some(index) = self.backlinks_index.as_mut() {
                index.upsert_file_text(rel_path, &body);
            }
            if let Some(search) = self.search_index.as_mut() {
                let _ = search.upsert_file(rel_path, &canonical);
            }
            self.refresh_backlinks_for_active(cx);
            cx.notify();
            true
        } else {
            false
        }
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
            sidebar_open: self.sidebar_open,
            sidebar_width: Some(self.sidebar_width.round() as u32),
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

        if let Some(width) = session.sidebar_width {
            self.sidebar_width = clamp_sidebar_width(width as f32);
        }
        self.sidebar_open = session.sidebar_open;
        if !built_panes.is_empty() {
            self.workspace
                .replace_panes(built_panes, restored.focused_pane);
            self.refresh_backlinks_for_active(cx);
            self.focus_current(window, cx);
        }
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            if let Some(rel) = self.active_note_rel_path(cx) {
                self.file_tree.expand_ancestors(&rel, self.vault.as_deref());
            }
        }
        cx.notify();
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
            self.trigger_snapshot_if_dirty(None, cx);
            self.version_preview = None;
            self.agenda_open = false;
            self.workspace.activate_tab(pane, index);
            if let Some(offset) = caret_offset {
                let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
                editor.update(cx, |editor, cx| editor.jump_to_offset(offset, cx));
            }
            if self.versions_panel_open {
                self.refresh_versions_panel(cx);
            }
            self.refresh_backlinks_for_active(cx);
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
        self.trigger_snapshot_if_dirty(None, cx);
        self.version_preview = None;
        self.agenda_open = false;
        if split && self.workspace.focused_tab().is_some() {
            self.workspace.split_right(move |_| tab);
        } else {
            self.workspace.open_tab(tab);
        }
        if self.versions_panel_open {
            self.refresh_versions_panel(cx);
        }
        self.refresh_backlinks_for_active(cx);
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
            self.trigger_snapshot_if_dirty(Some(QUIT_SNAPSHOT_TIMEOUT), cx);
            self.save_session(cx);
            return true;
        };
        self.version_preview = None;
        self.workspace.activate_tab(pane, index);
        self.focus_current(window, cx);
        self.refuse(pane, index, closing, cx);
        false
    }

    pub fn prepare_for_app_quit(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let state = tab.editor.read(cx).note().text().close_state();
                let has_file = tab.editor.read(cx).note().text().file_path().is_some();
                if state == TabState::Unsaved && has_file {
                    let _ = tab.editor.update(cx, |ed, cx| {
                        let res = ed.state().save();
                        cx.notify();
                        res
                    });
                }
            }
        }
        let allowed = self.allows_window_close(window, cx);
        if !allowed {
            window.activate_window();
            self.trigger_snapshot_if_dirty(Some(QUIT_SNAPSHOT_TIMEOUT), cx);
            self.save_session(cx);
        }
        allowed
    }

    pub fn focus_current(&self, window: &mut Window, cx: &mut App) {
        if self.modal.is_some() {
            window.focus(&self.modal_focus);
            return;
        }
        if self.agenda_open {
            window.focus(&self.agenda_focus);
            return;
        }
        if let Some(preview) = self.version_preview.as_ref() {
            window.focus(&preview.preview_editor.focus_handle(cx));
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

    pub fn open_link_picker(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if matches!(self.modal, Some(ModalOverlay::LinkPicker(_))) {
            self.close_modal(window, cx);
            return;
        }
        let Some(vault) = self.vault.as_deref() else {
            return;
        };
        let Some(editor) = self.workspace.focused_tab().map(|tab| tab.editor.clone()) else {
            return;
        };
        let Some((context, initial_query)) = editor.update(cx, |ed, _| {
            let state = ed.state();
            let sel_range = state.selected_range();
            if !sel_range.is_empty() {
                let text = state.selected_text().unwrap_or_default();
                if text.contains('\n') {
                    return None;
                }
                return Some((
                    LinkPickerContext::WrapSelection {
                        range: sel_range,
                        label: text,
                    },
                    String::new(),
                ));
            }
            let caret = state.selection().head;
            let full_text = state.text();
            if let Some(existing) = find_link_at_caret(&full_text, state.document(), caret) {
                return Some((
                    LinkPickerContext::EditLink {
                        outer: existing.outer,
                        label: existing.label,
                    },
                    existing.target,
                ));
            }
            Some((
                LinkPickerContext::InsertAtCaret { offset: caret },
                String::new(),
            ))
        }) else {
            return;
        };
        let target_folder_rel = self
            .active_note_rel_path(cx)
            .and_then(|rel| rel.parent().map(Path::to_path_buf))
            .unwrap_or_default();
        let state = LinkPickerState::from_vault(context, vault, target_folder_rel, initial_query);
        self.modal_open_id = self.modal_open_id.wrapping_add(1);
        self.modal = Some(ModalOverlay::LinkPicker(state));
        self.reset_modal_blink(window, cx);
        window.focus(&self.modal_focus);
        cx.notify();
    }

    pub fn open_rename_modal(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if matches!(self.modal, Some(ModalOverlay::RenameNote(_))) {
            self.close_modal(window, cx);
            return;
        }
        let Some(old_rel) = self.active_note_rel_path(cx) else {
            return;
        };
        let state = RenameModalState::new(old_rel);
        self.modal_open_id = self.modal_open_id.wrapping_add(1);
        self.modal = Some(ModalOverlay::RenameNote(state));
        self.reset_modal_blink(window, cx);
        window.focus(&self.modal_focus);
        cx.notify();
    }

    pub fn rename_active_note(
        &mut self,
        new_name_or_rel: &str,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<RenameOutcome, RenameError> {
        let Some(old_rel) = self.active_note_rel_path(cx) else {
            return Err(RenameError::InvalidPath("no active note".to_owned()));
        };
        self.rename_note_path(&old_rel, new_name_or_rel, window, cx)
    }

    pub fn rename_note_path(
        &mut self,
        old_rel: &Path,
        new_name_or_rel: &str,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<RenameOutcome, RenameError> {
        self.apply_vault_rename(
            |vault_root| rename_note_in_vault(vault_root, old_rel, new_name_or_rel),
            window,
            cx,
        )
    }

    fn apply_vault_rename(
        &mut self,
        perform: impl FnOnce(&Path) -> Result<RenameOutcome, RenameError>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<RenameOutcome, RenameError> {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return Err(RenameError::InvalidPath("no vault open".to_owned()));
        };
        let mut tab_rels: Vec<(Entity<EditorView>, PathBuf)> = Vec::new();
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let close_state = tab.editor.read(cx).note().text().close_state();
                if close_state == TabState::Conflicted {
                    return Err(RenameError::SaveFailed(
                        "unresolved conflict banner".to_owned(),
                    ));
                }
                let is_dirty = tab.editor.read(cx).note().text().is_dirty();
                if is_dirty {
                    let save_res = tab.editor.update(cx, |ed, cx| {
                        let res = ed.state().save();
                        cx.notify();
                        res
                    });
                    if let Err(err) = save_res {
                        return Err(RenameError::SaveFailed(err.to_string()));
                    }
                }
                if let Some(open_path) = tab
                    .editor
                    .read(cx)
                    .note()
                    .text()
                    .file_path()
                    .map(Path::to_path_buf)
                    && let Some(rel) = vault_relative_path(&vault_root, &open_path)
                {
                    tab_rels.push((tab.editor.clone(), rel));
                }
            }
        }
        let outcome = perform(&vault_root)?;
        let new_canon =
            fs::canonicalize(&outcome.new_abs).unwrap_or_else(|_| outcome.new_abs.clone());

        for (editor, rel) in tab_rels {
            if rel == outcome.old_rel {
                editor.update(cx, |ed, cx| {
                    ed.rebind_and_reload(new_canon.clone(), cx);
                });
            } else if outcome.rewritten_rel_paths.contains(&rel) {
                editor.update(cx, |ed, cx| {
                    ed.reload_after_external_rewrite(cx);
                });
            }
        }

        if let Some(vault) = self.vault.as_deref() {
            let today = self.current_today();
            if self.agenda_state.is_some() {
                self.agenda_state = Some(AgendaState::build_for_vault(vault, today));
            }
            if self.backlinks_index.is_some() {
                self.backlinks_index = Some(VaultBacklinksIndex::build_for_vault(vault));
            }
            if self.search_index.is_some()
                && let Ok(index) = VaultSearchIndex::build_for_vault(vault)
            {
                self.search_index = Some(index);
            }
        }
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            self.file_tree
                .reveal_path(&outcome.new_rel, self.vault.as_deref());
        }
        self.refresh_backlinks_for_active(cx);
        self.save_session(cx);
        let toast = outcome.toast_message();
        self.show_toast(toast, window, cx);
        Ok(outcome)
    }

    pub fn move_note_to_folder(
        &mut self,
        source_rel: &Path,
        target_folder_rel: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<Option<RenameOutcome>, RenameError> {
        if !FileTreeState::can_drop_note_on_folder(source_rel, target_folder_rel) {
            return Ok(None);
        }
        let Some(file_name) = source_rel.file_name() else {
            return Err(RenameError::InvalidPath(
                source_rel.to_string_lossy().into_owned(),
            ));
        };
        let dest = if target_folder_rel.as_os_str().is_empty() {
            PathBuf::from(file_name)
        } else {
            target_folder_rel.join(file_name)
        };
        let outcome = self.apply_vault_rename(
            |vault_root| rename_note_in_vault_to_rel(vault_root, source_rel, &dest),
            window,
            cx,
        )?;
        Ok(Some(outcome))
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

    fn on_open_link_picker(
        &mut self,
        _: &OpenLinkPicker,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_link_picker(window, cx);
    }

    fn on_rename_note(&mut self, _: &RenameNote, window: &mut Window, cx: &mut Context<Self>) {
        if self.sidebar_open
            && self.file_tree_focus.is_focused(window)
            && self.modal.is_none()
            && self.file_tree.start_inline_rename()
        {
            cx.notify();
            return;
        }
        self.open_rename_modal(window, cx);
    }

    fn on_toggle_agenda(&mut self, _: &ToggleAgenda, window: &mut Window, cx: &mut Context<Self>) {
        self.toggle_agenda(window, cx);
    }

    fn on_toggle_backlinks(
        &mut self,
        _: &ToggleBacklinks,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toggle_backlinks(window, cx);
    }

    fn on_agenda_key_down(
        &mut self,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if !self.agenda_open || self.modal.is_some() {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if key == "escape" {
            self.agenda_open = false;
            self.focus_current(window, cx);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if mods.platform {
            if key == "enter"
                && let Some(task) = self
                    .agenda_state
                    .as_ref()
                    .and_then(AgendaState::selected_task)
            {
                let rel_path = task.rel_path;
                let offset = task.byte_offset;
                self.agenda_open = false;
                self.open_note_path(&rel_path, true, Some(offset), window, cx);
                cx.stop_propagation();
            }
            return;
        }

        if key == "up" || (!mods.control && !mods.alt && key == "k") {
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.move_up();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "down" || (!mods.control && !mods.alt && key == "j") {
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.move_down();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if !mods.control && !mods.alt && key.eq_ignore_ascii_case("g") {
            if let Some(agenda) = self.agenda_state.as_mut() {
                if mods.shift {
                    agenda.select_last();
                } else {
                    agenda.select_first();
                }
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "left" || (!mods.control && !mods.alt && key == "h") {
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.collapse_selected();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "right" || (!mods.control && !mods.alt && key == "l") {
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.expand_selected();
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "enter" {
            let selected = self
                .agenda_state
                .as_ref()
                .and_then(AgendaState::selected_item);
            match selected {
                Some(AgendaNavItem::Task(task)) => {
                    self.agenda_open = false;
                    self.open_note_path(&task.rel_path, false, Some(task.byte_offset), window, cx);
                }
                Some(AgendaNavItem::Section { kind, .. }) => {
                    if let Some(agenda) = self.agenda_state.as_mut() {
                        agenda.toggle_section(kind);
                    }
                    cx.notify();
                }
                None => {}
            }
            cx.stop_propagation();
            return;
        }

        if (key == "space" || (!mods.control && !mods.alt && !mods.shift && key == "x"))
            && let Some(task) = self
                .agenda_state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            self.toggle_agenda_task(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
        }
    }

    fn on_backlinks_key_down(
        &mut self,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if !self.backlinks_open || self.modal.is_some() {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if key == "escape" {
            self.focus_current(window, cx);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "enter" {
            if let Some(entry) = self.backlinks_state.selected_entry().cloned() {
                self.agenda_open = false;
                self.open_note_path(
                    &entry.source_path,
                    mods.platform,
                    Some(entry.byte_offset),
                    window,
                    cx,
                );
                cx.stop_propagation();
            }
            return;
        }

        if mods.platform {
            return;
        }

        if key == "up" || (!mods.control && !mods.alt && key == "k") {
            self.backlinks_state.move_up();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" || (!mods.control && !mods.alt && key == "j") {
            self.backlinks_state.move_down();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if !mods.control && !mods.alt && key.eq_ignore_ascii_case("g") {
            if mods.shift {
                self.backlinks_state.select_last();
            } else {
                self.backlinks_state.select_first();
            }
            cx.stop_propagation();
            cx.notify();
        }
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
            "link.insert" => {
                self.open_link_picker(window, cx);
                return;
            }
            "file.new" => {
                let folder = self.default_new_note_folder(cx);
                self.new_note_in_folder(&folder, window, cx);
                return;
            }
            "file.rename" => {
                self.open_rename_modal(window, cx);
                return;
            }
            "sidebar.toggle" => {
                self.toggle_sidebar(window, cx);
                return;
            }
            "sidebar.reveal" => {
                self.reveal_current_note(window, cx);
                return;
            }
            "theme.toggle" => {
                self.toggle_theme(window, cx);
                return;
            }
            "agenda.toggle" => {
                self.toggle_agenda(window, cx);
                return;
            }
            "backlinks.toggle" => {
                self.toggle_backlinks(window, cx);
                return;
            }
            "workspace.split_right" => {
                self.on_split_right(&SplitRight, window, cx);
                return;
            }
            "versions.toggle" => {
                self.toggle_versions_panel(window, cx);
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
            ModalOverlay::LinkPicker(state) => {
                let current_rel = self.active_note_rel_path(cx);
                let (range, explicit_label) = match state.context() {
                    LinkPickerContext::WrapSelection { range, label } => {
                        (range.clone(), Some(label.clone()))
                    }
                    LinkPickerContext::EditLink { outer, label } => {
                        (outer.clone(), Some(label.clone()))
                    }
                    LinkPickerContext::InsertAtCaret { offset } => (*offset..*offset, None),
                    LinkPickerContext::InlineTrigger { trigger_start } => {
                        (*trigger_start..*trigger_start, None)
                    }
                };
                let replacement = match state.selected_item() {
                    Some(LinkPickerItem::Note(m)) => {
                        let label = explicit_label.as_deref().unwrap_or(&m.entry.title);
                        Some(format_note_link(
                            current_rel.as_deref(),
                            &m.entry.path,
                            label,
                        ))
                    }
                    Some(LinkPickerItem::Url(url)) => {
                        Some(format_url_link(url, explicit_label.as_deref()))
                    }
                    Some(LinkPickerItem::Create { raw_title, .. }) => {
                        if let Some(root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) {
                            match create_note_in_folder(&root, state.target_folder_rel(), raw_title)
                            {
                                Ok(created) => {
                                    let label = explicit_label.as_deref().unwrap_or(&created.title);
                                    let link = format_note_link(
                                        current_rel.as_deref(),
                                        &created.rel_path,
                                        label,
                                    );
                                    self.refresh_vault_file(&created.rel_path, cx);
                                    Some(link)
                                }
                                Err(_) => None,
                            }
                        } else {
                            None
                        }
                    }
                    None => None,
                };
                if let (Some(link_text), Some(editor)) = (
                    replacement,
                    self.workspace.focused_tab().map(|tab| tab.editor.clone()),
                ) {
                    editor.update(cx, |ed, cx| {
                        ed.apply_link_replacement(range, &link_text, cx);
                    });
                    if let Some(rel) = current_rel {
                        let body = editor.read(cx).note().text().text();
                        if let Some(index) = self.backlinks_index.as_mut() {
                            index.upsert_file_text(&rel, &body);
                        }
                        self.refresh_backlinks_for_active(cx);
                    }
                }
                self.focus_current(window, cx);
                cx.notify();
            }
            ModalOverlay::RenameNote(mut state) => {
                let query = state.query.clone();
                match self.rename_active_note(&query, window, cx) {
                    Ok(_) => {
                        self.focus_current(window, cx);
                        cx.notify();
                    }
                    Err(err) => {
                        state.error = Some(err.to_string());
                        self.modal = Some(ModalOverlay::RenameNote(state));
                        self.reset_modal_blink(window, cx);
                        window.focus(&self.modal_focus);
                        cx.notify();
                    }
                }
            }
            ModalOverlay::ConfirmCloseTab(state) => {
                self.modal = Some(ModalOverlay::ConfirmCloseTab(state));
                self.confirm_close_save(window, cx);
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

        if matches!(self.modal, Some(ModalOverlay::ConfirmCloseTab(_))) {
            if key == "escape" {
                self.confirm_close_cancel(window, cx);
                cx.stop_propagation();
            } else if key == "enter" {
                self.confirm_close_save(window, cx);
                cx.stop_propagation();
            }
            return;
        }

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

        if key == "up" || (mods.control && matches!(key, "p" | "k")) {
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_up(),
                    ModalOverlay::FullTextSearch(state) => state.move_up(),
                    ModalOverlay::LinkPicker(state) => state.move_up(),
                    ModalOverlay::RenameNote(_) | ModalOverlay::ConfirmCloseTab(_) => {}
                }
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" || (mods.control && matches!(key, "n" | "j")) {
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_down(),
                    ModalOverlay::FullTextSearch(state) => state.move_down(),
                    ModalOverlay::LinkPicker(state) => state.move_down(),
                    ModalOverlay::RenameNote(_) | ModalOverlay::ConfirmCloseTab(_) => {}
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
                    ModalOverlay::LinkPicker(state) => {
                        state.pop_char();
                    }
                    ModalOverlay::RenameNote(state) => {
                        state.pop_char();
                    }
                    ModalOverlay::ConfirmCloseTab(_) => {}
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
                    ModalOverlay::LinkPicker(state) => state.push_str(&text),
                    ModalOverlay::RenameNote(state) => state.push_str(&text),
                    ModalOverlay::ConfirmCloseTab(_) => {}
                }
            }
            cx.stop_propagation();
            cx.notify();
        }
    }

    fn make_tab(&mut self, note: NoteView, window: &mut Window, cx: &mut Context<Self>) -> Tab {
        let vault_root = self.vault.as_ref().map(|v| v.root().to_path_buf());
        let today_override = self.today_override;
        let theme = self.theme.clone();
        let editor = cx.new(|cx| {
            let mut view = EditorView::new(note, cx);
            view.set_theme(theme, cx);
            if let Some(root) = vault_root {
                view.set_vault_root(root);
            }
            if let Some(today) = today_override {
                view.set_today_override(today);
            }
            view
        });
        let closing = cx.subscribe_in(&editor, window, Self::on_editor_event);
        let focus = editor.focus_handle(cx);
        let watched = editor.clone();
        let focusing = cx.on_focus_in(&focus, window, move |this, _, cx| {
            if let Some((pane, _)) = this.workspace.position_of(|tab| tab.editor == watched) {
                let pane_changed = this.workspace.focused_pane() != pane;
                this.workspace.focus_pane(pane);
                if pane_changed {
                    this.version_preview = None;
                    this.trigger_snapshot_if_dirty(None, cx);
                    if this.versions_panel_open {
                        this.refresh_versions_panel(cx);
                    }
                } else if this
                    .version_preview
                    .as_ref()
                    .is_some_and(|preview| preview.target_editor != watched)
                {
                    this.version_preview = None;
                    if this.versions_panel_open {
                        this.refresh_versions_panel(cx);
                    }
                }
                this.refresh_backlinks_for_active(cx);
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
                if let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf())
                    && let Some(path) = editor
                        .read(cx)
                        .note()
                        .text()
                        .file_path()
                        .map(Path::to_path_buf)
                {
                    if let Some(rel) = vault_relative_path(&vault_root, &path) {
                        let body = editor.read(cx).note().text().text();
                        if let Some(index) = self.search_index.as_mut() {
                            let _ = index.upsert_file(&rel, &path);
                        }
                        if let Some(agenda) = self.agenda_state.as_mut() {
                            agenda.refresh_file_from_text(&rel, &body);
                        }
                        if let Some(backlinks) = self.backlinks_index.as_mut() {
                            backlinks.upsert_file_text(&rel, &body);
                        }
                    }
                    if let Some(rel) = Self::vault_rel_path(&vault_root, &path)
                        && let Some(service) = self.snapshots.as_mut()
                    {
                        service.mark_dirty_file(rel);
                        let _ = service.snapshot_dirty_now(None);
                        self.idle_snapshot_task = None;
                        if self.versions_panel_open {
                            self.refresh_versions_panel(cx);
                        }
                    }
                }
                self.refresh_backlinks_for_active(cx);
                self.save_session(cx);
                cx.notify();
            }
            EditorEvent::NoteCreated(rel_path) => {
                self.refresh_vault_file(rel_path, cx);
                if self.sidebar_open {
                    self.file_tree.refresh(self.vault.as_deref());
                }
            }
            EditorEvent::Action(action) => match action {
                CommandAction::OpenFileFinder => {
                    self.open_quick_open(QuickOpenMode::Files, window, cx);
                }
                CommandAction::OpenCommandPalette => {
                    self.open_quick_open(QuickOpenMode::Commands, window, cx);
                }
                CommandAction::OpenFullTextSearch => self.open_full_text_search(window, cx),
                CommandAction::OpenLinkPicker => self.open_link_picker(window, cx),
                CommandAction::RenameNote => self.open_rename_modal(window, cx),
                CommandAction::NewNote => {
                    let folder = self.default_new_note_folder(cx);
                    self.new_note_in_folder(&folder, window, cx);
                }
                CommandAction::ToggleSidebar => self.toggle_sidebar(window, cx),
                CommandAction::RevealCurrentNote => {
                    self.reveal_current_note(window, cx);
                }
                CommandAction::ToggleTheme => self.toggle_theme(window, cx),
                CommandAction::ToggleAgenda => self.toggle_agenda(window, cx),
                CommandAction::ToggleBacklinks => self.toggle_backlinks(window, cx),
                CommandAction::SplitRight => self.on_split_right(&SplitRight, window, cx),
                CommandAction::ToggleVersions => self.toggle_versions_panel(window, cx),
                CommandAction::OpenDatePopover
                | CommandAction::ToggleVim
                | CommandAction::CloseTab
                | CommandAction::ForceCloseTab => {}
            },
            EditorEvent::EscapeUnhandled => {
                self.exit_version_preview(window, cx);
            }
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
            Closing::KeepUnsaved { pane, index } => {
                let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
                let vim_enabled = editor.read(cx).vim().is_enabled();
                if vim_enabled {
                    self.refuse(pane, index, closing, cx);
                } else {
                    let title = tab_title(editor.read(cx).note().text().file_path());
                    self.modal_open_id = self.modal_open_id.wrapping_add(1);
                    self.modal = Some(ModalOverlay::ConfirmCloseTab(ConfirmCloseState {
                        pane,
                        index,
                        title,
                    }));
                    self.stop_modal_blink();
                    window.focus(&self.modal_focus);
                    cx.notify();
                }
            }
            Closing::KeepConflicted { pane, index } => self.refuse(pane, index, closing, cx),
            Closing::Window => {
                self.trigger_snapshot_if_dirty(Some(QUIT_SNAPSHOT_TIMEOUT), cx);
                self.save_session(cx);
                window.remove_window();
            }
        }
    }

    fn default_new_note_folder(&self, cx: &App) -> PathBuf {
        self.active_note_rel_path(cx)
            .and_then(|rel| rel.parent().map(Path::to_path_buf))
            .unwrap_or_default()
    }

    fn on_new_note(&mut self, _: &NewNote, window: &mut Window, cx: &mut Context<Self>) {
        let folder = if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            self.file_tree.target_folder_for_new_note()
        } else {
            self.default_new_note_folder(cx)
        };
        self.new_note_in_folder(&folder, window, cx);
    }

    fn on_toggle_sidebar(
        &mut self,
        _: &ToggleSidebar,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toggle_sidebar(window, cx);
    }

    fn on_reveal_current_note(
        &mut self,
        _: &RevealCurrentNote,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.reveal_current_note(window, cx);
    }

    fn on_toggle_theme(&mut self, _: &ToggleTheme, window: &mut Window, cx: &mut Context<Self>) {
        self.toggle_theme(window, cx);
    }

    fn open_non_markdown_file(&self, rel_path: &Path) {
        let Some(vault) = self.vault.as_ref() else {
            return;
        };
        let abs = vault.root().join(rel_path);
        let _ = Command::new("open").arg(abs).spawn();
    }

    fn schedule_tree_hover_expand(
        &mut self,
        folder: PathBuf,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.file_tree.is_expanded(&folder) {
            return;
        }
        if self.tree_hover_expand_folder.as_ref() == Some(&folder) {
            return;
        }
        self.tree_hover_expand_folder = Some(folder.clone());
        self.tree_hover_expand_task = Some(cx.spawn_in(window, async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(TREE_HOVER_EXPAND_MS))
                .await;
            let _ = this.update(cx, |view, cx| {
                if view.tree_hover_expand_folder.as_ref() == Some(&folder) {
                    view.file_tree.expand_folder(&folder, view.vault.as_deref());
                    view.tree_hover_expand_folder = None;
                    view.tree_hover_expand_task = None;
                    cx.notify();
                }
            });
        }));
    }

    fn on_file_tree_key_down(
        &mut self,
        event: &KeyDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if !self.sidebar_open || self.modal.is_some() {
            return;
        }
        let keystroke = &event.keystroke;
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;

        if self.file_tree.inline_rename().is_some() {
            if key == "escape" {
                self.file_tree.cancel_inline_rename();
                cx.stop_propagation();
                cx.notify();
                return;
            }
            if key == "enter" {
                if let Some(rename) = self.file_tree.take_inline_rename()
                    && let Err(err) =
                        self.rename_note_path(&rename.rel_path, &rename.text, window, cx)
                {
                    self.show_toast(err.to_string(), window, cx);
                }
                cx.stop_propagation();
                cx.notify();
                return;
            }
            if key == "backspace" {
                if let Some(rename) = self.file_tree.inline_rename_mut() {
                    rename.backspace();
                }
                cx.stop_propagation();
                cx.notify();
                return;
            }
            if !mods.control
                && !mods.alt
                && !mods.platform
                && let Some(text) = printable_input(keystroke)
            {
                if let Some(rename) = self.file_tree.inline_rename_mut() {
                    rename.push_str(&text);
                }
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "escape" {
            self.focus_current(window, cx);
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if mods.platform && key.eq_ignore_ascii_case("n") {
            let folder = self.file_tree.target_folder_for_new_note();
            self.new_note_in_folder(&folder, window, cx);
            cx.stop_propagation();
            return;
        }

        if key == "f2" {
            if self.file_tree.start_inline_rename() {
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "enter" {
            let split = mods.platform;
            let selected = self.file_tree.selected_row().cloned();
            match selected {
                Some(FileTreeRow::Folder { rel_path, .. }) => {
                    self.file_tree
                        .toggle_folder(&rel_path, self.vault.as_deref());
                    cx.notify();
                }
                Some(FileTreeRow::File {
                    rel_path,
                    is_markdown: true,
                    ..
                }) => {
                    self.open_note_path(&rel_path, split, None, window, cx);
                }
                Some(FileTreeRow::File {
                    rel_path,
                    is_markdown: false,
                    ..
                }) => {
                    self.open_non_markdown_file(&rel_path);
                }
                Some(FileTreeRow::EmptyVaultNewNote) => {
                    self.new_note_in_folder(Path::new(""), window, cx);
                }
                _ => {}
            }
            cx.stop_propagation();
            return;
        }

        if mods.platform {
            return;
        }

        if key == "up" {
            self.file_tree.move_up();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" {
            self.file_tree.move_down();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "left" {
            self.file_tree.handle_left(self.vault.as_deref());
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "right" {
            self.file_tree.handle_right(self.vault.as_deref());
            cx.stop_propagation();
            cx.notify();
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
        self.trigger_snapshot_if_dirty(None, cx);
        self.version_preview = None;
        if self.workspace.close_tab(pane, index).is_some() {
            if self.versions_panel_open {
                self.refresh_versions_panel(cx);
            }
            self.refresh_backlinks_for_active(cx);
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
            self.version_preview = None;
            if self.versions_panel_open {
                self.refresh_versions_panel(cx);
            }
            self.focus_current(window, cx);
            self.save_session(cx);
            cx.notify();
        }
    }

    fn render_tab_strip(
        &self,
        pane: usize,
        show_panel_toggles: bool,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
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
            .window_control_area(WindowControlArea::Drag)
            .on_click(|event, window, _| {
                if event.click_count() == 2 {
                    window.titlebar_double_click();
                }
            });
        if pane == 0 && !self.sidebar_open {
            strip = strip.pl(px(TRAFFIC_LIGHTS_W)).child(
                div()
                    .id("titlebar-sidebar-toggle")
                    .flex()
                    .items_center()
                    .justify_center()
                    .w(px(26.0))
                    .h(px(PANE_TAB_H))
                    .mr(px(4.0))
                    .rounded(px(5.0))
                    .text_size(px(13.0))
                    .text_color(theme.text_muted)
                    .hover(|s| s.bg(theme.hover))
                    .child("\u{25EB}")
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.toggle_sidebar(window, cx);
                    })),
            );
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
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        if let Some((pane, index)) =
                            this.workspace.position_of(|tab| tab.editor == close_target)
                            && let Some(closing) = this.closing_tab(pane, index, cx)
                        {
                            this.close(closing, window, cx);
                        }
                    }))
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
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        if let Some((pane, index)) =
                            this.workspace.position_of(|tab| tab.editor == target)
                        {
                            this.trigger_snapshot_if_dirty(None, cx);
                            this.version_preview = None;
                            this.agenda_open = false;
                            this.workspace.activate_tab(pane, index);
                            if this.versions_panel_open {
                                this.refresh_versions_panel(cx);
                            }
                            this.refresh_backlinks_for_active(cx);
                            this.focus_current(window, cx);
                            this.save_session(cx);
                            cx.notify();
                        }
                    })),
            );
        }
        strip = strip.child(
            div()
                .flex_1()
                .h_full()
                .window_control_area(WindowControlArea::Drag),
        );
        if show_panel_toggles {
            let agenda_active = self.agenda_open;
            let backlinks_active = self.backlinks_open;
            let versions_active = self.versions_panel_open;
            let backlinks_count = self.backlinks_state.entries().len();
            let backlinks_label = if backlinks_count > 0 {
                format!("Backlinks {backlinks_count}")
            } else {
                "Backlinks".to_owned()
            };
            strip = strip.child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(4.0))
                    .child(
                        div()
                            .id("titlebar-agenda-toggle")
                            .flex()
                            .items_center()
                            .h(px(PANE_TAB_H))
                            .px(px(8.0))
                            .rounded(px(5.0))
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .when(agenda_active, |btn| {
                                btn.bg(theme.accent_soft).text_color(theme.accent)
                            })
                            .when(!agenda_active, |btn| btn.text_color(theme.text_muted))
                            .child("Agenda")
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.toggle_agenda(window, cx);
                            })),
                    )
                    .child(
                        div()
                            .id("titlebar-backlinks-toggle")
                            .flex()
                            .items_center()
                            .h(px(PANE_TAB_H))
                            .px(px(8.0))
                            .rounded(px(5.0))
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .when(backlinks_active, |btn| {
                                btn.bg(theme.accent_soft).text_color(theme.accent)
                            })
                            .when(!backlinks_active, |btn| btn.text_color(theme.text_muted))
                            .child(SharedString::from(backlinks_label))
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.toggle_backlinks(window, cx);
                            })),
                    )
                    .child(
                        div()
                            .id("toggle-versions-button")
                            .flex()
                            .items_center()
                            .h(px(PANE_TAB_H))
                            .px(px(8.0))
                            .rounded(px(5.0))
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .when(versions_active, |btn| {
                                btn.bg(theme.accent_soft).text_color(theme.accent)
                            })
                            .when(!versions_active, |btn| btn.text_color(theme.text_muted))
                            .child("Versions")
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.toggle_versions_panel(window, cx);
                            })),
                    ),
            );
        }
        strip
    }

    fn render_file_tree_sidebar(
        &self,
        window: &Window,
        cx: &mut Context<Self>,
    ) -> impl IntoElement {
        let theme = &self.theme;
        let tree_focused = self.file_tree_focus.is_focused(window);
        let active_rel = self.active_note_rel_path(cx);
        let selected_idx = self.file_tree.selected_index();
        let show_all = self.file_tree.show_all_files();
        let inline_rename = self.file_tree.inline_rename().cloned();
        let drag_source = self.tree_drag_source.clone();

        let header = div()
            .id("file-tree-header")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .h(px(TITLEBAR_H))
            .pl(px(TRAFFIC_LIGHTS_W))
            .pr(px(8.0))
            .bg(theme.chrome)
            .border_b_1()
            .border_color(theme.border)
            .window_control_area(WindowControlArea::Drag)
            .child(
                div()
                    .id("sidebar-collapse-toggle")
                    .flex()
                    .items_center()
                    .justify_center()
                    .w(px(26.0))
                    .h(px(PANE_TAB_H))
                    .rounded(px(5.0))
                    .text_size(px(13.0))
                    .bg(theme.accent_soft)
                    .text_color(theme.accent)
                    .child("\u{25EB}")
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.toggle_sidebar(window, cx);
                    })),
            )
            .child(
                div()
                    .flex_1()
                    .h_full()
                    .window_control_area(WindowControlArea::Drag),
            )
            .child(
                div()
                    .id("sidebar-all-files-toggle")
                    .flex()
                    .items_center()
                    .h(px(22.0))
                    .px(px(7.0))
                    .rounded(px(4.0))
                    .text_size(px(11.0))
                    .font_weight(FontWeight::MEDIUM)
                    .when(show_all, |btn| {
                        btn.bg(theme.accent_soft).text_color(theme.accent)
                    })
                    .when(!show_all, |btn| btn.text_color(theme.text_muted))
                    .child(if show_all { "All" } else { "Notes" })
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(|this, _, _, cx| {
                        cx.stop_propagation();
                        this.toggle_sidebar_all_files(cx);
                    })),
            );

        let mut list = div()
            .id("file-tree-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .py(px(6.0))
            .px(px(6.0))
            .gap(px(1.0))
            .overflow_y_scroll()
            .can_drop(|dragged, _, _| {
                dragged.downcast_ref::<DraggedNote>().is_some_and(|note| {
                    FileTreeState::can_drop_note_on_folder(&note.rel_path, Path::new(""))
                })
            })
            .on_drop(cx.listener(|this, dragged: &DraggedNote, window, cx| {
                this.tree_drag_source = None;
                this.tree_hover_expand_folder = None;
                this.tree_hover_expand_task = None;
                let _ = this.move_note_to_folder(&dragged.rel_path, Path::new(""), window, cx);
            }));

        for (idx, row) in self.file_tree.rows().iter().enumerate() {
            let is_selected = selected_idx == Some(idx);
            match row {
                FileTreeRow::Folder {
                    rel_path,
                    name,
                    depth,
                    expanded,
                } => {
                    let folder_path = rel_path.clone();
                    let click_path = rel_path.clone();
                    let drop_path = rel_path.clone();
                    let can_drop_path = rel_path.clone();
                    let hover_path = rel_path.clone();
                    let chevron = if *expanded { "\u{25BE}" } else { "\u{25B8}" };
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT;
                    let accent_soft = theme.accent_soft;
                    let accent_line = theme.accent_line;
                    list = list.child(
                        div()
                            .id(("file-tree-folder", idx))
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(5.0))
                            .h(px(TREE_ROW_H))
                            .pl(px(indent))
                            .pr(px(8.0))
                            .rounded(px(5.0))
                            .text_size(px(13.0))
                            .text_color(theme.text)
                            .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                            .when(is_selected && !tree_focused, |el| el.bg(theme.hover))
                            .can_drop(move |dragged, _, _| {
                                dragged.downcast_ref::<DraggedNote>().is_some_and(|note| {
                                    FileTreeState::can_drop_note_on_folder(
                                        &note.rel_path,
                                        &can_drop_path,
                                    )
                                })
                            })
                            .drag_over::<DraggedNote>(move |style, _, _, _| {
                                style.bg(accent_soft).border_1().border_color(accent_line)
                            })
                            .on_drag_move::<DraggedNote>(cx.listener(move |this, _, window, cx| {
                                this.schedule_tree_hover_expand(hover_path.clone(), window, cx);
                            }))
                            .on_drop(cx.listener(move |this, dragged: &DraggedNote, window, cx| {
                                this.tree_drag_source = None;
                                this.tree_hover_expand_folder = None;
                                this.tree_hover_expand_task = None;
                                let _ = this.move_note_to_folder(
                                    &dragged.rel_path,
                                    &drop_path,
                                    window,
                                    cx,
                                );
                            }))
                            .on_click(cx.listener(move |this, _, window, cx| {
                                this.file_tree.select_path(&click_path);
                                this.file_tree
                                    .toggle_folder(&folder_path, this.vault.as_deref());
                                window.focus(&this.file_tree_focus);
                                cx.notify();
                            }))
                            .child(
                                div()
                                    .w(px(TREE_ICON))
                                    .text_size(px(10.0))
                                    .text_color(theme.text_muted)
                                    .child(chevron),
                            )
                            .child(
                                div()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .child(SharedString::from(name.clone())),
                            ),
                    );
                }
                FileTreeRow::File {
                    rel_path,
                    display_name,
                    depth,
                    is_markdown,
                    ..
                } => {
                    let is_current = active_rel.as_deref() == Some(rel_path.as_path());
                    let is_dragging = drag_source.as_deref() == Some(rel_path.as_path());
                    let is_renaming = inline_rename
                        .as_ref()
                        .is_some_and(|r| r.rel_path == *rel_path);
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT;
                    let click_path = rel_path.clone();
                    let is_md = *is_markdown;
                    let icon_color = if is_current {
                        theme.accent
                    } else {
                        theme.text_muted
                    };
                    let label_color = if is_md {
                        theme.text
                    } else {
                        theme.text_secondary
                    };
                    let mut row_el = div()
                        .id(("file-tree-file", idx))
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(5.0))
                        .h(px(TREE_ROW_H))
                        .pl(px(indent))
                        .pr(px(8.0))
                        .rounded(px(5.0))
                        .text_size(px(13.0))
                        .text_color(label_color)
                        .when(is_current, |el| el.font_weight(FontWeight::MEDIUM))
                        .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                        .when(is_selected && !tree_focused, |el| el.bg(theme.hover))
                        .when(is_dragging, |el| el.opacity(0.45))
                        .child(
                            div()
                                .w(px(TREE_ICON))
                                .text_size(px(11.0))
                                .text_color(icon_color)
                                .child(if is_md { "\u{25A1}" } else { "\u{25CB}" }),
                        );

                    if is_renaming {
                        let rename_text = inline_rename
                            .as_ref()
                            .map(|r| r.text.clone())
                            .unwrap_or_default();
                        row_el = row_el.child(
                            div()
                                .flex_1()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded(px(3.0))
                                .bg(theme.surface)
                                .border_1()
                                .border_color(theme.accent)
                                .text_color(theme.text)
                                .child(SharedString::from(rename_text)),
                        );
                    } else {
                        row_el = row_el.child(
                            div()
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .child(SharedString::from(display_name.clone())),
                        );
                    }

                    if is_md && !is_renaming {
                        let drag_payload = DraggedNote {
                            rel_path: rel_path.clone(),
                            label: display_name.clone(),
                        };
                        let ghost_bg = theme.surface;
                        let ghost_border = theme.border_strong;
                        let ghost_text = theme.text;
                        let ghost_font = theme.ui_font_family;
                        row_el = row_el.on_drag(drag_payload, move |dragged, _, _, cx| {
                            let label = dragged.label.clone();
                            cx.new(|_| DraggedNoteGhost {
                                label,
                                bg: ghost_bg,
                                border: ghost_border,
                                text: ghost_text,
                                font: ghost_font,
                            })
                        });
                    }

                    list = list.child(row_el.on_click(cx.listener(
                        move |this, event: &gpui::ClickEvent, window, cx| {
                            this.file_tree.select_path(&click_path);
                            if is_md {
                                this.open_note_path(
                                    &click_path,
                                    event.modifiers().platform,
                                    None,
                                    window,
                                    cx,
                                );
                            } else {
                                this.open_non_markdown_file(&click_path);
                                window.focus(&this.file_tree_focus);
                                cx.notify();
                            }
                        },
                    )));
                }
                FileTreeRow::EmptyFolder { depth, label, .. } => {
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT + TREE_ICON + 5.0;
                    list = list.child(
                        div()
                            .id(("file-tree-empty-folder", idx))
                            .flex()
                            .items_center()
                            .h(px(TREE_ROW_H))
                            .pl(px(indent))
                            .pr(px(8.0))
                            .text_size(px(12.0))
                            .text_color(theme.text_muted)
                            .child(SharedString::from(label.clone())),
                    );
                }
                FileTreeRow::EmptyVaultMessage => {
                    list = list.child(
                        div()
                            .id("file-tree-empty-vault")
                            .flex()
                            .items_center()
                            .h(px(TREE_ROW_H))
                            .px(px(10.0))
                            .text_size(px(12.5))
                            .text_color(theme.text_muted)
                            .child("No notes yet"),
                    );
                }
                FileTreeRow::EmptyVaultNewNote => {
                    list = list.child(
                        div()
                            .id("file-tree-empty-new-note")
                            .flex()
                            .items_center()
                            .h(px(TREE_ROW_H))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.accent)
                            .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                            .when(is_selected && !tree_focused, |el| el.bg(theme.hover))
                            .child("New note \u{2318}N")
                            .on_click(cx.listener(|this, _, window, cx| {
                                this.new_note_in_folder(Path::new(""), window, cx);
                            })),
                    );
                }
            }
        }

        let resize_handle = div()
            .id("file-tree-resize-handle")
            .w(px(4.0))
            .h_full()
            .flex_none()
            .cursor_col_resize()
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, _, cx| {
                    this.sidebar_resizing = true;
                    cx.stop_propagation();
                }),
            );

        div()
            .id("file-tree-sidebar")
            .flex()
            .flex_row()
            .flex_none()
            .w(px(self.sidebar_width))
            .h_full()
            .bg(theme.chrome)
            .border_r_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .key_context("AnthologyFileTree")
            .track_focus(&self.file_tree_focus)
            .on_key_down(cx.listener(Self::on_file_tree_key_down))
            .child(
                div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .h_full()
                    .child(header)
                    .child(list),
            )
            .child(resize_handle)
    }

    fn render_agenda_view(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let today = self.current_today();
        let month = MONTHS[usize::from(today.month().unsigned_abs()) - 1];
        let date_str = format!("{month} {}, {}", today.day(), today.year());

        let (open_tasks, note_count, items, selected_index) = match self.agenda_state.as_ref() {
            Some(agenda) => (
                agenda.total_open_tasks(),
                agenda.open_task_note_count(),
                agenda.visible_items(),
                agenda.selected_index(),
            ),
            None => (0, 0, Vec::new(), 0),
        };
        let summary = format!(
            "{open_tasks} open {} in {note_count} {}",
            if open_tasks == 1 { "task" } else { "tasks" },
            if note_count == 1 { "note" } else { "notes" }
        );

        let tag_look = theme.pill_look(PillState::Tag);
        let mut list = div()
            .id("agenda-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .w_full()
            .max_w(px(AGENDA_MAX_W))
            .px(px(28.0))
            .py(px(12.0))
            .gap(px(2.0))
            .overflow_y_scroll();

        if items.is_empty() {
            list = list.child(
                div()
                    .py(px(24.0))
                    .text_size(px(14.0))
                    .text_color(theme.text_muted)
                    .child("No open tasks in this vault."),
            );
        } else {
            for (idx, item) in items.into_iter().enumerate() {
                let is_selected = idx == selected_index;
                match item {
                    AgendaNavItem::Section {
                        kind,
                        count,
                        flagged,
                        collapsed,
                    } => {
                        let is_overdue = kind == SectionKind::Overdue;
                        let chevron = if collapsed { "\u{25B8}" } else { "\u{25BE}" };
                        let header_color = if is_overdue {
                            theme.danger
                        } else {
                            theme.text_secondary
                        };
                        let rule_color = if is_overdue {
                            theme.danger_line
                        } else {
                            theme.border
                        };
                        list = list.child(
                            div()
                                .id(("agenda-section", idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(AGENDA_SECTION_H))
                                .mt(px(if idx == 0 { 0.0 } else { 10.0 }))
                                .px(px(8.0))
                                .rounded(px(5.0))
                                .border_b_1()
                                .border_color(rule_color)
                                .when(is_selected, |el| el.bg(theme.accent_soft))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(6.0))
                                        .text_size(px(12.0))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(header_color)
                                        .child(chevron)
                                        .child(section_title(kind))
                                        .child(
                                            div()
                                                .text_color(if is_overdue {
                                                    theme.danger
                                                } else {
                                                    theme.text_muted
                                                })
                                                .font_weight(FontWeight::NORMAL)
                                                .child(SharedString::from(count.to_string())),
                                        )
                                        .when(flagged > 0, |el| {
                                            el.child(div().text_color(theme.danger).child(
                                                SharedString::from(format!(
                                                    "\u{00B7} \u{26A0} {flagged}"
                                                )),
                                            ))
                                        }),
                                )
                                .on_click(cx.listener(move |this, _, _, cx| {
                                    cx.stop_propagation();
                                    if let Some(agenda) = this.agenda_state.as_mut() {
                                        agenda.select(idx);
                                        agenda.toggle_section(kind);
                                    }
                                    cx.notify();
                                })),
                        );
                    }
                    AgendaNavItem::Task(task) => {
                        let jump_path = task.rel_path.clone();
                        let jump_offset = task.byte_offset;
                        let toggle_path = task.rel_path.clone();
                        let toggle_offset = task.byte_offset;
                        let is_overdue = task.section == SectionKind::Overdue;

                        let priority_badge = match task.priority {
                            Some(Priority::High) => Some(("!", theme.warning)),
                            Some(Priority::Med) => Some(("!med", theme.text_secondary)),
                            Some(Priority::Low) => Some(("\u{2193}", theme.text_muted)),
                            None => None,
                        };

                        let mut left = div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(8.0))
                            .min_w_0()
                            .flex_1();

                        left = left.child(
                            div()
                                .id(("agenda-checkbox", idx))
                                .flex()
                                .items_center()
                                .justify_center()
                                .w(px(AGENDA_CHECKBOX_SIZE))
                                .h(px(AGENDA_CHECKBOX_SIZE))
                                .flex_none()
                                .rounded(px(3.5))
                                .border_1()
                                .border_color(theme.border_strong)
                                .bg(theme.surface)
                                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                                .on_click(cx.listener(move |this, _, _, cx| {
                                    cx.stop_propagation();
                                    this.toggle_agenda_task(&toggle_path, toggle_offset, cx);
                                })),
                        );

                        if let Some((mark, color)) = priority_badge {
                            left = left.child(
                                div()
                                    .flex_none()
                                    .text_size(px(11.5))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(color)
                                    .child(mark),
                            );
                        }

                        left = left.child(
                            div()
                                .text_size(px(13.5))
                                .text_color(theme.text)
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .child(SharedString::from(task.title)),
                        );

                        if task.repeat.is_some() {
                            left = left.child(
                                div()
                                    .flex_none()
                                    .text_size(px(12.0))
                                    .text_color(theme.text_muted)
                                    .child("\u{21BB}"),
                            );
                        }

                        if task.flagged {
                            left = left.child(
                                div()
                                    .flex_none()
                                    .text_size(px(12.0))
                                    .text_color(theme.danger)
                                    .child("\u{26A0}"),
                            );
                        }

                        for tag in task.inline_tags {
                            left = left.child(
                                div()
                                    .flex_none()
                                    .px(px(6.0))
                                    .py(px(1.0))
                                    .rounded(px(4.0))
                                    .bg(tag_look.fill)
                                    .text_size(px(11.0))
                                    .text_color(tag_look.text)
                                    .child(SharedString::from(tag)),
                            );
                        }

                        let mut right = div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(8.0))
                            .flex_none()
                            .pl(px(12.0));

                        if let Some(when_label) = task.when_label {
                            right = right.child(
                                div()
                                    .text_size(px(11.5))
                                    .when(is_overdue, |el| {
                                        el.font_weight(FontWeight::MEDIUM).text_color(theme.danger)
                                    })
                                    .when(!is_overdue, |el| el.text_color(theme.text_muted))
                                    .child(SharedString::from(when_label)),
                            );
                        }

                        if let Some(due_badge) = task.due_badge {
                            right = right.child(
                                div()
                                    .px(px(6.0))
                                    .py(px(1.0))
                                    .rounded(px(4.0))
                                    .border_1()
                                    .border_color(theme.pill_border)
                                    .text_size(px(11.0))
                                    .text_color(theme.pill_text)
                                    .child(SharedString::from(due_badge)),
                            );
                        }

                        right = right.child(
                            div()
                                .text_size(px(12.0))
                                .text_color(theme.text_muted)
                                .child(SharedString::from(task.note_name)),
                        );

                        list = list.child(
                            div()
                                .id(("agenda-task", idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(AGENDA_ROW_H))
                                .px(px(10.0))
                                .rounded(px(6.0))
                                .when(is_selected, |row| row.bg(theme.accent_soft))
                                .child(left)
                                .child(right)
                                .on_click(cx.listener(move |this, _, window, cx| {
                                    cx.stop_propagation();
                                    this.agenda_open = false;
                                    this.open_note_path(
                                        &jump_path,
                                        false,
                                        Some(jump_offset),
                                        window,
                                        cx,
                                    );
                                })),
                        );
                    }
                }
            }
        }

        div()
            .id("agenda-view")
            .flex()
            .flex_col()
            .items_center()
            .flex_1()
            .min_h_0()
            .w_full()
            .bg(theme.bg)
            .font_family(theme.ui_font_family)
            .track_focus(&self.agenda_focus)
            .on_key_down(cx.listener(Self::on_agenda_key_down))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_baseline()
                    .justify_between()
                    .w_full()
                    .max_w(px(AGENDA_MAX_W))
                    .px(px(28.0))
                    .pt(px(20.0))
                    .pb(px(10.0))
                    .border_b_1()
                    .border_color(theme.border)
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_baseline()
                            .gap(px(10.0))
                            .child(
                                div()
                                    .text_size(px(20.0))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(theme.text)
                                    .child("Agenda"),
                            )
                            .child(
                                div()
                                    .text_size(px(13.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(date_str)),
                            ),
                    )
                    .child(
                        div()
                            .text_size(px(12.0))
                            .text_color(theme.text_muted)
                            .child(SharedString::from(summary)),
                    ),
            )
            .child(list)
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .w_full()
                    .h(px(30.0))
                    .px(px(16.0))
                    .border_t_1()
                    .border_color(theme.border)
                    .bg(theme.chrome)
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .child("\u{2191}\u{2193}/jk move \u{00B7} \u{2190}\u{2192}/hl fold \u{00B7} \u{2423}/x done \u{00B7} \u{21A9} open \u{00B7} \u{2318}J close"),
            )
    }

    fn render_backlinks_panel(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let entries = self.backlinks_state.entries();
        let selected_index = self.backlinks_state.selected_index();
        let target_label = self
            .backlinks_state
            .target_path()
            .map(|p| tab_title(Some(p)))
            .unwrap_or_else(|| "No active note".to_owned());

        let mut list = div()
            .id("backlinks-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .w_full()
            .p(px(8.0))
            .gap(px(4.0))
            .overflow_y_scroll();

        if self.backlinks_state.target_path().is_none() {
            list = list.child(
                div()
                    .px(px(8.0))
                    .py(px(12.0))
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child("Open a vault note to inspect backlinks."),
            );
        } else if entries.is_empty() {
            list = list.child(
                div()
                    .px(px(8.0))
                    .py(px(12.0))
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child("No linked mentions."),
            );
        } else {
            for (idx, entry) in entries.iter().enumerate() {
                let is_selected = idx == selected_index;
                let source_path = entry.source_path.clone();
                let offset = entry.byte_offset;
                list = list.child(
                    div()
                        .id(("backlink-row", idx))
                        .flex()
                        .flex_col()
                        .gap(px(3.0))
                        .px(px(10.0))
                        .py(px(8.0))
                        .rounded(px(6.0))
                        .when(is_selected, |el| el.bg(theme.accent_soft))
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .gap(px(6.0))
                                .child(
                                    div()
                                        .text_size(px(13.0))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(theme.text)
                                        .overflow_hidden()
                                        .whitespace_nowrap()
                                        .child(SharedString::from(entry.source_title.clone())),
                                )
                                .child(
                                    div()
                                        .flex_none()
                                        .text_size(px(11.0))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(format!("Ln {}", entry.line))),
                                ),
                        )
                        .when(!entry.source_folder.is_empty(), |el| {
                            el.child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(entry.source_folder.clone())),
                            )
                        })
                        .child(render_highlighted_snippet(
                            &entry.snippet,
                            Some(&entry.highlight),
                            theme,
                        ))
                        .on_click(cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            this.backlinks_state.select(idx);
                            this.agenda_open = false;
                            this.open_note_path(&source_path, false, Some(offset), window, cx);
                        })),
                );
            }
        }

        div()
            .id("backlinks-panel")
            .flex()
            .flex_col()
            .w(px(SIDE_PANEL_W))
            .flex_none()
            .h_full()
            .bg(theme.chrome)
            .border_l_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .track_focus(&self.backlinks_focus)
            .on_key_down(cx.listener(Self::on_backlinks_key_down))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .h(px(38.0))
                    .px(px(12.0))
                    .border_b_1()
                    .border_color(theme.border)
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(6.0))
                            .child(
                                div()
                                    .text_size(px(12.5))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(theme.text)
                                    .child("Backlinks"),
                            )
                            .child(
                                div()
                                    .px(px(5.0))
                                    .rounded(px(4.0))
                                    .bg(theme.tag_bg)
                                    .text_size(px(11.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(entries.len().to_string())),
                            ),
                    )
                    .child(
                        div()
                            .text_size(px(11.5))
                            .text_color(theme.text_muted)
                            .overflow_hidden()
                            .whitespace_nowrap()
                            .child(SharedString::from(target_label)),
                    ),
            )
            .child(list)
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .h(px(30.0))
                    .px(px(12.0))
                    .border_t_1()
                    .border_color(theme.border)
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .child("\u{2191}\u{2193}/jk move \u{00B7} \u{21A9} open \u{00B7} \u{2318}\u{21A9} split"),
            )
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
        let now_secs = now_epoch_secs();
        let snapshot_label = self
            .snapshots
            .as_ref()
            .map(|service| service.status_label(now_secs))
            .unwrap_or_else(|| NO_SNAPSHOTS.to_owned());

        if let Some(preview) = self.version_preview.as_ref() {
            let formatted = format_version_timestamp(preview.entry.timestamp, now_secs);
            let mut fields: Vec<String> = vault_name.map(str::to_owned).into_iter().collect();
            fields.push(format!("{formatted} \u{00B7} read-only preview"));
            return bar.child(fields.join(" \u{00B7} "));
        }

        let Some(tab) = self.workspace.focused_tab() else {
            let fields = empty_status_fields_with_snapshot(
                vault_name,
                &snapshot_label,
                self.notice.as_deref(),
            );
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
        let fields = status_fields_with_snapshot(
            vault_name,
            &snapshot_label,
            status.line,
            status.column,
            &status.message,
        );
        bar.child(fields.join(" \u{00B7} "))
    }

    fn render_preview_banner(
        &self,
        preview: &VersionPreview,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let theme = &self.theme;
        let formatted = format_version_timestamp(preview.entry.timestamp, now_epoch_secs());
        let label = format!(
            "Previewing {} \u{00B7} {} \u{00B7} read-only",
            formatted,
            preview.entry.source_label()
        );
        div()
            .id("version-preview-banner")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .w_full()
            .h(px(36.0))
            .px(px(16.0))
            .bg(theme.accent_soft)
            .border_b_1()
            .border_color(theme.accent_line)
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                div()
                    .text_color(theme.text)
                    .child(SharedString::from(label)),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .child(
                        div()
                            .id("preview-back-to-current")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.surface)
                            .border_1()
                            .border_color(theme.border_strong)
                            .text_size(px(12.0))
                            .text_color(theme.text)
                            .child("Back to current (esc)")
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.exit_version_preview(window, cx);
                            })),
                    )
                    .child(
                        div()
                            .id("preview-restore-version")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.accent)
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.accent_ink)
                            .child("Restore this version")
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.restore_previewed_version(window, cx);
                            })),
                    ),
            )
    }

    fn render_versions_panel(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let now_secs = now_epoch_secs();
        let panel = &self.versions_panel;
        let selected = panel.selected_index();

        let header = div()
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .h(px(PANEL_HEADER_H))
            .px(px(12.0))
            .border_b_1()
            .border_color(theme.border)
            .child(
                div()
                    .text_size(px(12.5))
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.text)
                    .child("Previous versions"),
            )
            .child(
                div()
                    .id("versions-panel-close")
                    .px(px(6.0))
                    .py(px(2.0))
                    .rounded(px(4.0))
                    .text_size(px(13.0))
                    .text_color(theme.text_muted)
                    .child(CLOSE_CROSS)
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.toggle_versions_panel(window, cx);
                    })),
            );

        let mut body = div()
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .overflow_hidden()
            .py(px(6.0));

        if panel.is_indexing() {
            body = body.child(
                div()
                    .px(px(12.0))
                    .py(px(12.0))
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child("Indexing history\u{2026}"),
            );
        } else if panel.total_items() == 0 {
            body = body.child(
                div()
                    .px(px(12.0))
                    .py(px(12.0))
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child("No previous versions yet"),
            );
        } else {
            let mut global_idx = 0usize;
            if !panel.snapshots().is_empty() {
                body = body.child(
                    div()
                        .px(px(12.0))
                        .py(px(4.0))
                        .text_size(px(11.5))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child(SharedString::from(format!(
                            "Auto-snapshots ({})",
                            panel.snapshots().len()
                        ))),
                );
                for item in panel.snapshots() {
                    let row_idx = global_idx;
                    global_idx += 1;
                    body = body.child(self.render_version_row(
                        row_idx,
                        item,
                        row_idx == selected,
                        now_secs,
                        cx,
                    ));
                }
            }
            if !panel.git_commits().is_empty() {
                body = body.child(
                    div()
                        .px(px(12.0))
                        .pt(px(10.0))
                        .pb(px(4.0))
                        .text_size(px(11.5))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child(SharedString::from(format!(
                            "Git commits ({})",
                            panel.git_commits().len()
                        ))),
                );
                for item in panel.git_commits() {
                    let row_idx = global_idx;
                    global_idx += 1;
                    body = body.child(self.render_version_row(
                        row_idx,
                        item,
                        row_idx == selected,
                        now_secs,
                        cx,
                    ));
                }
            }
        }

        let mut footer = div()
            .flex()
            .flex_col()
            .border_t_1()
            .border_color(theme.border)
            .px(px(12.0))
            .py(px(6.0))
            .gap(px(4.0));

        if !panel.large_files().is_empty() {
            let count = panel.large_files().len();
            let arrow = if panel.large_files_expanded() {
                "\u{25BE}"
            } else {
                "\u{203A}"
            };
            let notice = if count == 1 {
                format!("{arrow} 1 large file isn't kept in history")
            } else {
                format!("{arrow} {count} large files aren't kept in history")
            };
            footer = footer.child(
                div()
                    .id("versions-large-files-toggle")
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .child(SharedString::from(notice))
                    .on_click(cx.listener(|this, _, _, cx| {
                        cx.stop_propagation();
                        this.versions_panel.toggle_large_files();
                        cx.notify();
                    })),
            );
            if panel.large_files_expanded() {
                for skipped in panel.large_files() {
                    let size_label = skipped
                        .size
                        .map(format_byte_size)
                        .unwrap_or_else(|| ">10 MiB".to_owned());
                    footer = footer.child(
                        div()
                            .flex()
                            .flex_row()
                            .justify_between()
                            .pl(px(10.0))
                            .text_size(px(11.0))
                            .text_color(theme.text_muted)
                            .child(SharedString::from(skipped.path.clone()))
                            .child(SharedString::from(size_label)),
                    );
                }
            }
        }

        footer = footer.child(
            div()
                .text_size(px(11.0))
                .text_color(theme.text_muted)
                .child("j/k move \u{00B7} \u{21A9} preview \u{00B7} esc editor"),
        );

        div()
            .id("previous-versions-panel")
            .flex()
            .flex_col()
            .w(px(SIDE_PANEL_W))
            .h_full()
            .flex_none()
            .bg(theme.surface_2)
            .border_l_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .track_focus(&self.versions_panel_focus)
            .on_key_down(cx.listener(Self::on_versions_panel_key_down))
            .child(header)
            .child(body)
            .child(footer)
    }

    fn render_version_row(
        &self,
        index: usize,
        item: &VersionListItem,
        selected: bool,
        now_secs: i64,
        cx: &mut Context<Self>,
    ) -> impl IntoElement {
        let theme = &self.theme;
        let timestamp_label = format_version_timestamp(item.timestamp, now_secs);
        let subtitle = match item.source {
            VersionSource::Snapshot => "Auto-snapshot".to_owned(),
            VersionSource::GitCommit => format!("{} \u{00B7} {}", item.short_oid(), item.summary),
        };
        let stats_el = item.stats.map(|stats| {
            div()
                .flex()
                .flex_row()
                .items_center()
                .gap(px(4.0))
                .font_family(theme.mono_font_family)
                .text_size(px(11.0))
                .child(
                    div()
                        .text_color(theme.diff_add_text)
                        .child(SharedString::from(format!("+{}", stats.added))),
                )
                .child(
                    div()
                        .text_color(theme.diff_del_text)
                        .child(SharedString::from(format!("-{}", stats.removed))),
                )
        });
        let entry = item.clone();
        div()
            .id(("version-row", index))
            .flex()
            .flex_col()
            .justify_center()
            .h(px(VERSION_ROW_H))
            .px(px(10.0))
            .mx(px(6.0))
            .rounded(px(6.0))
            .when(selected, |row| row.bg(theme.accent_soft))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.text)
                            .child(SharedString::from(timestamp_label)),
                    )
                    .children(stats_el),
            )
            .child(
                div()
                    .text_size(px(11.5))
                    .text_color(theme.text_muted)
                    .overflow_hidden()
                    .whitespace_nowrap()
                    .child(SharedString::from(subtitle)),
            )
            .on_click(cx.listener(move |this, _, window, cx| {
                cx.stop_propagation();
                this.versions_panel.select(index);
                this.open_version_preview(entry.clone(), window, cx);
            }))
    }

    fn render_modal(&self, now: Instant, cx: &mut Context<Self>) -> Option<gpui::AnyElement> {
        let modal = self.modal.as_ref()?;
        let theme = &self.theme;
        if let ModalOverlay::ConfirmCloseTab(state) = modal {
            let sheet = div()
                .id("confirm-close-sheet")
                .flex()
                .flex_col()
                .gap(px(12.0))
                .w(px(420.0))
                .p(px(20.0))
                .bg(theme.surface)
                .border_1()
                .border_color(theme.border_strong)
                .rounded(px(10.0))
                .shadow_lg()
                .font_family(theme.ui_font_family)
                .track_focus(&self.modal_focus)
                .on_key_down(cx.listener(Self::on_modal_key_down))
                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                .child(
                    div()
                        .text_size(px(15.0))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text)
                        .child(SharedString::from(format!(
                            "Save changes to '{}'?",
                            state.title
                        ))),
                )
                .child(
                    div()
                        .text_size(px(13.0))
                        .text_color(theme.text_secondary)
                        .child("Your unsaved changes will be lost if you don't save them."),
                )
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .pt(px(6.0))
                        .child(
                            div()
                                .id("confirm-close-discard")
                                .flex()
                                .items_center()
                                .h(px(30.0))
                                .px(px(12.0))
                                .rounded(px(6.0))
                                .border_1()
                                .border_color(theme.danger_line)
                                .bg(theme.danger_soft)
                                .text_size(px(12.5))
                                .font_weight(FontWeight::MEDIUM)
                                .text_color(theme.danger)
                                .child("Don't Save")
                                .on_click(cx.listener(|this, _, window, cx| {
                                    cx.stop_propagation();
                                    this.confirm_close_discard(window, cx);
                                })),
                        )
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .gap(px(8.0))
                                .child(
                                    div()
                                        .id("confirm-close-cancel")
                                        .flex()
                                        .items_center()
                                        .h(px(30.0))
                                        .px(px(12.0))
                                        .rounded(px(6.0))
                                        .border_1()
                                        .border_color(theme.border_strong)
                                        .text_size(px(12.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.text)
                                        .child("Cancel")
                                        .on_click(cx.listener(|this, _, window, cx| {
                                            cx.stop_propagation();
                                            this.confirm_close_cancel(window, cx);
                                        })),
                                )
                                .child(
                                    div()
                                        .id("confirm-close-save")
                                        .flex()
                                        .items_center()
                                        .h(px(30.0))
                                        .px(px(14.0))
                                        .rounded(px(6.0))
                                        .bg(theme.accent)
                                        .text_size(px(12.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.accent_ink)
                                        .child("Save")
                                        .on_click(cx.listener(|this, _, window, cx| {
                                            cx.stop_propagation();
                                            this.confirm_close_save(window, cx);
                                        })),
                                ),
                        ),
                );
            return Some(
                div()
                    .id("confirm-close-scrim")
                    .absolute()
                    .inset_0()
                    .flex()
                    .flex_col()
                    .items_center()
                    .pt(px(MODAL_TOP))
                    .bg(theme.scrim)
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, window, cx| {
                            this.confirm_close_cancel(window, cx);
                        }),
                    )
                    .child(sheet)
                    .into_any_element(),
            );
        }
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
            ModalOverlay::LinkPicker(state) => (
                PALETTE_W,
                "Link to note or paste URL\u{2026}",
                state.header(),
                state.query(),
                "\u{2191}\u{2193} navigate \u{00B7} \u{21A9} link \u{00B7} esc cancel",
            ),
            ModalOverlay::RenameNote(state) => (
                PALETTE_W,
                "New note name or path\u{2026}",
                format!(
                    "Rename {}",
                    state.old_rel.to_string_lossy().replace('\\', "/")
                ),
                state.query.as_str(),
                "\u{21A9} rename \u{00B7} esc cancel",
            ),
            ModalOverlay::ConfirmCloseTab(_) => unreachable!(),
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
            ModalOverlay::LinkPicker(state) => {
                let items = state.items();
                let (start, end) = visible_window(state.selected_index(), items.len());
                if items.is_empty() {
                    list = list.child(empty_modal_row(theme, "No matching notes"));
                } else {
                    for (idx, item) in items[start..end].iter().enumerate() {
                        let abs_idx = start + idx;
                        let selected = abs_idx == state.selected_index();
                        let row = match item {
                            LinkPickerItem::Url(url) => div()
                                .id(("link-picker-url", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .h(px(MODAL_ROW_H))
                                .px(px(14.0))
                                .mx(px(6.0))
                                .rounded(px(6.0))
                                .when(selected, |r| r.bg(theme.accent_soft))
                                .child(
                                    div()
                                        .text_size(px(13.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.accent)
                                        .child(SharedString::from(format!("Link to {url}"))),
                                ),
                            LinkPickerItem::Note(m) => div()
                                .id(("link-picker-note", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(MODAL_ROW_H))
                                .px(px(14.0))
                                .mx(px(6.0))
                                .rounded(px(6.0))
                                .when(selected, |r| r.bg(theme.accent_soft))
                                .child(div().text_size(px(13.5)).child(render_highlighted_chars(
                                    &m.entry.display,
                                    &m.indices,
                                    theme,
                                )))
                                .when(!m.entry.folder.is_empty(), |r| {
                                    r.child(
                                        div()
                                            .text_size(px(12.0))
                                            .text_color(theme.text_muted)
                                            .child(SharedString::from(m.entry.folder.clone())),
                                    )
                                }),
                            LinkPickerItem::Create {
                                raw_title,
                                rel_path,
                            } => div()
                                .id(("link-picker-create", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(MODAL_ROW_H))
                                .px(px(14.0))
                                .mx(px(6.0))
                                .rounded(px(6.0))
                                .when(selected, |r| r.bg(theme.accent_soft))
                                .child(
                                    div()
                                        .text_size(px(13.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.accent)
                                        .child(SharedString::from(format!(
                                            "Create note \"{raw_title}\""
                                        ))),
                                )
                                .child(
                                    div()
                                        .text_size(px(12.0))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(
                                            rel_path.to_string_lossy().into_owned(),
                                        )),
                                ),
                        };
                        list = list.child(row.on_click(cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            if let Some(ModalOverlay::LinkPicker(state)) = this.modal.as_mut() {
                                state.select(abs_idx);
                            }
                            this.confirm_modal(false, window, cx);
                        })));
                    }
                }
            }
            ModalOverlay::RenameNote(state) => {
                if let Some(err) = &state.error {
                    list = list.child(
                        div()
                            .flex()
                            .items_center()
                            .h(px(MODAL_ROW_H))
                            .px(px(16.0))
                            .text_size(px(12.5))
                            .text_color(theme.danger)
                            .child(SharedString::from(err.clone())),
                    );
                } else {
                    list = list.child(empty_modal_row(
                        theme,
                        "Enter a new filename or vault-relative path (.md)",
                    ));
                }
            }
            ModalOverlay::ConfirmCloseTab(_) => unreachable!(),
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
                .bg(theme.scrim)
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
                )
                .into_any_element(),
        )
    }
}

fn vault_relative_path(vault_root: &Path, file_path: &Path) -> Option<PathBuf> {
    if let Some(rel) = relative_session_path(vault_root, file_path) {
        return Some(PathBuf::from(rel));
    }
    let canonical_file = fs::canonicalize(file_path).ok()?;
    if let Some(rel) = relative_session_path(vault_root, &canonical_file) {
        return Some(PathBuf::from(rel));
    }
    let canonical_root = fs::canonicalize(vault_root).ok()?;
    relative_session_path(&canonical_root, &canonical_file).map(PathBuf::from)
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
        let main_area = if self.agenda_open {
            let strip = self.render_tab_strip(0, true, cx);
            div()
                .flex()
                .flex_col()
                .flex_1()
                .min_w_0()
                .h_full()
                .child(strip)
                .child(self.render_agenda_view(cx))
        } else {
            let pane_count = self.workspace.panes().len();
            let mut panes = div().flex().flex_row().flex_1().min_w_0().h_full();
            for pane in 0..pane_count {
                let strip = self.render_tab_strip(pane, pane + 1 == pane_count, cx);
                let preview_banner_and_editor = self
                    .version_preview
                    .as_ref()
                    .filter(|preview| {
                        pane == focused
                            && self.workspace.panes()[pane]
                                .active_tab()
                                .is_some_and(|tab| tab.editor == preview.target_editor)
                    })
                    .map(|preview| {
                        (
                            self.render_preview_banner(preview, cx),
                            preview.preview_editor.clone(),
                        )
                    });
                let mut content = div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_h_0()
                    .w_full()
                    .bg(theme.bg)
                    .when(pane != focused, |content| {
                        content.opacity(INACTIVE_PANE_OPACITY)
                    });
                if let Some((banner, preview_editor)) = preview_banner_and_editor {
                    content = content
                        .child(banner)
                        .child(div().flex_1().min_h_0().w_full().child(preview_editor));
                } else if let Some(tab) = self.workspace.panes()[pane].active_tab() {
                    content =
                        content.child(div().flex_1().min_h_0().w_full().child(tab.editor.clone()));
                }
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
            panes
        };
        let mut body = div().flex().flex_row().flex_1().w_full().min_h_0();
        if self.sidebar_open {
            body = body.child(self.render_file_tree_sidebar(window, cx));
        }
        body = body.child(main_area);
        if self.backlinks_open {
            body = body.child(self.render_backlinks_panel(cx));
        }
        if self.versions_panel_open {
            body = body.child(self.render_versions_panel(cx));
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
            .on_mouse_move(cx.listener(|this, event: &MouseMoveEvent, _, cx| {
                if this.sidebar_resizing {
                    this.sidebar_width = clamp_sidebar_width(f32::from(event.position.x));
                    cx.notify();
                }
            }))
            .on_mouse_up(
                MouseButton::Left,
                cx.listener(|this, _: &MouseUpEvent, _, cx| {
                    if this.sidebar_resizing {
                        this.sidebar_resizing = false;
                        this.save_session(cx);
                        cx.notify();
                    }
                }),
            )
            .on_action(cx.listener(Self::on_split_right))
            .on_action(cx.listener(Self::on_close_active_tab))
            .on_action(cx.listener(Self::on_new_note))
            .on_action(cx.listener(Self::on_toggle_sidebar))
            .on_action(cx.listener(Self::on_reveal_current_note))
            .on_action(cx.listener(Self::on_toggle_theme))
            .on_action(cx.listener(Self::on_open_file_finder))
            .on_action(cx.listener(Self::on_open_command_palette))
            .on_action(cx.listener(Self::on_open_full_text_search))
            .on_action(cx.listener(Self::on_open_link_picker))
            .on_action(cx.listener(Self::on_rename_note))
            .on_action(cx.listener(Self::on_toggle_versions_panel))
            .on_action(cx.listener(Self::on_toggle_agenda))
            .on_action(cx.listener(Self::on_toggle_backlinks))
            .child(body)
            .child(self.render_status_bar(cx))
            .when_some(self.toast_message.clone(), |root, toast| {
                root.child(
                    div()
                        .id("workspace-toast")
                        .absolute()
                        .bottom(px(STATUSBAR_H + 12.0))
                        .left_0()
                        .right_0()
                        .flex()
                        .justify_center()
                        .child(
                            div()
                                .flex()
                                .items_center()
                                .h(px(TOAST_H))
                                .px(px(16.0))
                                .rounded(px(8.0))
                                .bg(theme.surface)
                                .border_1()
                                .border_color(theme.border_strong)
                                .shadow_lg()
                                .font_family(theme.ui_font_family)
                                .text_size(px(13.0))
                                .text_color(theme.text)
                                .child(SharedString::from(toast)),
                        ),
                )
            })
            .children(self.render_modal(now, cx))
    }
}
