use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::time::{Duration, Instant};

use anthology_git::{DEFAULT_HEAD_HISTORY_LIMIT, VersionSource};
use anthology_vault::agenda::{Priority, SectionKind};
use anthology_vault::agenda_index::{Action as AgendaAction, TaskDate, VaultPath};
use anthology_vault::dates::MONTHS;
use anthology_vault::disk_guard::{self, read_guarded};
use anthology_vault::registry::store::VaultId;
use anthology_vault::watcher::{Kind, WatchBatch, WatchEvent, WatchMessage, Watcher};
use anthology_vault::writeback::{
    Request as WriteBackRequest, Verdict, apply_to_disk, body_of, run as run_writeback, stored_at,
};
use anthology_vim::{CommandName, Location, NoteId, import_vimrc};
use gpui::{
    Animation, AnimationExt, App, ClipboardItem, Context, Entity, FocusHandle, Focusable, Font,
    FontFeatures, FontWeight, HighlightStyle, IntoElement, KeyBinding, KeyDownEvent, Menu,
    MenuItem, MouseButton, MouseMoveEvent, MouseUpEvent, OsAction, ScrollHandle, ScrollWheelEvent,
    SharedString, StyledText, Subscription, Task, UnderlineStyle, Window, WindowControlArea,
    actions, div, ease_out_quint, font, prelude::*, px,
};
use jiff::civil::Date;

use crate::a11y::{
    LABEL_AGENDA_CHECKBOX, LABEL_AGENDA_REPEAT, LABEL_CLOSE_DIRTY_TAB, LABEL_CLOSE_TAB,
    LABEL_DISMISS_NOTICE, LABEL_HIDE_SIDEBAR, LABEL_READ_ONLY_NON_UTF8, LABEL_SHOW_SIDEBAR,
    LABEL_TAB_DOWNLOADING, LABEL_TOGGLE_AGENDA, LABEL_TOGGLE_BACKLINKS, LABEL_TOGGLE_VERSIONS,
    a11y_tooltip, agenda_ignored_token_label, agenda_section_flagged_label, prefers_reduced_motion,
};
use crate::agenda_view::{AgendaNavItem, AgendaState, section_title};
use crate::backlinks::{BacklinksPanelState, VaultBacklinksIndex};
use crate::caret_blink::CaretBlink;
use crate::clock::local_now;
use crate::command_registry::{CommandAction, CommandRegistry};
use crate::editor_state::EditorState;
use crate::editor_view::{
    Copy, Cut, EditorEvent, EditorView, Paste, Quit, Redo, Save, SelectAll, ToggleSourceMode, Undo,
};
use crate::file_tree::{
    FileTreeRow, FileTreeState, SIDEBAR_W_DEFAULT, TREE_HOVER_EXPAND_MS, TREE_ICON, TREE_INDENT,
    TREE_ROW_H, clamp_sidebar_width, create_folder_in_vault, duplicate_file_in_vault,
    move_to_trash, move_to_trash_in, sanitize_entry_name,
};
use crate::full_text_search::{FullTextSearchState, VaultSearchIndex};
use crate::fuzzy_finder::collect_vault_notes;
use crate::icons::Icon;
use crate::integrity::{
    BANNER_H, DEFAULT_AUTOSAVE_DELAY, DELETED_CLOSE, DownloadState, IndexingProgress,
    TAB_DOWNLOAD_RING, evicted_banner_text, reveal_in_finder,
};
use crate::line_input::{LineEditOutcome, LineInput};
use crate::links_ui::{
    LinkDestination, LinkPickerContext, LinkPickerItem, LinkPickerState, RenameError,
    RenameModalState, RenameOutcome, create_note_in_folder, find_external_url_at_caret,
    find_link_at_caret, format_note_link, format_url_link, is_external_url,
    rename_folder_in_vault_to_rel, rename_non_markdown_file_in_vault_to_rel, rename_note_in_vault,
    rename_note_in_vault_to_rel, resolve_ex_edit_path, undo_rename_in_vault,
};
use crate::note_views::NoteView;
use crate::pill::{PillState, date_label};
use crate::quick_open::{QuickOpenMode, QuickOpenState};
use crate::session::{
    Session, SessionPane, SessionTab, SessionWindowBounds, relative_session_path, resolve_session,
};
use crate::settings::{AppSettings, LineNumbersMode, ThemePreference, default_settings_path};
use crate::theme::EditorTheme;
use crate::ui_chrome::{render_keybind_footer, render_keycap};
use crate::vault::VaultSource;
use crate::vault_picker::{
    VaultRegistryController, create_new_note_in_dir, format_with_commas, shorten_home_path,
};
use crate::vault_picker_window::{VaultPickerWindow, default_registry_controller};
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
        NewNote,
        NewFolder,
        DeleteEntry,
        RevealInFinder,
        DuplicateNote,
        CopyRelativePath,
        CopyLink,
        CloseActiveTab,
        ReopenClosedTab,
        NextTab,
        PrevTab,
        SwitchToTab1,
        SwitchToTab2,
        SwitchToTab3,
        SwitchToTab4,
        SwitchToTab5,
        SwitchToTab6,
        SwitchToTab7,
        SwitchToTab8,
        SwitchToTab9,
        OpenSettings,
        AboutAnthology,
        HideApp,
        MinimizeWindow,
        ToggleFullScreen,
        ZoomIn,
        ZoomOut,
        ResetZoom,
        OpenFileFinder,
        OpenCommandPalette,
        OpenFullTextSearch,
        OpenVaultPicker,
        OpenLinkPicker,
        RenameNote,
        ToggleSidebar,
        RevealCurrentNote,
        ToggleTheme,
        ToggleVersionsPanel,
        ToggleAgenda,
        ToggleBacklinks,
        ToggleOutline,
    ]
);

pub const TITLEBAR_H: f32 = 40.0;
pub const TAB_H: f32 = 28.0;
pub const PANE_TAB_H: f32 = 24.0;
pub const STATUSBAR_H: f32 = 26.0;
pub const TRAFFIC_LIGHTS_W: f32 = 86.0;
pub const TITLEBAR_ICON_BTN_W: f32 = 28.0;
pub const TITLEBAR_SIDEBAR_BTN_MR: f32 = 4.0;
pub const TITLEBAR_PR: f32 = 8.0;
pub const TITLEBAR_RIGHT_ICON_GAP: f32 = 2.0;
pub const TITLEBAR_SPLIT_TAB_PAD: f32 = 6.0;
pub const TITLEBAR_LEFT_CHROME_W: f32 =
    TRAFFIC_LIGHTS_W + TITLEBAR_ICON_BTN_W + TITLEBAR_SIDEBAR_BTN_MR;
pub const TITLEBAR_RIGHT_CHROME_W: f32 =
    TITLEBAR_ICON_BTN_W * 3.0 + TITLEBAR_RIGHT_ICON_GAP * 2.0 + TITLEBAR_PR;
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
pub const SOURCE_MODE: &str = "Source";
pub const UNSAVED_DOT: &str = "\u{25CF}";
pub const CLOSE_CROSS: &str = "\u{00D7}";
pub const UNSAVED_CLOSE_VIM: &str = "Unsaved changes (use :w to save or :q! to discard)";
pub const UNSAVED_CLOSE: &str = "Unsaved changes. Save with \u{2318}S";
pub const CONFLICTED_CLOSE: &str = "Cannot close: unresolved conflict banner";

pub const MAX_CLOSED_TABS: usize = 20;

pub fn bind_workspace_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new("cmd-\\", SplitRight, None),
        KeyBinding::new("cmd-n", NewNote, None),
        KeyBinding::new("cmd-shift-n", NewFolder, None),
        KeyBinding::new("cmd-w", CloseActiveTab, None),
        KeyBinding::new("cmd-shift-t", ReopenClosedTab, None),
        KeyBinding::new("ctrl-tab", NextTab, None),
        KeyBinding::new("cmd-shift-]", NextTab, None),
        KeyBinding::new("ctrl-shift-tab", PrevTab, None),
        KeyBinding::new("cmd-shift-[", PrevTab, None),
        KeyBinding::new("cmd-1", SwitchToTab1, None),
        KeyBinding::new("cmd-2", SwitchToTab2, None),
        KeyBinding::new("cmd-3", SwitchToTab3, None),
        KeyBinding::new("cmd-4", SwitchToTab4, None),
        KeyBinding::new("cmd-5", SwitchToTab5, None),
        KeyBinding::new("cmd-6", SwitchToTab6, None),
        KeyBinding::new("cmd-7", SwitchToTab7, None),
        KeyBinding::new("cmd-8", SwitchToTab8, None),
        KeyBinding::new("cmd-9", SwitchToTab9, None),
        KeyBinding::new("cmd-,", OpenSettings, None),
        KeyBinding::new("cmd-h", HideApp, None),
        KeyBinding::new("cmd-m", MinimizeWindow, None),
        KeyBinding::new("ctrl-cmd-f", ToggleFullScreen, None),
        KeyBinding::new("cmd-=", ZoomIn, None),
        KeyBinding::new("cmd-+", ZoomIn, None),
        KeyBinding::new("cmd--", ZoomOut, None),
        KeyBinding::new("cmd-0", ResetZoom, None),
        KeyBinding::new("ctrl-cmd-s", ToggleSidebar, None),
        KeyBinding::new("cmd-p", OpenFileFinder, None),
        KeyBinding::new("cmd-o", OpenFileFinder, None),
        KeyBinding::new("cmd-shift-p", OpenCommandPalette, None),
        KeyBinding::new("cmd-shift-f", OpenFullTextSearch, None),
        KeyBinding::new("cmd-shift-o", OpenVaultPicker, None),
        KeyBinding::new("cmd-k", OpenLinkPicker, None),
        KeyBinding::new("f2", RenameNote, None),
        KeyBinding::new("cmd-alt-h", ToggleVersionsPanel, None),
        KeyBinding::new("cmd-j", ToggleAgenda, None),
        KeyBinding::new("cmd-shift-a", ToggleAgenda, None),
        KeyBinding::new("cmd-alt-b", ToggleBacklinks, None),
        KeyBinding::new("cmd-alt-o", ToggleOutline, None),
    ]);
}

pub fn register_app_menus(cx: &mut App) {
    cx.set_menus(vec![
        Menu {
            name: "Anthology".into(),
            items: vec![
                MenuItem::action("About Anthology", AboutAnthology),
                MenuItem::separator(),
                MenuItem::action("Settings\u{2026}", OpenSettings),
                MenuItem::separator(),
                MenuItem::action("Hide Anthology", HideApp),
                MenuItem::action("Quit Anthology", Quit),
            ],
        },
        Menu {
            name: "File".into(),
            items: vec![
                MenuItem::action("New Note", NewNote),
                MenuItem::action("New Folder", NewFolder),
                MenuItem::action("Open Vault\u{2026}", OpenVaultPicker),
                MenuItem::separator(),
                MenuItem::action("Save", Save),
                MenuItem::action("Reveal in Finder", RevealInFinder),
                MenuItem::action("Move to Trash\u{2026}", DeleteEntry),
                MenuItem::separator(),
                MenuItem::action("Close Tab", CloseActiveTab),
                MenuItem::action("Reopen Closed Tab", ReopenClosedTab),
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
                MenuItem::separator(),
                MenuItem::action("Find in Vault", OpenFullTextSearch),
            ],
        },
        Menu {
            name: "View".into(),
            items: vec![
                MenuItem::action("Zoom In", ZoomIn),
                MenuItem::action("Zoom Out", ZoomOut),
                MenuItem::action("Reset Zoom", ResetZoom),
                MenuItem::separator(),
                MenuItem::action("Toggle Sidebar", ToggleSidebar),
                MenuItem::action("Toggle Agenda", ToggleAgenda),
                MenuItem::action("Toggle Backlinks", ToggleBacklinks),
                MenuItem::action("Toggle Document Outline", ToggleOutline),
                MenuItem::action("Toggle Versions", ToggleVersionsPanel),
                MenuItem::action("Toggle Source Mode", ToggleSourceMode),
                MenuItem::separator(),
                MenuItem::action("Command Palette", OpenCommandPalette),
                MenuItem::action("Enter Full Screen", ToggleFullScreen),
            ],
        },
        Menu {
            name: "Window".into(),
            items: vec![
                MenuItem::action("Minimize", MinimizeWindow),
                MenuItem::separator(),
                MenuItem::action("Next Tab", NextTab),
                MenuItem::action("Previous Tab", PrevTab),
                MenuItem::separator(),
                MenuItem::action("Split Right", SplitRight),
            ],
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

pub fn format_word_count(words: usize) -> String {
    if words == 1 {
        "1 word".to_owned()
    } else {
        format!("{words} words")
    }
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

#[allow(clippy::too_many_arguments)]
pub fn status_fields_full(
    vault_name: Option<&str>,
    snapshot_label: &str,
    line: usize,
    column: usize,
    word_count: usize,
    source_mode: bool,
    search_match_count: Option<(usize, usize)>,
    message: &str,
) -> Vec<String> {
    let mut fields: Vec<String> = vault_name.map(str::to_owned).into_iter().collect();
    fields.push(snapshot_label.to_owned());
    fields.push(format!("Ln {line}, Col {column}"));
    fields.push(format_word_count(word_count));
    if let Some((cur, total)) = search_match_count {
        fields.push(format!("{cur}/{total}"));
    }
    fields.push(if source_mode {
        SOURCE_MODE.to_owned()
    } else {
        LIVE_PREVIEW.to_owned()
    });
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

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct SplitTitlebarGeometry {
    pub left_spacer_w: f32,
    pub right_spacer_w: f32,
    pub first_pane_pl: f32,
    pub last_pane_pr: f32,
}

pub fn split_titlebar_geometry(
    sidebar_open: bool,
    sidebar_width: f32,
    right_panel_open: bool,
) -> SplitTitlebarGeometry {
    let left_spacer_w = if sidebar_open { sidebar_width } else { 0.0 };
    let right_spacer_w = if right_panel_open { SIDE_PANEL_W } else { 0.0 };
    let first_pane_pl = (TITLEBAR_LEFT_CHROME_W - left_spacer_w).max(TITLEBAR_SPLIT_TAB_PAD);
    let last_pane_pr = (TITLEBAR_RIGHT_CHROME_W - right_spacer_w).max(TITLEBAR_SPLIT_TAB_PAD);
    SplitTitlebarGeometry {
        left_spacer_w,
        right_spacer_w,
        first_pane_pl,
        last_pane_pr,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActiveModal {
    QuickOpen,
    FullTextSearch,
    LinkPicker,
    RenameNote,
    ConfirmCloseTab,
    ConfirmTrash,
    Settings,
    About,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfirmCloseState {
    pub pane: usize,
    pub index: usize,
    pub title: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ToastKind {
    Info,
    Success,
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfirmTrashState {
    pub rel_path: PathBuf,
    pub name: String,
    pub is_folder: bool,
}

#[derive(Debug, Clone)]
enum ContextMenuAction {
    OpenFile(PathBuf, bool),
    NewNoteInFolder(PathBuf),
    NewFolderInFolder(PathBuf),
    RenameTreeEntry(PathBuf),
    DuplicateFile(PathBuf),
    RevealInFinder(PathBuf),
    CopyRelativePath(PathBuf),
    CopyLink(PathBuf),
    TrashEntry(PathBuf, bool),
    CloseTab(usize, usize),
    CloseOtherTabs(usize, usize),
    CloseAllTabs(usize),
    SplitRightTab(usize, usize),
}

#[derive(Debug, Clone)]
enum ContextMenuItem {
    Action {
        label: &'static str,
        shortcut: Option<&'static str>,
        destructive: bool,
        action: ContextMenuAction,
    },
    Separator,
}

#[derive(Debug, Clone)]
struct ContextMenuState {
    position: gpui::Point<gpui::Pixels>,
    items: Vec<ContextMenuItem>,
}

#[derive(Debug, Clone)]
struct DraggedNote {
    rel_path: PathBuf,
    label: String,
    is_folder: bool,
    is_markdown: bool,
}

struct DraggedNoteGhost {
    label: String,
    is_folder: bool,
    target_folder: Option<String>,
    theme: EditorTheme,
}

impl Render for DraggedNoteGhost {
    fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
        let subtitle = match self.target_folder.as_deref() {
            Some(folder) if !folder.is_empty() => format!("Move to {folder}"),
            _ if self.is_folder => "Move folder".to_owned(),
            _ => "Move file".to_owned(),
        };
        div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(6.0))
            .px(px(10.0))
            .py(px(5.0))
            .rounded(px(7.0))
            .bg(self.theme.surface)
            .shadow(self.theme.popover_shadows())
            .font_family(self.theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                (if self.is_folder {
                    Icon::Folder
                } else {
                    Icon::FileText
                })
                .render(13.0, self.theme.accent),
            )
            .child(
                div()
                    .font_weight(FontWeight::MEDIUM)
                    .text_color(self.theme.text)
                    .child(SharedString::from(self.label.clone())),
            )
            .child(
                div()
                    .pl(px(4.0))
                    .text_size(px(11.5))
                    .text_color(self.theme.text_muted)
                    .child(SharedString::from(subtitle)),
            )
    }
}

#[derive(Clone)]
struct DraggedTab {
    pane: usize,
    editor: Entity<EditorView>,
    title: String,
}

struct DraggedTabGhost {
    title: String,
    theme: EditorTheme,
}

impl Render for DraggedTabGhost {
    fn render(&mut self, _: &mut Window, _: &mut Context<Self>) -> impl IntoElement {
        div()
            .flex()
            .flex_row()
            .items_center()
            .px(px(10.0))
            .py(px(5.0))
            .rounded(px(6.0))
            .bg(self.theme.surface)
            .border_1()
            .border_color(self.theme.border)
            .shadow(self.theme.popover_shadows())
            .font_family(self.theme.ui_font_family)
            .text_size(px(12.5))
            .font_weight(FontWeight::MEDIUM)
            .text_color(self.theme.text)
            .child(SharedString::from(self.title.clone()))
    }
}

enum ModalOverlay {
    QuickOpen(QuickOpenState),
    FullTextSearch(FullTextSearchState),
    LinkPicker(LinkPickerState),
    RenameNote(RenameModalState),
    ConfirmCloseTab(ConfirmCloseState),
    ConfirmTrash(ConfirmTrashState),
    Settings,
    About,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ModalReturnFocus {
    Editor,
    FileTree,
    Backlinks,
    Versions,
    Agenda,
}

#[derive(Default)]
struct SessionSaveQueue {
    pending: Option<(PathBuf, Session)>,
    running: bool,
}

#[derive(Default)]
struct SessionSaveCoordinator {
    write_lock: std::sync::Mutex<()>,
    queue: std::sync::Mutex<SessionSaveQueue>,
}

enum SearchIndexOp {
    Upsert {
        rel: PathBuf,
        bytes: Vec<u8>,
        disk_hash: anthology_vault::disk_guard::DiskHash,
    },
    Remove {
        rel: PathBuf,
    },
    Rebuild {
        root: PathBuf,
    },
}

pub struct WorkspaceView {
    vault: Option<Box<dyn VaultSource>>,
    vault_id: Option<VaultId>,
    vault_note_count: usize,
    vault_registry: Option<VaultRegistryController>,
    workspace: Workspace<Tab>,
    notice: Option<String>,
    theme: EditorTheme,
    theme_override: Option<bool>,
    settings: AppSettings,
    settings_path: Option<PathBuf>,
    window_bounds: Option<SessionWindowBounds>,
    _appearance_sub: Subscription,
    _bounds_sub: Subscription,
    closed_tabs: Vec<PathBuf>,
    context_menu: Option<ContextMenuState>,
    context_menu_focus: FocusHandle,
    trash_dir_override: Option<PathBuf>,
    focus_handle: FocusHandle,
    modal_focus: FocusHandle,
    modal: Option<ModalOverlay>,
    modal_input: LineInput,
    modal_return_focus: Option<ModalReturnFocus>,
    modal_scroll_accum: f32,
    modal_open_id: u64,
    modal_blink: CaretBlink,
    modal_blink_task: Option<Task<()>>,
    reduced_motion: bool,
    registry: CommandRegistry,
    search_index: Option<std::sync::Arc<std::sync::Mutex<VaultSearchIndex>>>,
    search_index_task: Option<Task<()>>,
    pending_search_ops: Vec<SearchIndexOp>,
    session_path: Option<PathBuf>,
    session_save: std::sync::Arc<SessionSaveCoordinator>,
    snapshots: Option<std::sync::Arc<std::sync::Mutex<SnapshotService>>>,
    snapshot_task: Option<Task<()>>,
    pending_snapshot_dirty: Vec<String>,
    cached_snapshot_branch: Option<String>,
    cached_last_snapshot_at: Option<i64>,
    sidebar_open: bool,
    sidebar_width: f32,
    sidebar_resizing: bool,
    sidebar_resize_offset: f32,
    file_tree: FileTreeState,
    file_tree_focus: FocusHandle,
    file_tree_scroll: ScrollHandle,
    tab_scrolls: Vec<ScrollHandle>,
    tree_drag_source: Option<PathBuf>,
    tree_drag_ghost: Option<Entity<DraggedNoteGhost>>,
    tree_hover_expand_folder: Option<PathBuf>,
    tree_hover_expand_task: Option<Task<()>>,
    versions_panel_open: bool,
    versions_panel: VersionsPanelState,
    versions_panel_focus: FocusHandle,
    versions_scroll: ScrollHandle,
    version_preview: Option<VersionPreview>,
    idle_snapshot_delay: Duration,
    idle_snapshot_task: Option<Task<()>>,
    _window_activation_sub: Subscription,
    today_override: Option<Date>,
    agenda_open: bool,
    agenda_focus: FocusHandle,
    agenda_scroll: ScrollHandle,
    agenda_state: Option<AgendaState>,
    backlinks_open: bool,
    backlinks_focus: FocusHandle,
    backlinks_scroll: ScrollHandle,
    backlinks_index: Option<VaultBacklinksIndex>,
    backlinks_build_task: Option<Task<()>>,
    backlinks_state: BacklinksPanelState,
    toast_message: Option<String>,
    toast_kind: ToastKind,
    toast_task: Option<Task<()>>,
    recent_commands: Vec<CommandName>,
    pending_rename_undo: Option<RenameOutcome>,
    note_ids: HashMap<PathBuf, NoteId>,
    note_paths: HashMap<NoteId, PathBuf>,
    next_note_id: u64,
    panel_ctrl_w_pending: bool,
    last_external_url: Option<String>,
    suppress_external_open: bool,
    autosave_delay: Duration,
    watcher: Option<Watcher>,
    watcher_task: Option<Task<()>>,
    evicted_files_count: usize,
    evicted_notice_dismissed: bool,
    indexing_progress: Option<IndexingProgress>,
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
        let bounds_sub = cx.observe_window_bounds(window, |view, window, cx| {
            view.capture_window_bounds(window, cx);
        });
        let settings = AppSettings::default();
        let initial_theme = Self::theme_for_settings(&settings, window.appearance());
        let initial_window_bounds = Self::read_window_bounds(window);
        let vault_note_count = vault.as_deref().map_or(0, |v| collect_vault_notes(v).len());
        let reduced_motion = prefers_reduced_motion();
        let now = Instant::now();
        let mut modal_blink = CaretBlink::new(now);
        modal_blink.set_reduced_motion(reduced_motion, now);
        let mut view = Self {
            vault,
            vault_id: None,
            vault_note_count,
            vault_registry: None,
            workspace: Workspace::new(),
            notice,
            theme: initial_theme,
            theme_override: None,
            settings,
            settings_path: None,
            window_bounds: initial_window_bounds,
            _appearance_sub: appearance_sub,
            _bounds_sub: bounds_sub,
            closed_tabs: Vec::new(),
            context_menu: None,
            context_menu_focus: cx.focus_handle(),
            trash_dir_override: None,
            focus_handle: cx.focus_handle(),
            modal_focus: cx.focus_handle(),
            modal: None,
            modal_input: LineInput::default(),
            modal_return_focus: None,
            modal_scroll_accum: 0.0,
            modal_open_id: 0,
            modal_blink,
            modal_blink_task: None,
            reduced_motion,
            registry: CommandRegistry::new(),
            search_index: None,
            search_index_task: None,
            pending_search_ops: Vec::new(),
            session_path: None,
            session_save: std::sync::Arc::new(SessionSaveCoordinator::default()),
            snapshots: None,
            snapshot_task: None,
            pending_snapshot_dirty: Vec::new(),
            cached_snapshot_branch: None,
            cached_last_snapshot_at: None,
            sidebar_open: false,
            sidebar_width: SIDEBAR_W_DEFAULT,
            sidebar_resizing: false,
            sidebar_resize_offset: 0.0,
            file_tree: FileTreeState::new(),
            file_tree_focus: cx.focus_handle(),
            file_tree_scroll: ScrollHandle::new(),
            tab_scrolls: vec![ScrollHandle::new()],
            tree_drag_source: None,
            tree_drag_ghost: None,
            tree_hover_expand_folder: None,
            tree_hover_expand_task: None,
            versions_panel_open: false,
            versions_panel: VersionsPanelState::new(),
            versions_panel_focus: cx.focus_handle(),
            versions_scroll: ScrollHandle::new(),
            version_preview: None,
            idle_snapshot_delay: IDLE_SNAPSHOT_DELAY,
            idle_snapshot_task: None,
            _window_activation_sub: window_activation_sub,
            today_override: None,
            agenda_open: false,
            agenda_focus: cx.focus_handle(),
            agenda_scroll: ScrollHandle::new(),
            agenda_state: None,
            backlinks_open: false,
            backlinks_focus: cx.focus_handle(),
            backlinks_scroll: ScrollHandle::new(),
            backlinks_index: None,
            backlinks_build_task: None,
            backlinks_state: BacklinksPanelState::new(),
            toast_message: None,
            toast_kind: ToastKind::Success,
            toast_task: None,
            recent_commands: Vec::new(),
            pending_rename_undo: None,
            note_ids: HashMap::new(),
            note_paths: HashMap::new(),
            next_note_id: 1,
            panel_ctrl_w_pending: false,
            last_external_url: None,
            suppress_external_open: false,
            autosave_delay: DEFAULT_AUTOSAVE_DELAY,
            watcher: None,
            watcher_task: None,
            evicted_files_count: 0,
            evicted_notice_dismissed: false,
            indexing_progress: None,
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

    pub fn settings(&self) -> &AppSettings {
        &self.settings
    }

    pub fn set_settings_path(&mut self, path: Option<PathBuf>) {
        self.settings_path = path;
    }

    pub fn set_trash_dir_override(&mut self, dir: Option<PathBuf>) {
        self.trash_dir_override = dir;
    }

    pub fn load_default_settings(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if let Some(path) = default_settings_path() {
            self.load_settings_from(&path, window, cx);
        }
    }

    pub fn load_settings_from(&mut self, path: &Path, window: &mut Window, cx: &mut Context<Self>) {
        self.settings_path = Some(path.to_path_buf());
        let loaded = AppSettings::load(path);
        self.apply_settings(loaded, false, window, cx);
    }

    fn theme_for_settings(
        settings: &AppSettings,
        appearance: gpui::WindowAppearance,
    ) -> EditorTheme {
        let base = match settings.theme {
            ThemePreference::System => EditorTheme::for_appearance(appearance),
            ThemePreference::Light => EditorTheme::light(),
            ThemePreference::Dark => EditorTheme::dark(),
        };
        base.with_body_font_size(settings.body_font_size)
    }

    fn persist_settings(&self) {
        if let Some(path) = self.settings_path.as_ref() {
            let _ = self.settings.save(path);
        }
    }

    pub fn apply_settings(
        &mut self,
        settings: AppSettings,
        persist: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.settings = settings;
        self.theme_override = match self.settings.theme {
            ThemePreference::System => None,
            ThemePreference::Light => Some(false),
            ThemePreference::Dark => Some(true),
        };
        let theme = Self::theme_for_settings(&self.settings, window.appearance());
        self.apply_theme(theme, cx);
        let vim_enabled = self.settings.vim_enabled;
        let line_numbers = self.settings.line_numbers;
        let show_outline = self.settings.show_outline;
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                tab.editor.update(cx, |ed, cx| {
                    ed.set_vim_enabled(vim_enabled, cx);
                    ed.set_line_numbers(line_numbers, cx);
                    ed.set_outline_enabled(show_outline, cx);
                });
            }
        }
        if persist {
            self.persist_settings();
        }
        cx.notify();
    }

    pub fn set_theme_preference(
        &mut self,
        pref: ThemePreference,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let mut next = self.settings.clone();
        next.theme = pref;
        self.apply_settings(next, true, window, cx);
    }

    pub fn set_global_vim_enabled(
        &mut self,
        enabled: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let mut next = self.settings.clone();
        next.vim_enabled = enabled;
        self.apply_settings(next, true, window, cx);
    }

    pub fn toggle_global_vim(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let next_enabled = !self.settings.vim_enabled;
        self.set_global_vim_enabled(next_enabled, window, cx);
    }

    pub fn set_line_numbers_mode(
        &mut self,
        mode: LineNumbersMode,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let mut next = self.settings.clone();
        next.line_numbers = mode;
        self.apply_settings(next, true, window, cx);
    }

    pub fn show_outline(&self) -> bool {
        self.settings.show_outline
    }

    pub fn toggle_outline(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let mut next = self.settings.clone();
        next.show_outline = !next.show_outline;
        self.apply_settings(next, true, window, cx);
    }

    pub fn zoom_in(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let mut next = self.settings.clone();
        if !next.zoom_in() {
            return false;
        }
        self.apply_settings(next, true, window, cx);
        true
    }

    pub fn zoom_out(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let mut next = self.settings.clone();
        if !next.zoom_out() {
            return false;
        }
        self.apply_settings(next, true, window, cx);
        true
    }

    pub fn reset_zoom(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let mut next = self.settings.clone();
        if !next.reset_zoom() {
            return false;
        }
        self.apply_settings(next, true, window, cx);
        true
    }

    pub fn toggle_theme(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let next_pref = if self.theme.is_dark {
            ThemePreference::Light
        } else {
            ThemePreference::Dark
        };
        self.set_theme_preference(next_pref, window, cx);
    }

    fn sync_system_appearance(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.theme_override.is_some() {
            return;
        }
        let theme = Self::theme_for_settings(&self.settings, window.appearance());
        self.apply_theme(theme, cx);
    }

    fn read_window_bounds(window: &Window) -> Option<SessionWindowBounds> {
        let bounds = window.bounds();
        let x = f32::from(bounds.origin.x).round() as i32;
        let y = f32::from(bounds.origin.y).round() as i32;
        let width = f32::from(bounds.size.width).round().max(0.0) as u32;
        let height = f32::from(bounds.size.height).round().max(0.0) as u32;
        SessionWindowBounds {
            x,
            y,
            width,
            height,
        }
        .validated()
    }

    fn capture_window_bounds(&mut self, window: &Window, cx: &mut Context<Self>) {
        if let Some(bounds) = Self::read_window_bounds(window)
            && self.window_bounds != Some(bounds)
        {
            self.window_bounds = Some(bounds);
            self.save_session(cx);
        }
    }

    pub fn set_window_bounds_for_test(&mut self, bounds: Option<SessionWindowBounds>) {
        self.window_bounds = bounds;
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

    pub fn has_context_menu(&self) -> bool {
        self.context_menu.is_some()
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

    fn sync_file_tree_to_active(&mut self, cx: &App) {
        if let Some(rel) = self.active_note_rel_path(cx) {
            self.file_tree.select_path(&rel);
        }
    }

    fn ensure_tab_scrolls(&mut self) {
        let needed = self.workspace.panes().len().max(1);
        while self.tab_scrolls.len() < needed {
            self.tab_scrolls.push(ScrollHandle::new());
        }
    }

    fn scroll_active_tab_into_view(&mut self, pane: usize) {
        self.ensure_tab_scrolls();
        if let Some(active) = self
            .workspace
            .panes()
            .get(pane)
            .and_then(|p| p.active_index())
            && let Some(handle) = self.tab_scrolls.get(pane)
        {
            handle.scroll_to_item(active);
        }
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
        self.agenda_open = false;
        self.refresh_vault_note_count();
        self.refresh_vault_file(&created.rel_path, cx);
        self.open_note_path(&created.rel_path, false, None, window, cx);
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            self.file_tree
                .reveal_path(&created.rel_path, self.vault.as_deref());
        }
        Some(created.rel_path)
    }

    pub fn new_folder_in_folder(
        &mut self,
        parent_rel: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<PathBuf> {
        let vault_root = self.vault.as_ref()?.root().to_path_buf();
        let created_rel = match create_folder_in_vault(&vault_root, parent_rel) {
            Ok(rel) => rel,
            Err(err) => {
                self.show_error_toast(format!("Failed to create folder: {err}"), window, cx);
                return None;
            }
        };
        if !self.sidebar_open {
            self.sidebar_open = true;
            self.save_session(cx);
        }
        self.file_tree.refresh(self.vault.as_deref());
        self.file_tree
            .reveal_path(&created_rel, self.vault.as_deref());
        self.file_tree.start_inline_rename_for_path(&created_rel);
        window.focus(&self.file_tree_focus);
        cx.notify();
        Some(created_rel)
    }

    pub fn create_new_folder(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<PathBuf> {
        let parent_rel = if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            self.file_tree.target_folder_for_new_note()
        } else {
            self.active_note_rel_path(cx)
                .and_then(|rel| rel.parent().map(Path::to_path_buf))
                .unwrap_or_default()
        };
        self.new_folder_in_folder(&parent_rel, window, cx)
    }

    pub fn confirm_trash_state(&self) -> Option<&ConfirmTrashState> {
        match self.modal.as_ref() {
            Some(ModalOverlay::ConfirmTrash(state)) => Some(state),
            _ => None,
        }
    }

    pub fn request_trash_entry(
        &mut self,
        rel_path: PathBuf,
        is_folder: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let name = rel_path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| rel_path.display().to_string());
        self.context_menu = None;
        self.capture_modal_return_focus(window);
        self.modal_input.clear();
        self.modal = Some(ModalOverlay::ConfirmTrash(ConfirmTrashState {
            rel_path,
            name,
            is_folder,
        }));
        window.focus(&self.modal_focus);
        cx.notify();
    }

    pub fn confirm_trash_cancel(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        if matches!(self.modal, Some(ModalOverlay::ConfirmTrash(_))) {
            self.modal = None;
            self.stop_modal_blink();
            self.restore_modal_return_focus(window, cx);
            cx.notify();
            true
        } else {
            false
        }
    }

    pub fn confirm_trash_execute(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<PathBuf, String> {
        let Some(ModalOverlay::ConfirmTrash(state)) = self.modal.take() else {
            return Err("no trash confirmation active".to_owned());
        };
        self.stop_modal_blink();
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            self.restore_modal_return_focus(window, cx);
            cx.notify();
            return Err("no vault open".to_owned());
        };
        let abs_path = vault_root.join(&state.rel_path);
        let trashed = match match self.trash_dir_override.as_deref() {
            Some(dir) => move_to_trash_in(&abs_path, dir),
            None => move_to_trash(&abs_path),
        } {
            Ok(path) => path,
            Err(err) => {
                self.restore_modal_return_focus(window, cx);
                cx.notify();
                return Err(err.to_string());
            }
        };

        let mut to_close: Vec<(usize, usize)> = Vec::new();
        for (pane_idx, pane) in self.workspace.panes().iter().enumerate() {
            for (tab_idx, tab) in pane.tabs().iter().enumerate() {
                if let Some(open_path) = tab
                    .editor
                    .read(cx)
                    .note()
                    .text()
                    .file_path()
                    .map(Path::to_path_buf)
                    && let Some(rel) = vault_relative_path(&vault_root, &open_path)
                    && (rel == state.rel_path
                        || (state.is_folder && rel.starts_with(&state.rel_path)))
                {
                    to_close.push((pane_idx, tab_idx));
                }
            }
        }
        for (pane_idx, tab_idx) in to_close.into_iter().rev() {
            let _ = self.workspace.close_tab(pane_idx, tab_idx);
        }
        self.version_preview = None;
        self.refresh_vault_note_count();
        self.file_tree.refresh(self.vault.as_deref());
        if let Some(vault) = self.vault.as_deref() {
            let today = self.current_today();
            if self.agenda_state.is_some() {
                self.agenda_state = Some(AgendaState::build_for_vault(vault, today));
            }
            if self.backlinks_index.is_some() {
                self.backlinks_index = Some(VaultBacklinksIndex::build_for_vault(vault));
            }
            if self.search_index.is_some() {
                self.pending_search_ops.clear();
                self.pending_search_ops.push(SearchIndexOp::Rebuild {
                    root: vault_root.clone(),
                });
                self.spawn_background_search_ops(cx);
            }
        }
        if self.versions_panel_open {
            self.refresh_versions_panel(cx);
        }
        self.refresh_backlinks_for_active(cx);
        self.save_session(cx);
        self.focus_current(window, cx);
        self.show_toast(format!("Moved '{}' to Trash", state.name), window, cx);
        Ok(trashed)
    }

    pub fn duplicate_file_path(
        &mut self,
        rel_path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<PathBuf, String> {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return Err("no vault open".to_owned());
        };
        let duplicated_rel =
            duplicate_file_in_vault(&vault_root, rel_path).map_err(|err| err.to_string())?;
        self.refresh_vault_note_count();
        self.refresh_vault_file(&duplicated_rel, cx);
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            self.file_tree
                .reveal_path(&duplicated_rel, self.vault.as_deref());
        }
        if crate::fuzzy_finder::is_markdown_path(&duplicated_rel) {
            self.open_note_path(&duplicated_rel, false, None, window, cx);
        }
        let name = duplicated_rel
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| duplicated_rel.display().to_string());
        self.show_toast(format!("Duplicated as {name}"), window, cx);
        Ok(duplicated_rel)
    }

    pub fn copy_relative_path(
        &mut self,
        rel_path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let text = rel_path.to_string_lossy().replace('\\', "/");
        cx.write_to_clipboard(ClipboardItem::new_string(text));
        self.show_toast("Copied relative path", window, cx);
    }

    pub fn copy_note_link(&mut self, rel_path: &Path, window: &mut Window, cx: &mut Context<Self>) {
        let name = rel_path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let label = name
            .strip_suffix(".md")
            .or_else(|| name.strip_suffix(".MD"))
            .unwrap_or(&name);
        let link = format_note_link(None, rel_path, label);
        cx.write_to_clipboard(ClipboardItem::new_string(link));
        self.show_toast("Copied link", window, cx);
    }

    pub fn reveal_path_in_finder(
        &mut self,
        rel_path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return;
        };
        let abs = if rel_path.as_os_str().is_empty() {
            vault_root
        } else {
            vault_root.join(rel_path)
        };
        if let Err(err) = reveal_in_finder(&abs) {
            self.show_error_toast(format!("Reveal in Finder failed: {err}"), window, cx);
        }
    }

    pub fn open_settings(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.context_menu = None;
        self.capture_modal_return_focus(window);
        self.modal_input.clear();
        self.modal = Some(ModalOverlay::Settings);
        window.focus(&self.modal_focus);
        cx.notify();
    }

    pub fn open_about(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.context_menu = None;
        self.capture_modal_return_focus(window);
        self.modal_input.clear();
        self.modal = Some(ModalOverlay::About);
        window.focus(&self.modal_focus);
        cx.notify();
    }

    pub fn next_tab(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        if !self.workspace.next_tab() {
            return false;
        }
        self.after_tab_switch(window, cx);
        true
    }

    pub fn prev_tab(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        if !self.workspace.prev_tab() {
            return false;
        }
        self.after_tab_switch(window, cx);
        true
    }

    pub fn switch_to_tab(
        &mut self,
        index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        if !self.workspace.activate_tab_in_focused(index) {
            return false;
        }
        self.after_tab_switch(window, cx);
        true
    }

    fn after_tab_switch(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.trigger_snapshot_if_dirty(None, cx);
        self.version_preview = None;
        self.agenda_open = false;
        let focused = self.workspace.focused_pane();
        self.scroll_active_tab_into_view(focused);
        self.sync_file_tree_to_active(cx);
        if self.versions_panel_open {
            self.refresh_versions_panel(cx);
        }
        self.refresh_backlinks_for_active(cx);
        self.focus_current(window, cx);
        self.save_session(cx);
        cx.notify();
    }

    pub fn closed_tabs_len(&self) -> usize {
        self.closed_tabs.len()
    }

    pub fn reopen_closed_tab(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        while let Some(path) = self.closed_tabs.pop() {
            if path.is_file() && self.open_note_path(&path, false, None, window, cx) {
                return true;
            }
        }
        false
    }

    pub fn reorder_tab(
        &mut self,
        pane: usize,
        from: usize,
        to: usize,
        cx: &mut Context<Self>,
    ) -> bool {
        if !self.workspace.move_tab(pane, from, to) {
            return false;
        }
        self.save_session(cx);
        cx.notify();
        true
    }

    pub fn close_other_tabs(
        &mut self,
        pane: usize,
        keep_index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let count = self
            .workspace
            .panes()
            .get(pane)
            .map_or(0, |p| p.tabs().len());
        for idx in (0..count).rev() {
            if idx == keep_index {
                continue;
            }
            if let Some(Closing::Tab { pane, index }) = self.closing_tab(pane, idx, cx) {
                self.close_tab(pane, index, window, cx);
            }
        }
    }

    pub fn close_all_tabs(&mut self, pane: usize, window: &mut Window, cx: &mut Context<Self>) {
        let count = self
            .workspace
            .panes()
            .get(pane)
            .map_or(0, |p| p.tabs().len());
        for idx in (0..count).rev() {
            if let Some(Closing::Tab { pane, index }) = self.closing_tab(pane, idx, cx) {
                self.close_tab(pane, index, window, cx);
            }
        }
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
            self.restore_modal_return_focus(window, cx);
            cx.notify();
            true
        } else {
            false
        }
    }

    pub fn vault(&self) -> Option<&dyn VaultSource> {
        self.vault.as_deref()
    }

    pub fn vault_id(&self) -> Option<VaultId> {
        self.vault_id
    }

    pub fn set_vault_id(&mut self, id: VaultId) {
        self.vault_id = Some(id);
    }

    pub fn set_vault_registry(&mut self, controller: VaultRegistryController) {
        self.vault_registry = Some(controller);
    }

    pub fn is_empty_vault_screen_visible(&self) -> bool {
        self.vault.is_some() && !self.agenda_open && self.tab_count() == 0
    }

    pub fn empty_vault_heading(&self) -> Option<String> {
        if !self.is_empty_vault_screen_visible() {
            return None;
        }
        let vault_name = self.vault.as_ref()?.name();
        if self.vault_note_count == 0 {
            Some(format!("{vault_name} is empty"))
        } else {
            Some(vault_name.to_owned())
        }
    }

    fn refresh_vault_note_count(&mut self) {
        self.vault_note_count = self
            .vault
            .as_deref()
            .map_or(0, |v| collect_vault_notes(v).len());
    }

    pub fn open_vault_picker(&mut self, _window: &mut Window, cx: &mut Context<Self>) {
        self.modal = None;
        self.stop_modal_blink();
        let dirs = self
            .vault_registry
            .as_ref()
            .map(|controller| controller.dirs().clone());
        let controller = default_registry_controller(dirs);
        let _ = VaultPickerWindow::open_window_with_watcher(
            controller,
            true,
            self.has_live_watcher(),
            cx,
        );
        cx.notify();
    }

    pub fn create_new_note(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<PathBuf> {
        let vault_root = self.vault.as_ref()?.root().to_path_buf();
        let target_dir = if !self.agenda_open
            && let Some(editor) = self.workspace.focused_tab().map(|tab| &tab.editor)
            && let Some(file_path) = editor.read(cx).note().text().file_path()
            && let Some(parent) = file_path.parent()
            && parent.starts_with(&vault_root)
        {
            parent.to_path_buf()
        } else {
            vault_root
        };
        let created = create_new_note_in_dir(&target_dir).ok()?;
        self.agenda_open = false;
        self.refresh_vault_note_count();
        self.open_note_path(&created, false, Some(0), window, cx);
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            if let Some(rel) = self.active_note_rel_path(cx) {
                self.file_tree.reveal_path(&rel, self.vault.as_deref());
            }
        }
        Some(created)
    }

    fn on_new_note(&mut self, _: &NewNote, window: &mut Window, cx: &mut Context<Self>) {
        if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            let folder = self.file_tree.target_folder_for_new_note();
            self.new_note_in_folder(&folder, window, cx);
            return;
        }
        self.create_new_note(window, cx);
    }

    fn on_open_vault_picker(
        &mut self,
        _: &OpenVaultPicker,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_vault_picker(window, cx);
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

    pub fn focused_pane(&self) -> usize {
        self.workspace.focused_pane()
    }

    pub fn active_modal(&self) -> Option<ActiveModal> {
        self.modal.as_ref().map(|modal| match modal {
            ModalOverlay::QuickOpen(_) => ActiveModal::QuickOpen,
            ModalOverlay::FullTextSearch(_) => ActiveModal::FullTextSearch,
            ModalOverlay::LinkPicker(_) => ActiveModal::LinkPicker,
            ModalOverlay::RenameNote(_) => ActiveModal::RenameNote,
            ModalOverlay::ConfirmCloseTab(_) => ActiveModal::ConfirmCloseTab,
            ModalOverlay::ConfirmTrash(_) => ActiveModal::ConfirmTrash,
            ModalOverlay::Settings => ActiveModal::Settings,
            ModalOverlay::About => ActiveModal::About,
        })
    }

    pub fn toast_message(&self) -> Option<&str> {
        self.toast_message.as_deref()
    }

    pub fn toast_kind(&self) -> ToastKind {
        self.toast_kind
    }

    pub fn has_pending_rename_undo(&self) -> bool {
        self.pending_rename_undo.is_some()
    }

    pub fn set_suppress_external_open(&mut self, suppress: bool) {
        self.suppress_external_open = suppress;
    }

    pub fn last_external_url(&self) -> Option<&str> {
        self.last_external_url.as_deref()
    }

    pub fn show_toast(
        &mut self,
        message: impl Into<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.pending_rename_undo = None;
        self.show_toast_with_kind(message, ToastKind::Success, window, cx);
    }

    pub fn show_error_toast(
        &mut self,
        message: impl Into<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.pending_rename_undo = None;
        self.show_toast_with_kind(message, ToastKind::Error, window, cx);
    }

    fn show_toast_inner(
        &mut self,
        message: impl Into<String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.show_toast_with_kind(message, ToastKind::Success, window, cx);
    }

    fn show_toast_with_kind(
        &mut self,
        message: impl Into<String>,
        kind: ToastKind,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toast_message = Some(message.into());
        self.toast_kind = kind;
        self.toast_task = Some(cx.spawn_in(window, async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(WORKSPACE_TOAST_MS))
                .await;
            let _ = this.update(cx, |view, cx| {
                view.toast_message = None;
                view.toast_kind = ToastKind::Success;
                view.pending_rename_undo = None;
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
            ModalOverlay::ConfirmCloseTab(_)
            | ModalOverlay::ConfirmTrash(_)
            | ModalOverlay::Settings
            | ModalOverlay::About => "",
        })
    }

    pub fn modal_selected_index(&self) -> Option<usize> {
        self.modal.as_ref().map(|modal| match modal {
            ModalOverlay::QuickOpen(state) => state.selected_index(),
            ModalOverlay::FullTextSearch(state) => state.selected_index(),
            ModalOverlay::LinkPicker(state) => state.selected_index(),
            ModalOverlay::RenameNote(_)
            | ModalOverlay::ConfirmCloseTab(_)
            | ModalOverlay::ConfirmTrash(_)
            | ModalOverlay::Settings
            | ModalOverlay::About => 0,
        })
    }

    pub fn modal_result_count(&self) -> usize {
        self.modal.as_ref().map_or(0, |modal| match modal {
            ModalOverlay::QuickOpen(state) => state.result_count(),
            ModalOverlay::FullTextSearch(state) => state.matches().len(),
            ModalOverlay::LinkPicker(state) => state.items().len(),
            ModalOverlay::RenameNote(_) => 1,
            ModalOverlay::ConfirmCloseTab(_)
            | ModalOverlay::ConfirmTrash(_)
            | ModalOverlay::Settings
            | ModalOverlay::About => 0,
        })
    }

    pub fn modal_caret_visible(&self, at: Instant) -> bool {
        self.modal.is_some() && self.modal_blink.visible(at)
    }

    pub fn reduced_motion(&self) -> bool {
        self.reduced_motion
    }

    pub fn set_reduced_motion(&mut self, reduced: bool, cx: &mut Context<Self>) {
        self.reduced_motion = reduced;
        self.modal_blink.set_reduced_motion(reduced, Instant::now());
        if reduced {
            self.modal_blink_task = None;
        }
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                tab.editor.update(cx, |editor, _| {
                    editor.set_reduced_motion(reduced);
                });
            }
        }
        cx.notify();
    }

    pub fn set_search_index(&mut self, index: VaultSearchIndex) {
        self.search_index = Some(std::sync::Arc::new(std::sync::Mutex::new(index)));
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
        self.set_snapshot_service(service);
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
        self.set_snapshot_service(service);
        Ok(())
    }

    pub fn set_snapshot_service(&mut self, service: SnapshotService) {
        self.cached_snapshot_branch = service.current_branch_name();
        self.cached_last_snapshot_at = service.last_snapshot_at();
        self.snapshots = Some(std::sync::Arc::new(std::sync::Mutex::new(service)));
    }

    pub fn snapshot_service(&self) -> Option<std::sync::MutexGuard<'_, SnapshotService>> {
        self.snapshots
            .as_ref()
            .and_then(|service| service.lock().ok())
    }

    pub fn snapshot_service_mut(&mut self) -> Option<std::sync::MutexGuard<'_, SnapshotService>> {
        self.snapshots
            .as_ref()
            .and_then(|service| service.lock().ok())
    }

    pub fn set_idle_snapshot_delay(&mut self, delay: Duration) {
        self.idle_snapshot_delay = delay;
    }

    pub fn set_autosave_delay(&mut self, delay: Duration, cx: &mut Context<Self>) {
        self.autosave_delay = delay;
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                tab.editor.update(cx, |editor, _| {
                    editor.set_autosave_delay(delay);
                });
            }
        }
    }

    pub fn start_watcher(&mut self, cx: &mut Context<Self>) -> Result<(), String> {
        let Some(root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return Err("no vault open".to_owned());
        };
        let (watcher, rx) = Watcher::start(&root).map_err(|err| err.to_string())?;
        self.watcher = Some(watcher);
        self.watcher_task = Some(cx.spawn(async move |this, cx| {
            let mut rx = rx;
            loop {
                let (next, returned_rx) = cx
                    .background_executor()
                    .spawn(async move {
                        let msg = rx.recv().ok();
                        (msg, rx)
                    })
                    .await;
                rx = returned_rx;
                let Some(message) = next else {
                    break;
                };
                let updated = this.update(cx, |view, cx| {
                    view.handle_watch_message(message, cx);
                });
                if updated.is_err() {
                    break;
                }
            }
        }));
        Ok(())
    }

    pub fn has_live_watcher(&self) -> bool {
        self.watcher.is_some()
    }

    pub fn set_evicted_file_count(&mut self, count: usize, cx: &mut Context<Self>) {
        self.evicted_files_count = count;
        if count == 0 {
            self.evicted_notice_dismissed = false;
        }
        cx.notify();
    }

    pub fn evicted_file_count(&self) -> usize {
        self.evicted_files_count
    }

    pub fn is_evicted_banner_visible(&self) -> bool {
        self.evicted_files_count > 0 && !self.evicted_notice_dismissed
    }

    pub fn dismiss_evicted_banner(&mut self, cx: &mut Context<Self>) {
        self.evicted_notice_dismissed = true;
        cx.notify();
    }

    pub fn evicted_banner_text(&self) -> Option<String> {
        self.is_evicted_banner_visible()
            .then(|| evicted_banner_text(self.evicted_files_count))
    }

    pub fn set_indexing_progress(
        &mut self,
        progress: Option<IndexingProgress>,
        cx: &mut Context<Self>,
    ) {
        self.indexing_progress = progress;
        cx.notify();
    }

    pub fn indexing_progress(&self) -> Option<IndexingProgress> {
        self.indexing_progress
    }

    pub fn indexing_label(&self) -> Option<String> {
        self.indexing_progress.map(IndexingProgress::label)
    }

    pub fn handle_watch_message(&mut self, message: WatchMessage, cx: &mut Context<Self>) {
        match message {
            WatchMessage::Batch(batch) => self.handle_watch_batch(batch, cx),
            WatchMessage::Own(_) => {}
            WatchMessage::RootLost => {
                self.notice = Some("Vault folder was moved or deleted".to_owned());
                cx.notify();
            }
            WatchMessage::Stopped(err) => {
                self.notice = Some(format!("File watcher stopped: {err}"));
                cx.notify();
            }
        }
    }

    pub fn handle_watch_batch(&mut self, batch: WatchBatch, cx: &mut Context<Self>) {
        if !batch.table.is_empty() {
            let evicted = batch
                .table
                .iter()
                .filter(|(_, meta)| meta.online_only)
                .count();
            self.evicted_files_count = evicted;
            if evicted == 0 {
                self.evicted_notice_dismissed = false;
            }
        }
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            cx.notify();
            return;
        };

        for event in batch.events {
            match event {
                WatchEvent::Changed { now } | WatchEvent::Created { now }
                    if now.kind == Kind::File =>
                {
                    let full_path = vault_root.join(&now.path);
                    self.handle_watched_file_upsert(&now.path, &full_path, cx);
                }
                WatchEvent::Removed { was } if was.kind == Kind::File => {
                    let full_path = vault_root.join(&was.path);
                    self.handle_external_file_removed(&full_path, cx);
                    self.remove_vault_file_quiet(&was.path, cx);
                }
                WatchEvent::Renamed { from, to, .. } => {
                    if from.kind == Kind::File {
                        let old_full = vault_root.join(&from.path);
                        self.handle_external_file_removed(&old_full, cx);
                        self.remove_vault_file_quiet(&from.path, cx);
                    }
                    if to.kind == Kind::File {
                        let new_full = vault_root.join(&to.path);
                        self.handle_watched_file_upsert(&to.path, &new_full, cx);
                    }
                }
                _ => {}
            }
        }
        if let Some(snapshots) = self.snapshots.as_ref()
            && let Ok(mut service) = snapshots.try_lock()
        {
            service.refresh_branch_name();
            self.cached_snapshot_branch = service.current_branch_name();
        }
        self.refresh_backlinks_for_active(cx);
        cx.notify();
    }

    fn handle_watched_file_upsert(
        &mut self,
        rel_path: &Path,
        full_path: &Path,
        cx: &mut Context<Self>,
    ) {
        let editors = self.tabs_for_path(full_path, cx);
        let need_index = self.agenda_state.is_some()
            || self.backlinks_index.is_some()
            || self.search_index.is_some()
            || self.search_index_task.is_some();
        if editors.is_empty() && !need_index {
            return;
        }
        let Ok(read) = disk_guard::read_guarded(full_path) else {
            if need_index {
                self.remove_vault_file_quiet(rel_path, cx);
            }
            return;
        };
        if !editors.is_empty() {
            self.apply_external_file_changed(&editors, &read, cx);
        }
        if need_index {
            let raw = read
                .bytes
                .strip_prefix(&[0xEF, 0xBB, 0xBF])
                .unwrap_or(read.bytes.as_slice());
            if let Ok(body) = std::str::from_utf8(raw) {
                if let Some(agenda) = self.agenda_state.as_mut() {
                    agenda.refresh_file_from_bytes(rel_path, read.bytes.clone(), body);
                }
                if let Some(index) = self.backlinks_index.as_mut() {
                    index.upsert_file_text(rel_path, body);
                }
                if self.search_index.is_some() || self.search_index_task.is_some() {
                    self.pending_search_ops.push(SearchIndexOp::Upsert {
                        rel: rel_path.to_path_buf(),
                        bytes: read.bytes,
                        disk_hash: read.disk_hash,
                    });
                    self.spawn_background_search_ops(cx);
                }
            }
        }
    }

    fn tabs_for_path(&self, target: &Path, cx: &App) -> Vec<Entity<EditorView>> {
        let canonical = normalize_path_for_match(target);
        let mut editors: Vec<Entity<EditorView>> = Vec::new();
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let editor = tab.editor.read(cx);
                let text = editor.note().text();
                let matches = text.canonical_path().is_some_and(|c| c == canonical)
                    || text
                        .file_path()
                        .is_some_and(|open| open == target || open == canonical);
                if matches {
                    editors.push(tab.editor.clone());
                }
            }
        }
        editors
    }

    fn apply_external_file_changed(
        &mut self,
        editors: &[Entity<EditorView>],
        read: &disk_guard::GuardedRead,
        cx: &mut Context<Self>,
    ) {
        let mut handled: Vec<Entity<EditorView>> = Vec::new();
        for editor in editors {
            let already_handled = handled
                .iter()
                .any(|prev| prev.read(cx).note().shows_same_note(editor.read(cx).note()));
            if already_handled {
                editor.update(cx, |_, cx| cx.notify());
                continue;
            }
            handled.push(editor.clone());
            editor.update(cx, |editor, cx| {
                let (same_hash, is_dirty, has_conflict, is_deleted) = {
                    let state = editor.state();
                    (
                        state.disk_hash() == Some(read.disk_hash),
                        state.is_dirty(),
                        state.conflict().is_some(),
                        state.is_deleted_on_disk(),
                    )
                };
                if same_hash && !has_conflict && !is_deleted {
                    return;
                }
                if !is_dirty && !has_conflict && !is_deleted {
                    editor.apply_external_reload(cx);
                } else {
                    editor.cancel_autosave();
                    editor.state().trigger_external_conflict(read.bytes.clone());
                    cx.notify();
                }
            });
        }
    }

    fn handle_external_file_removed(&mut self, full_path: &Path, cx: &mut Context<Self>) {
        let editors = self.tabs_for_path(full_path, cx);
        for editor in editors {
            editor.update(cx, |editor, cx| {
                editor.cancel_autosave();
                editor.state().mark_deleted_on_disk();
                cx.notify();
            });
        }
    }

    fn remove_vault_file_quiet(&mut self, rel_path: &Path, cx: &mut Context<Self>) {
        if let Some(agenda) = self.agenda_state.as_mut() {
            agenda.remove_file(rel_path);
        }
        if let Some(index) = self.backlinks_index.as_mut() {
            index.remove_file(rel_path);
        }
        if self.search_index.is_some() || self.search_index_task.is_some() {
            self.pending_search_ops.push(SearchIndexOp::Remove {
                rel: rel_path.to_path_buf(),
            });
            self.spawn_background_search_ops(cx);
        }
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
        if self.snapshots.is_none() {
            return;
        }
        let rel = rel_path.into();
        if let Some(snapshots) = self.snapshots.as_ref()
            && let Ok(mut service) = snapshots.try_lock()
        {
            service.mark_dirty_file(rel);
        } else {
            self.pending_snapshot_dirty.push(rel);
        }
        self.schedule_idle_snapshot(window, cx);
    }

    fn schedule_idle_snapshot(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let delay = self.idle_snapshot_delay;
        self.idle_snapshot_task = Some(cx.spawn_in(window, async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let _ = this.update(cx, |view, cx| {
                view.spawn_background_snapshot(cx);
            });
        }));
    }

    fn spawn_background_snapshot(&mut self, cx: &mut Context<Self>) {
        if self.snapshot_task.is_some() {
            return;
        }
        let Some(snapshots) = self.snapshots.clone() else {
            return;
        };
        let batch_dirty = std::mem::take(&mut self.pending_snapshot_dirty);
        if batch_dirty.is_empty()
            && let Ok(service) = snapshots.try_lock()
            && !service.has_dirty_paths()
        {
            return;
        }
        self.idle_snapshot_task = None;
        self.snapshot_task = Some(cx.spawn(async move |this, cx| {
            let status_update = cx
                .background_executor()
                .spawn(async move {
                    let Ok(mut service) = snapshots.lock() else {
                        return None;
                    };
                    for rel in batch_dirty {
                        service.mark_dirty_file(rel);
                    }
                    if service.has_dirty_paths() {
                        let _ = service.snapshot_dirty_now(None);
                    }
                    Some((service.current_branch_name(), service.last_snapshot_at()))
                })
                .await;
            let _ = this.update(cx, |view, cx| {
                view.snapshot_task = None;
                if let Some((branch, last_at)) = status_update {
                    view.cached_snapshot_branch = branch;
                    view.cached_last_snapshot_at = last_at;
                }
                if !view.pending_snapshot_dirty.is_empty() {
                    view.spawn_background_snapshot(cx);
                }
                if view.versions_panel_open {
                    view.refresh_versions_panel(cx);
                }
                cx.notify();
            });
        }));
    }

    fn spawn_background_search_ops(&mut self, cx: &mut Context<Self>) {
        if self.pending_search_ops.is_empty() || self.search_index_task.is_some() {
            return;
        }
        let Some(index) = self.search_index.clone() else {
            self.pending_search_ops.clear();
            return;
        };
        let ops = std::mem::take(&mut self.pending_search_ops);
        self.search_index_task = Some(cx.spawn(async move |this, cx| {
            cx.background_executor()
                .spawn(async move {
                    let Ok(mut guard) = index.lock() else {
                        return;
                    };
                    for op in ops {
                        match op {
                            SearchIndexOp::Upsert {
                                rel,
                                bytes,
                                disk_hash,
                            } => {
                                let _ = guard.upsert_file_from_bytes(&rel, &bytes, disk_hash);
                            }
                            SearchIndexOp::Remove { rel } => {
                                let _ = guard.remove_file(&rel);
                            }
                            SearchIndexOp::Rebuild { root } => {
                                if let Ok(rebuilt) = VaultSearchIndex::build_for_vault_root(&root) {
                                    *guard = rebuilt;
                                }
                            }
                        }
                    }
                })
                .await;
            let _ = this.update(cx, |view, cx| {
                view.search_index_task = None;
                if !view.pending_search_ops.is_empty() {
                    view.spawn_background_search_ops(cx);
                }
                if let Some(ModalOverlay::FullTextSearch(state)) = view.modal.as_mut()
                    && let Some(index) = view.search_index.as_ref()
                    && let Ok(guard) = index.lock()
                {
                    state.refresh(Some(&guard));
                }
                cx.notify();
            });
        }));
    }

    pub fn trigger_snapshot_if_dirty(
        &mut self,
        timeout: Option<Duration>,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(snapshots) = self.snapshots.clone() else {
            return false;
        };
        let batch_dirty = std::mem::take(&mut self.pending_snapshot_dirty);
        let Ok(mut service) = snapshots.lock() else {
            return false;
        };
        for rel in batch_dirty {
            service.mark_dirty_file(rel);
        }
        if !service.has_dirty_paths() {
            return false;
        }
        let Ok(Some(outcome)) = service.snapshot_dirty_now(timeout) else {
            return false;
        };
        self.cached_snapshot_branch = service.current_branch_name();
        self.cached_last_snapshot_at = service.last_snapshot_at();
        drop(service);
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

    pub fn right_panel_context_available(&self) -> bool {
        !self.agenda_open && self.workspace.focused_tab().is_some()
    }

    pub fn is_backlinks_panel_visible(&self) -> bool {
        self.backlinks_open && self.right_panel_context_available()
    }

    pub fn is_versions_panel_visible(&self) -> bool {
        self.versions_panel_open && self.right_panel_context_available()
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
        if self.is_backlinks_panel_visible() {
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

    fn spawn_backlinks_build(&mut self, cx: &mut Context<Self>) {
        if self.backlinks_index.is_some() || self.backlinks_build_task.is_some() {
            return;
        }
        let Some(root) = self.vault.as_deref().map(|v| v.root().to_path_buf()) else {
            return;
        };
        self.backlinks_build_task = Some(cx.spawn(async move |this, cx| {
            let index = cx
                .background_executor()
                .spawn(async move { VaultBacklinksIndex::build_for_vault_root(&root) })
                .await;
            let _ = this.update(cx, |view, cx| {
                view.backlinks_build_task = None;
                view.backlinks_index = Some(index);
                view.refresh_backlinks_for_active(cx);
                cx.notify();
            });
        }));
    }

    pub fn active_note_rel_path(&self, cx: &App) -> Option<PathBuf> {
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
        let Some(snapshots) = self.snapshots.as_ref() else {
            self.versions_panel
                .set_entries(Some(rel), Vec::new(), Vec::new(), Vec::new());
            return;
        };
        let Ok(mut service) = snapshots.lock() else {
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

    fn refresh_backlinks_for_active(&mut self, cx: &mut Context<Self>) {
        if !self.backlinks_open {
            return;
        }
        if self.backlinks_index.is_none() {
            self.spawn_backlinks_build(cx);
            return;
        }
        let active = self.active_note_rel_path(cx);
        self.backlinks_state
            .refresh(active.as_deref(), self.backlinks_index.as_ref());
    }

    pub fn refresh_vault_file(&mut self, rel_path: &Path, cx: &mut Context<Self>) {
        if let Some(root) = self.vault.as_deref().map(|v| v.root().to_path_buf()) {
            let full = root.join(rel_path);
            let need_index = self.agenda_state.is_some()
                || self.backlinks_index.is_some()
                || self.search_index.is_some()
                || self.search_index_task.is_some();
            if need_index {
                match disk_guard::read_guarded(&full) {
                    Ok(read) => {
                        let raw = read
                            .bytes
                            .strip_prefix(&[0xEF, 0xBB, 0xBF])
                            .unwrap_or(read.bytes.as_slice());
                        if let Ok(body) = std::str::from_utf8(raw) {
                            if let Some(agenda) = self.agenda_state.as_mut() {
                                agenda.refresh_file_from_bytes(rel_path, read.bytes.clone(), body);
                            }
                            if let Some(index) = self.backlinks_index.as_mut() {
                                index.upsert_file_text(rel_path, body);
                            }
                            if self.search_index.is_some() || self.search_index_task.is_some() {
                                self.pending_search_ops.push(SearchIndexOp::Upsert {
                                    rel: rel_path.to_path_buf(),
                                    bytes: read.bytes,
                                    disk_hash: read.disk_hash,
                                });
                                self.spawn_background_search_ops(cx);
                            }
                        }
                    }
                    Err(_) => {
                        self.remove_vault_file_quiet(rel_path, cx);
                    }
                }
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
        if !self.right_panel_context_available() {
            return;
        }
        self.versions_panel_open = !self.versions_panel_open;
        if self.versions_panel_open {
            self.backlinks_open = false;
            self.refresh_versions_panel(cx);
            if self.modal.is_none() {
                window.focus(&self.versions_panel_focus);
            }
        } else {
            self.focus_current(window, cx);
        }
        cx.notify();
    }

    pub fn toggle_agenda(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.agenda_open {
            self.agenda_open = false;
            if self.is_backlinks_panel_visible() {
                self.refresh_backlinks_for_active(cx);
            }
            if self.is_versions_panel_visible() {
                self.refresh_versions_panel(cx);
            }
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
        if !self.right_panel_context_available() {
            return;
        }
        self.backlinks_open = !self.backlinks_open;
        if self.backlinks_open {
            self.versions_panel_open = false;
            self.refresh_backlinks_for_active(cx);
            if self.modal.is_none() {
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
        let Some(snapshots) = self.snapshots.as_ref() else {
            return false;
        };
        let Ok(service) = snapshots.lock() else {
            return false;
        };
        let Ok(bytes) = service.read_version_bytes(&entry.blob_oid) else {
            return false;
        };
        drop(service);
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
        let restored_text = match self.snapshots.as_ref().and_then(|snapshots| {
            snapshots
                .lock()
                .ok()
                .map(|service| service.read_version_utf8(&preview.entry.blob_oid))
        }) {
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

        if let Some(snapshots) = self.snapshots.as_ref()
            && let Ok(mut service) = snapshots.lock()
        {
            service.mark_dirty_file(preview.rel_path.clone());
            let _ = service.snapshot_dirty_now(None);
            self.cached_snapshot_branch = service.current_branch_name();
            self.cached_last_snapshot_at = service.last_snapshot_at();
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
            self.scroll_versions_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "up" || (!mods.shift && !mods.control && !mods.alt && key == "k") {
            self.versions_panel.move_up();
            self.scroll_versions_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "home" || (!mods.shift && !mods.control && !mods.alt && key == "g") {
            self.versions_panel.select_first();
            self.scroll_versions_selected_into_view();
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "end" || (mods.shift && !mods.control && !mods.alt && key == "g") {
            self.versions_panel.select_last();
            self.scroll_versions_selected_into_view();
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
        self.apply_agenda_action(rel_path, byte_offset, AgendaAction::Done, cx)
    }

    pub fn defer_agenda_task_one_day(
        &mut self,
        rel_path: &Path,
        byte_offset: usize,
        cx: &mut Context<Self>,
    ) -> bool {
        self.apply_agenda_action(rel_path, byte_offset, AgendaAction::DeferOneDay, cx)
    }

    pub fn defer_agenda_task_to(
        &mut self,
        rel_path: &Path,
        byte_offset: usize,
        date: Date,
        cx: &mut Context<Self>,
    ) -> bool {
        let Ok(task_date) = TaskDate::new(date) else {
            return false;
        };
        self.apply_agenda_action(rel_path, byte_offset, AgendaAction::Defer(task_date), cx)
    }

    pub fn cancel_agenda_task(
        &mut self,
        rel_path: &Path,
        byte_offset: usize,
        cx: &mut Context<Self>,
    ) -> bool {
        self.apply_agenda_action(rel_path, byte_offset, AgendaAction::Cancel, cx)
    }

    pub fn apply_agenda_action(
        &mut self,
        rel_path: &Path,
        byte_offset: usize,
        action: AgendaAction,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return false;
        };
        let full_path = vault_root.join(rel_path);
        let canonical = fs::canonicalize(&full_path).unwrap_or(full_path.clone());
        let today = self.current_today();
        self.registry.set_today(today);
        let Ok(task_date) = TaskDate::new(today) else {
            return false;
        };
        let vault_path = VaultPath::new(rel_path);

        let mut agenda_refreshed = false;
        let updated_text = if let Some((pane, index)) = self.find_tab_by_path(&canonical, cx) {
            let editor = self.workspace.panes()[pane].tabs()[index].editor.clone();
            match action {
                AgendaAction::Done => {
                    let mutated = editor.update(cx, |editor, cx| {
                        editor.toggle_task_at(byte_offset, Some(today), cx)
                    });
                    if !mutated {
                        return false;
                    }
                    Some(editor.read(cx).note().text().text())
                }
                AgendaAction::Cancel => {
                    let mutated = editor.update(cx, |editor, cx| {
                        editor.cancel_task_at(byte_offset, Some(today), cx)
                    });
                    if !mutated {
                        return false;
                    }
                    Some(editor.read(cx).note().text().text())
                }
                other => {
                    let current_text = editor.read(cx).note().text().text();
                    let bytes = current_text.as_bytes();
                    let stored = stored_at(bytes, byte_offset);
                    let request = WriteBackRequest::Act {
                        stored,
                        today: task_date,
                        action: other,
                    };
                    let outcome = run_writeback(&vault_path, bytes, &request);
                    match outcome.verdict {
                        Verdict::Written(_) => {
                            let Ok(next_text) = std::str::from_utf8(body_of(&outcome.file)) else {
                                return false;
                            };
                            let replaced = editor.update(cx, |editor, cx| {
                                editor.replace_buffer_text_preserving_save(next_text, cx)
                            });
                            if !replaced {
                                return false;
                            }
                            Some(next_text.to_owned())
                        }
                        Verdict::Refused(_) | Verdict::Aborted(_) => None,
                    }
                }
            }
        } else {
            let indexed_bytes = match self
                .agenda_state
                .as_ref()
                .and_then(|agenda| agenda.indexed_bytes(rel_path))
                .map(<[u8]>::to_vec)
            {
                Some(bytes) => bytes,
                None => match read_guarded(&canonical) {
                    Ok(guarded) => guarded.bytes,
                    Err(err) => {
                        self.pending_rename_undo = None;
                        self.toast_message = Some(err.to_string());
                        self.toast_kind = ToastKind::Error;
                        cx.notify();
                        return false;
                    }
                },
            };
            let stored = stored_at(&indexed_bytes, byte_offset);
            let request = WriteBackRequest::Act {
                stored,
                today: task_date,
                action,
            };
            let disk = match apply_to_disk(&canonical, &vault_path, &request) {
                Ok(disk) => disk,
                Err(err) => {
                    if let Some(agenda) = self.agenda_state.as_mut() {
                        agenda.refresh_file_from_disk(&vault_root, rel_path);
                    }
                    self.pending_rename_undo = None;
                    self.toast_message = Some(err.to_string());
                    self.toast_kind = ToastKind::Error;
                    cx.notify();
                    return false;
                }
            };
            match disk.outcome.verdict {
                Verdict::Written(_) => {
                    let body = std::str::from_utf8(body_of(&disk.outcome.file))
                        .ok()
                        .map(str::to_owned);
                    if let (Some(agenda), Some(text)) =
                        (self.agenda_state.as_mut(), body.as_deref())
                    {
                        agenda.refresh_file_from_bytes(rel_path, disk.outcome.file.clone(), text);
                        agenda_refreshed = true;
                    }
                    body
                }
                Verdict::Refused(refusal) => {
                    if let Some(agenda) = self.agenda_state.as_mut() {
                        agenda.refresh_file_from_disk(&vault_root, rel_path);
                    }
                    self.pending_rename_undo = None;
                    self.toast_message = Some(refusal.to_string());
                    self.toast_kind = ToastKind::Error;
                    cx.notify();
                    None
                }
                Verdict::Aborted(abort) => {
                    if let Some(agenda) = self.agenda_state.as_mut() {
                        agenda.refresh_file_from_disk(&vault_root, rel_path);
                    }
                    self.pending_rename_undo = None;
                    self.toast_message = Some(abort.to_string());
                    self.toast_kind = ToastKind::Error;
                    cx.notify();
                    None
                }
            }
        };

        if let Some(body) = updated_text {
            if !agenda_refreshed && let Some(agenda) = self.agenda_state.as_mut() {
                agenda.refresh_file_from_text(rel_path, &body);
            }
            if let Some(index) = self.backlinks_index.as_mut() {
                index.upsert_file_text(rel_path, &body);
            }
            if self.search_index.is_some() {
                let bytes = body.as_bytes().to_vec();
                let disk_hash = anthology_vault::disk_guard::DiskHash::of_bytes(&bytes);
                self.pending_search_ops.push(SearchIndexOp::Upsert {
                    rel: rel_path.to_path_buf(),
                    bytes,
                    disk_hash,
                });
                self.spawn_background_search_ops(cx);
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
            window_bounds: self.window_bounds,
        })
    }

    pub fn save_session(&self, cx: &App) {
        let Some(path) = self.session_path.clone() else {
            return;
        };
        let Some(session) = self.session_snapshot(cx) else {
            return;
        };
        let coord = self.session_save.clone();
        let should_spawn = {
            let Ok(mut guard) = coord.queue.lock() else {
                return;
            };
            guard.pending = Some((path, session));
            if guard.running {
                false
            } else {
                guard.running = true;
                true
            }
        };
        if !should_spawn {
            return;
        }
        cx.background_executor()
            .spawn(async move {
                loop {
                    let Ok(_write_guard) = coord.write_lock.lock() else {
                        break;
                    };
                    let next = {
                        let Ok(mut guard) = coord.queue.lock() else {
                            break;
                        };
                        match guard.pending.take() {
                            Some(item) => item,
                            None => {
                                guard.running = false;
                                break;
                            }
                        }
                    };
                    let _ = next.1.save(&next.0);
                }
            })
            .detach();
    }

    fn save_session_sync(&self, cx: &App) {
        let Some(path) = self.session_path.as_ref() else {
            return;
        };
        let Some(session) = self.session_snapshot(cx) else {
            return;
        };
        let Ok(_write_guard) = self.session_save.write_lock.lock() else {
            return;
        };
        if let Ok(mut guard) = self.session_save.queue.lock() {
            guard.pending = None;
        }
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
        let skipped = self.restore_session(&session, window, cx);
        self.sync_file_tree_to_active(cx);
        skipped
    }

    pub fn open_first_vault_note_if_empty(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.tab_count() > 0 {
            return;
        }
        let first_rel = self
            .vault
            .as_deref()
            .and_then(|v| collect_vault_notes(v).into_iter().next())
            .map(|entry| entry.path);
        if let Some(rel) = first_rel {
            self.open_note_path(&rel, false, None, window, cx);
        }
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
            self.scroll_active_tab_into_view(pane);
            self.sync_file_tree_to_active(cx);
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
        let focused = self.workspace.focused_pane();
        self.scroll_active_tab_into_view(focused);
        self.sync_file_tree_to_active(cx);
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
            let editor = tab.editor.read(cx);
            let text = editor.note().text();
            text.canonical_path().is_some_and(|c| c == canonical)
                || text.file_path().is_some_and(|open| open == canonical)
        })
    }

    pub fn allows_window_close(&mut self, window: &mut Window, cx: &mut Context<Self>) -> bool {
        let closing = self.workspace.closing_window(|tab| tab.state(cx));
        let (Closing::KeepUnsaved { pane, index } | Closing::KeepConflicted { pane, index }) =
            closing
        else {
            self.trigger_snapshot_if_dirty(Some(QUIT_SNAPSHOT_TIMEOUT), cx);
            self.save_session_sync(cx);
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
            self.save_session_sync(cx);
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
            && self.search_index_task.is_none()
            && let Some(vault) = self.vault.as_deref()
            && let Ok(index) = VaultSearchIndex::build_for_vault(vault)
        {
            self.search_index = Some(std::sync::Arc::new(std::sync::Mutex::new(index)));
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

    fn versions_scroll_child_index(&self, selected: usize) -> usize {
        let snap_count = self.versions_panel.snapshots().len();
        if snap_count > 0 {
            if selected < snap_count {
                1 + selected
            } else {
                2 + selected
            }
        } else {
            1 + selected
        }
    }

    fn scroll_versions_selected_into_view(&self) {
        if self.versions_panel.total_items() == 0 {
            return;
        }
        let child_ix = self.versions_scroll_child_index(self.versions_panel.selected_index());
        self.versions_scroll.scroll_to_item(child_ix);
    }

    fn capture_modal_return_focus(&mut self, window: &Window) {
        if self.modal.is_some() {
            return;
        }
        self.modal_return_focus = Some(
            if self.sidebar_open && self.file_tree_focus.is_focused(window) {
                ModalReturnFocus::FileTree
            } else if self.backlinks_open && self.backlinks_focus.is_focused(window) {
                ModalReturnFocus::Backlinks
            } else if self.versions_panel_open && self.versions_panel_focus.is_focused(window) {
                ModalReturnFocus::Versions
            } else if self.agenda_open && self.agenda_focus.is_focused(window) {
                ModalReturnFocus::Agenda
            } else {
                ModalReturnFocus::Editor
            },
        );
    }

    fn restore_modal_return_focus(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        match self.modal_return_focus.take() {
            Some(ModalReturnFocus::FileTree) if self.sidebar_open => {
                window.focus(&self.file_tree_focus);
            }
            Some(ModalReturnFocus::Backlinks) if self.is_backlinks_panel_visible() => {
                window.focus(&self.backlinks_focus);
            }
            Some(ModalReturnFocus::Versions) if self.is_versions_panel_visible() => {
                window.focus(&self.versions_panel_focus);
            }
            Some(ModalReturnFocus::Agenda) if self.agenda_open => {
                window.focus(&self.agenda_focus);
            }
            _ => {
                self.focus_current(window, cx);
            }
        }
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
                QuickOpenMode::Files => {
                    state.set_query("");
                    self.modal_input.set_text("");
                }
                QuickOpenMode::Commands => {
                    state.set_query(">");
                    self.modal_input.set_text(">");
                }
            }
            self.modal_scroll_accum = 0.0;
            self.reset_modal_blink(window, cx);
            window.focus(&self.modal_focus);
            cx.notify();
            return;
        }
        self.capture_modal_return_focus(window);
        let initial_query = match mode {
            QuickOpenMode::Files => "",
            QuickOpenMode::Commands => ">",
        };
        let state =
            QuickOpenState::from_workspace(self.vault.as_deref(), &self.registry, initial_query);
        self.modal_input.set_text(initial_query);
        self.modal_scroll_accum = 0.0;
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
        self.capture_modal_return_focus(window);
        self.ensure_search_index();
        self.modal_input.set_text("");
        self.modal_scroll_accum = 0.0;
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
        let Some(editor) = self.workspace.focused_tab().map(|tab| tab.editor.clone()) else {
            return;
        };
        if self.vault.is_none() {
            return;
        }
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
        self.capture_modal_return_focus(window);
        let target_folder_rel = self
            .active_note_rel_path(cx)
            .and_then(|rel| rel.parent().map(Path::to_path_buf))
            .unwrap_or_default();
        self.modal_input.set_text(initial_query.clone());
        self.modal_scroll_accum = 0.0;
        let Some(vault) = self.vault.as_deref() else {
            return;
        };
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
        self.capture_modal_return_focus(window);
        let state = RenameModalState::new(old_rel);
        self.modal_input.set_text(state.query.clone());
        self.modal_input.select_all();
        self.modal_scroll_accum = 0.0;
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
        let is_folder_move = outcome.new_abs.is_dir();

        for (editor, rel) in tab_rels {
            if rel == outcome.old_rel {
                editor.update(cx, |ed, cx| {
                    ed.rebind_and_reload(new_canon.clone(), cx);
                });
            } else if is_folder_move && let Ok(suffix) = rel.strip_prefix(&outcome.old_rel) {
                let moved_abs = new_canon.join(suffix);
                editor.update(cx, |ed, cx| {
                    ed.rebind_and_reload(moved_abs, cx);
                });
            } else if outcome.rewritten_rel_paths.contains(&rel) {
                editor.update(cx, |ed, cx| {
                    ed.reload_after_external_rewrite(cx);
                });
            }
        }
        if is_folder_move {
            self.file_tree
                .remap_expanded_folder(&outcome.old_rel, &outcome.new_rel);
        }

        if let Some(vault) = self.vault.as_deref() {
            let today = self.current_today();
            if self.agenda_state.is_some() {
                self.agenda_state = Some(AgendaState::build_for_vault(vault, today));
            }
            if self.backlinks_index.is_some() {
                self.backlinks_index = Some(VaultBacklinksIndex::build_for_vault(vault));
            }
            if self.search_index.is_some() {
                self.pending_search_ops.clear();
                self.pending_search_ops.push(SearchIndexOp::Rebuild {
                    root: vault_root.clone(),
                });
            }
        }
        if !self.pending_search_ops.is_empty() {
            self.spawn_background_search_ops(cx);
        }
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            self.file_tree
                .reveal_path(&outcome.new_rel, self.vault.as_deref());
        }
        self.refresh_backlinks_for_active(cx);
        self.save_session(cx);
        let toast = outcome.toast_message();
        self.pending_rename_undo = Some(outcome.clone());
        self.show_toast_inner(toast, window, cx);
        Ok(outcome)
    }

    pub fn undo_last_rename(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<(), String> {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return Err("no vault open".to_owned());
        };
        let Some(outcome) = self.pending_rename_undo.clone() else {
            return Err("no rename to undo".to_owned());
        };

        let mut tab_rels: Vec<(Entity<EditorView>, PathBuf)> = Vec::new();
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                let is_dirty = tab.editor.read(cx).note().text().is_dirty();
                if is_dirty {
                    let save_res = tab.editor.update(cx, |ed, cx| {
                        let res = ed.state().save();
                        cx.notify();
                        res
                    });
                    if let Err(err) = save_res {
                        return Err(format!("cannot undo rename before saving: {err}"));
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

        let undone = match undo_rename_in_vault(&vault_root, &outcome) {
            Ok(res) => res,
            Err(err) => {
                let msg = err.to_string();
                self.pending_rename_undo = None;
                self.show_toast(msg.clone(), window, cx);
                return Err(msg);
            }
        };

        let restored_canon =
            fs::canonicalize(&undone.restored_abs).unwrap_or_else(|_| undone.restored_abs.clone());
        let is_folder_restore = undone.restored_abs.is_dir();
        for (editor, rel) in tab_rels {
            if rel == outcome.new_rel {
                editor.update(cx, |ed, cx| {
                    ed.rebind_and_reload(restored_canon.clone(), cx);
                });
            } else if is_folder_restore && let Ok(suffix) = rel.strip_prefix(&outcome.new_rel) {
                let restored_child = restored_canon.join(suffix);
                editor.update(cx, |ed, cx| {
                    ed.rebind_and_reload(restored_child, cx);
                });
            } else if undone.reverted_rel_paths.contains(&rel) {
                editor.update(cx, |ed, cx| {
                    ed.reload_after_external_rewrite(cx);
                });
            }
        }
        if is_folder_restore {
            self.file_tree
                .remap_expanded_folder(&outcome.new_rel, &outcome.old_rel);
        }

        if let Some(vault) = self.vault.as_deref() {
            let today = self.current_today();
            if self.agenda_state.is_some() {
                self.agenda_state = Some(AgendaState::build_for_vault(vault, today));
            }
            if self.backlinks_index.is_some() {
                self.backlinks_index = Some(VaultBacklinksIndex::build_for_vault(vault));
            }
            if self.search_index.is_some() {
                self.pending_search_ops.clear();
                self.pending_search_ops.push(SearchIndexOp::Rebuild {
                    root: vault_root.clone(),
                });
            }
        }
        if !self.pending_search_ops.is_empty() {
            self.spawn_background_search_ops(cx);
        }
        if self.sidebar_open {
            self.file_tree.refresh(self.vault.as_deref());
            self.file_tree
                .reveal_path(&outcome.old_rel, self.vault.as_deref());
        }
        self.refresh_backlinks_for_active(cx);
        self.save_session(cx);
        self.pending_rename_undo = None;
        self.show_toast(
            format!("Undid rename of {}", outcome.old_rel.display()),
            window,
            cx,
        );
        Ok(())
    }

    pub fn move_note_to_folder(
        &mut self,
        source_rel: &Path,
        target_folder_rel: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<Option<RenameOutcome>, RenameError> {
        self.move_entry_to_folder(source_rel, false, true, target_folder_rel, window, cx)
    }

    pub fn move_entry_to_folder(
        &mut self,
        source_rel: &Path,
        is_folder: bool,
        is_markdown: bool,
        target_folder_rel: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<Option<RenameOutcome>, RenameError> {
        if !FileTreeState::can_drop_entry_on_folder(source_rel, is_folder, target_folder_rel) {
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
            |vault_root| {
                if is_folder {
                    rename_folder_in_vault_to_rel(vault_root, source_rel, &dest)
                } else if is_markdown {
                    rename_note_in_vault_to_rel(vault_root, source_rel, &dest)
                } else {
                    rename_non_markdown_file_in_vault_to_rel(vault_root, source_rel, &dest)
                }
            },
            window,
            cx,
        )?;
        Ok(Some(outcome))
    }

    pub fn rename_entry_inline(
        &mut self,
        old_rel: &Path,
        is_folder: bool,
        is_markdown: bool,
        new_name: &str,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<RenameOutcome, RenameError> {
        if !is_folder && is_markdown {
            return self.rename_note_path(old_rel, new_name, window, cx);
        }
        let Some(clean) = sanitize_entry_name(new_name) else {
            return Err(RenameError::InvalidPath(new_name.to_owned()));
        };
        let dest = match old_rel.parent().filter(|p| !p.as_os_str().is_empty()) {
            Some(parent) => parent.join(&clean),
            None => PathBuf::from(&clean),
        };
        self.apply_vault_rename(
            |vault_root| {
                if is_folder {
                    rename_folder_in_vault_to_rel(vault_root, old_rel, &dest)
                } else {
                    rename_non_markdown_file_in_vault_to_rel(vault_root, old_rel, &dest)
                }
            },
            window,
            cx,
        )
    }

    fn close_modal(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.modal.take().is_some() {
            self.stop_modal_blink();
            self.restore_modal_return_focus(window, cx);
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

    fn on_new_folder(&mut self, _: &NewFolder, window: &mut Window, cx: &mut Context<Self>) {
        self.create_new_folder(window, cx);
    }

    fn on_delete_entry(&mut self, _: &DeleteEntry, window: &mut Window, cx: &mut Context<Self>) {
        if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            match self.file_tree.selected_row().cloned() {
                Some(FileTreeRow::Folder { rel_path, .. }) => {
                    self.request_trash_entry(rel_path, true, window, cx);
                    return;
                }
                Some(FileTreeRow::File { rel_path, .. }) => {
                    self.request_trash_entry(rel_path, false, window, cx);
                    return;
                }
                _ => {}
            }
        }
        if let Some(rel) = self.active_note_rel_path(cx) {
            self.request_trash_entry(rel, false, window, cx);
        }
    }

    fn on_reveal_in_finder(
        &mut self,
        _: &RevealInFinder,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.sidebar_open
            && self.file_tree_focus.is_focused(window)
            && let Some(rel) = self
                .file_tree
                .selected_row()
                .and_then(|row| row.rel_path().map(Path::to_path_buf))
        {
            self.reveal_path_in_finder(&rel, window, cx);
            return;
        }
        if let Some(rel) = self.active_note_rel_path(cx) {
            self.reveal_path_in_finder(&rel, window, cx);
        } else if self.vault.is_some() {
            self.reveal_path_in_finder(Path::new(""), window, cx);
        }
    }

    fn on_duplicate_note(
        &mut self,
        _: &DuplicateNote,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let target = if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            match self.file_tree.selected_row() {
                Some(FileTreeRow::File { rel_path, .. }) => Some(rel_path.clone()),
                _ => None,
            }
        } else {
            self.active_note_rel_path(cx)
        };
        if let Some(rel) = target
            && let Err(err) = self.duplicate_file_path(&rel, window, cx)
        {
            self.show_error_toast(err, window, cx);
        }
    }

    fn on_copy_relative_path(
        &mut self,
        _: &CopyRelativePath,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let target = if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            self.file_tree
                .selected_row()
                .and_then(|row| row.rel_path().map(Path::to_path_buf))
        } else {
            self.active_note_rel_path(cx)
        };
        if let Some(rel) = target {
            self.copy_relative_path(&rel, window, cx);
        }
    }

    fn on_copy_link(&mut self, _: &CopyLink, window: &mut Window, cx: &mut Context<Self>) {
        let target = if self.sidebar_open && self.file_tree_focus.is_focused(window) {
            match self.file_tree.selected_row() {
                Some(FileTreeRow::File { rel_path, .. }) => Some(rel_path.clone()),
                _ => None,
            }
        } else {
            self.active_note_rel_path(cx)
        };
        if let Some(rel) = target {
            self.copy_note_link(&rel, window, cx);
        }
    }

    fn on_reopen_closed_tab(
        &mut self,
        _: &ReopenClosedTab,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.reopen_closed_tab(window, cx);
    }

    fn on_next_tab(&mut self, _: &NextTab, window: &mut Window, cx: &mut Context<Self>) {
        let _ = self.next_tab(window, cx);
    }

    fn on_prev_tab(&mut self, _: &PrevTab, window: &mut Window, cx: &mut Context<Self>) {
        let _ = self.prev_tab(window, cx);
    }

    fn on_switch_to_tab_1(
        &mut self,
        _: &SwitchToTab1,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(0, window, cx);
    }

    fn on_switch_to_tab_2(
        &mut self,
        _: &SwitchToTab2,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(1, window, cx);
    }

    fn on_switch_to_tab_3(
        &mut self,
        _: &SwitchToTab3,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(2, window, cx);
    }

    fn on_switch_to_tab_4(
        &mut self,
        _: &SwitchToTab4,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(3, window, cx);
    }

    fn on_switch_to_tab_5(
        &mut self,
        _: &SwitchToTab5,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(4, window, cx);
    }

    fn on_switch_to_tab_6(
        &mut self,
        _: &SwitchToTab6,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(5, window, cx);
    }

    fn on_switch_to_tab_7(
        &mut self,
        _: &SwitchToTab7,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(6, window, cx);
    }

    fn on_switch_to_tab_8(
        &mut self,
        _: &SwitchToTab8,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(7, window, cx);
    }

    fn on_switch_to_tab_9(
        &mut self,
        _: &SwitchToTab9,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let _ = self.switch_to_tab(8, window, cx);
    }

    fn on_open_settings(&mut self, _: &OpenSettings, window: &mut Window, cx: &mut Context<Self>) {
        self.open_settings(window, cx);
    }

    fn on_about_anthology(
        &mut self,
        _: &AboutAnthology,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_about(window, cx);
    }

    fn on_hide_app(&mut self, _: &HideApp, _: &mut Window, cx: &mut Context<Self>) {
        cx.hide();
    }

    fn on_minimize_window(
        &mut self,
        _: &MinimizeWindow,
        window: &mut Window,
        _: &mut Context<Self>,
    ) {
        window.minimize_window();
    }

    fn on_toggle_full_screen(
        &mut self,
        _: &ToggleFullScreen,
        window: &mut Window,
        _: &mut Context<Self>,
    ) {
        window.toggle_fullscreen();
    }

    fn on_zoom_in(&mut self, _: &ZoomIn, window: &mut Window, cx: &mut Context<Self>) {
        let _ = self.zoom_in(window, cx);
    }

    fn on_zoom_out(&mut self, _: &ZoomOut, window: &mut Window, cx: &mut Context<Self>) {
        let _ = self.zoom_out(window, cx);
    }

    fn on_reset_zoom(&mut self, _: &ResetZoom, window: &mut Window, cx: &mut Context<Self>) {
        let _ = self.reset_zoom(window, cx);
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

    fn on_toggle_outline(
        &mut self,
        _: &ToggleOutline,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toggle_outline(window, cx);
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

        if self.panel_ctrl_w_pending {
            self.panel_ctrl_w_pending = false;
            if matches!(key, "q" | "c") && !mods.alt && !mods.platform {
                self.toggle_agenda(window, cx);
                cx.stop_propagation();
            }
            return;
        }

        if mods.control && !mods.alt && !mods.platform && key.eq_ignore_ascii_case("w") {
            self.panel_ctrl_w_pending = true;
            cx.stop_propagation();
            return;
        }

        if key == "escape" {
            self.toggle_agenda(window, cx);
            cx.stop_propagation();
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
                self.agenda_scroll.scroll_to_item(agenda.selected_index());
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }

        if key == "down" || (!mods.control && !mods.alt && key == "j") {
            if let Some(agenda) = self.agenda_state.as_mut() {
                agenda.move_down();
                self.agenda_scroll.scroll_to_item(agenda.selected_index());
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
                self.agenda_scroll.scroll_to_item(agenda.selected_index());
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
                    let origin = self.current_jump_origin(cx);
                    self.agenda_open = false;
                    if self.open_note_path(
                        &task.rel_path,
                        false,
                        Some(task.byte_offset),
                        window,
                        cx,
                    ) && let Some((loc, list)) = origin
                    {
                        self.push_jump_into_focused(loc, list, cx);
                    }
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

        if key == "space"
            && !mods.control
            && !mods.alt
            && !mods.shift
            && let Some(task) = self
                .agenda_state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            self.toggle_agenda_task(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
            return;
        }

        if !mods.control
            && !mods.alt
            && !mods.shift
            && key == "x"
            && let Some(task) = self
                .agenda_state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            self.cancel_agenda_task(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
            return;
        }

        if !mods.control
            && !mods.alt
            && (key == "D" || (mods.shift && key.eq_ignore_ascii_case("d")))
            && let Some(task) = self
                .agenda_state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            self.defer_agenda_task_one_day(&task.rel_path, task.byte_offset, cx);
            cx.stop_propagation();
            return;
        }

        if !mods.control
            && !mods.alt
            && !mods.shift
            && key == "d"
            && let Some(task) = self
                .agenda_state
                .as_ref()
                .and_then(AgendaState::selected_task)
        {
            let rel_path = task.rel_path;
            let offset = task.byte_offset;
            self.agenda_open = false;
            if self.open_note_path(&rel_path, false, Some(offset), window, cx)
                && let Some(editor) = self.focused_editor().cloned()
            {
                editor.update(cx, |ed, cx| ed.open_date_popover(cx));
            }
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

        if self.panel_ctrl_w_pending {
            self.panel_ctrl_w_pending = false;
            if !mods.alt && !mods.platform {
                match key {
                    "h" => {
                        self.focus_current(window, cx);
                        cx.stop_propagation();
                    }
                    "l" if self.versions_panel_open => {
                        window.focus(&self.versions_panel_focus);
                        cx.stop_propagation();
                    }
                    "q" | "c" => {
                        self.backlinks_open = false;
                        self.focus_current(window, cx);
                        cx.stop_propagation();
                        cx.notify();
                    }
                    _ => {}
                }
            }
            return;
        }

        if mods.control && !mods.alt && !mods.platform && key.eq_ignore_ascii_case("w") {
            self.panel_ctrl_w_pending = true;
            cx.stop_propagation();
            return;
        }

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
            self.backlinks_scroll
                .scroll_to_item(self.backlinks_state.selected_index());
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" || (!mods.control && !mods.alt && key == "j") {
            self.backlinks_state.move_down();
            self.backlinks_scroll
                .scroll_to_item(self.backlinks_state.selected_index());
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
            self.backlinks_scroll
                .scroll_to_item(self.backlinks_state.selected_index());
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
            "file.new" => {
                self.create_new_note(window, cx);
                return;
            }
            "file.new_folder" => {
                self.create_new_folder(window, cx);
                return;
            }
            "file.delete" => {
                self.on_delete_entry(&DeleteEntry, window, cx);
                return;
            }
            "file.reveal_in_finder" => {
                self.on_reveal_in_finder(&RevealInFinder, window, cx);
                return;
            }
            "file.duplicate" => {
                self.on_duplicate_note(&DuplicateNote, window, cx);
                return;
            }
            "file.copy_path" => {
                self.on_copy_relative_path(&CopyRelativePath, window, cx);
                return;
            }
            "file.copy_link" => {
                self.on_copy_link(&CopyLink, window, cx);
                return;
            }
            "settings.open" => {
                self.open_settings(window, cx);
                return;
            }
            "view.zoom_in" => {
                let _ = self.zoom_in(window, cx);
                return;
            }
            "view.zoom_out" => {
                let _ = self.zoom_out(window, cx);
                return;
            }
            "view.zoom_reset" => {
                let _ = self.reset_zoom(window, cx);
                return;
            }
            "view.toggle_vim" => {
                self.toggle_global_vim(window, cx);
                return;
            }
            "tab.next" => {
                let _ = self.next_tab(window, cx);
                return;
            }
            "tab.prev" => {
                let _ = self.prev_tab(window, cx);
                return;
            }
            "tab.reopen_closed" => {
                let _ = self.reopen_closed_tab(window, cx);
                return;
            }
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
            "vault.picker" => {
                self.open_vault_picker(window, cx);
                return;
            }
            "link.insert" => {
                self.open_link_picker(window, cx);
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
                    } else if let Some(title) =
                        state.selected_create_note_title().map(str::to_owned)
                        && let Some(root) = self.vault.as_ref().map(|v| v.root().to_path_buf())
                    {
                        match create_note_in_folder(&root, Path::new(""), &title) {
                            Ok(created) => {
                                self.file_tree.refresh(self.vault.as_deref());
                                self.open_note_path(&created.rel_path, split, None, window, cx);
                            }
                            Err(err) => {
                                self.show_error_toast(err.to_string(), window, cx);
                                self.focus_current(window, cx);
                                cx.notify();
                            }
                        }
                    } else {
                        self.focus_current(window, cx);
                        cx.notify();
                    }
                }
                QuickOpenMode::Commands => {
                    self.focus_current(window, cx);
                    if let Some(name) = state.selected_command().cloned() {
                        self.record_recent_command(name.clone());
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
            ModalOverlay::ConfirmTrash(state) => {
                self.modal = Some(ModalOverlay::ConfirmTrash(state));
                if let Err(err) = self.confirm_trash_execute(window, cx) {
                    self.show_error_toast(err, window, cx);
                }
            }
            ModalOverlay::Settings | ModalOverlay::About => {
                self.restore_modal_return_focus(window, cx);
                cx.notify();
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
            } else if mods.platform && (key.eq_ignore_ascii_case("d") || key == "backspace") {
                self.confirm_close_discard(window, cx);
                cx.stop_propagation();
            }
            return;
        }

        if matches!(self.modal, Some(ModalOverlay::ConfirmTrash(_))) {
            if key == "escape" {
                self.confirm_trash_cancel(window, cx);
                cx.stop_propagation();
            } else if key == "enter" {
                if let Err(err) = self.confirm_trash_execute(window, cx) {
                    self.show_error_toast(err, window, cx);
                }
                cx.stop_propagation();
            }
            return;
        }

        if matches!(
            self.modal,
            Some(ModalOverlay::Settings | ModalOverlay::About)
        ) {
            if key == "escape" {
                self.close_modal(window, cx);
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

        self.reset_modal_blink(window, cx);

        if !mods.platform && (key == "up" || (mods.control && matches!(key, "p" | "k"))) {
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_up(),
                    ModalOverlay::FullTextSearch(state) => state.move_up(),
                    ModalOverlay::LinkPicker(state) => state.move_up(),
                    ModalOverlay::RenameNote(_)
                    | ModalOverlay::ConfirmCloseTab(_)
                    | ModalOverlay::ConfirmTrash(_)
                    | ModalOverlay::Settings
                    | ModalOverlay::About => {}
                }
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if !mods.platform && (key == "down" || (mods.control && matches!(key, "n" | "j"))) {
            if let Some(modal) = self.modal.as_mut() {
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_down(),
                    ModalOverlay::FullTextSearch(state) => state.move_down(),
                    ModalOverlay::LinkPicker(state) => state.move_down(),
                    ModalOverlay::RenameNote(_)
                    | ModalOverlay::ConfirmCloseTab(_)
                    | ModalOverlay::ConfirmTrash(_)
                    | ModalOverlay::Settings
                    | ModalOverlay::About => {}
                }
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if mods.alt && !mods.platform && key.eq_ignore_ascii_case("c") {
            let guard = self
                .search_index
                .as_ref()
                .and_then(|index| index.lock().ok());
            if let Some(ModalOverlay::FullTextSearch(state)) = self.modal.as_mut() {
                state.toggle_case_sensitive(guard.as_deref());
                cx.stop_propagation();
                cx.notify();
                return;
            }
        }

        let text_input = if !mods.control && !mods.alt && !mods.platform {
            printable_input(keystroke)
        } else {
            None
        };
        let clipboard_text = if mods.platform && key.eq_ignore_ascii_case("v") {
            cx.read_from_clipboard().and_then(|item| item.text())
        } else {
            None
        };
        let mut copied: Option<String> = None;
        let outcome = self.modal_input.handle_key_edit(
            key,
            mods.platform,
            mods.alt,
            mods.control,
            mods.shift,
            text_input.as_deref(),
            || clipboard_text,
            |s| copied = Some(s),
        );
        if let Some(s) = copied {
            cx.write_to_clipboard(ClipboardItem::new_string(s));
        }
        match outcome {
            LineEditOutcome::Changed => {
                let updated = self.modal_input.text().to_owned();
                let guard = self
                    .search_index
                    .as_ref()
                    .and_then(|index| index.lock().ok());
                if let Some(modal) = self.modal.as_mut() {
                    match modal {
                        ModalOverlay::QuickOpen(state) => state.set_query(updated),
                        ModalOverlay::FullTextSearch(state) => {
                            state.set_query(updated, guard.as_deref())
                        }
                        ModalOverlay::LinkPicker(state) => state.set_query(updated),
                        ModalOverlay::RenameNote(state) => state.set_query(updated),
                        ModalOverlay::ConfirmCloseTab(_)
                        | ModalOverlay::ConfirmTrash(_)
                        | ModalOverlay::Settings
                        | ModalOverlay::About => {}
                    }
                }
                cx.stop_propagation();
                cx.notify();
            }
            LineEditOutcome::Copied => {
                cx.stop_propagation();
            }
            LineEditOutcome::Ignored => {}
        }
    }

    fn on_modal_scroll_wheel(
        &mut self,
        event: &ScrollWheelEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        cx.stop_propagation();
        let delta = event.delta.pixel_delta(px(MODAL_ROW_H));
        self.modal_scroll_accum += -f32::from(delta.y);
        let step_px = MODAL_ROW_H * 0.6;
        let mut changed = false;
        if let Some(modal) = self.modal.as_mut() {
            while self.modal_scroll_accum >= step_px {
                self.modal_scroll_accum -= step_px;
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_down(),
                    ModalOverlay::FullTextSearch(state) => state.move_down(),
                    ModalOverlay::LinkPicker(state) => state.move_down(),
                    ModalOverlay::RenameNote(_)
                    | ModalOverlay::ConfirmCloseTab(_)
                    | ModalOverlay::ConfirmTrash(_)
                    | ModalOverlay::Settings
                    | ModalOverlay::About => break,
                }
                changed = true;
            }
            while self.modal_scroll_accum <= -step_px {
                self.modal_scroll_accum += step_px;
                match modal {
                    ModalOverlay::QuickOpen(state) => state.move_up(),
                    ModalOverlay::FullTextSearch(state) => state.move_up(),
                    ModalOverlay::LinkPicker(state) => state.move_up(),
                    ModalOverlay::RenameNote(_)
                    | ModalOverlay::ConfirmCloseTab(_)
                    | ModalOverlay::ConfirmTrash(_)
                    | ModalOverlay::Settings
                    | ModalOverlay::About => break,
                }
                changed = true;
            }
        }
        if changed {
            cx.notify();
        }
    }

    fn note_id_for_path(&mut self, path: &Path) -> NoteId {
        let canonical = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
        if let Some(&id) = self.note_ids.get(&canonical) {
            return id;
        }
        let id = NoteId(self.next_note_id);
        self.next_note_id += 1;
        self.note_ids.insert(canonical.clone(), id);
        self.note_paths.insert(id, canonical);
        id
    }

    fn current_jump_origin(&self, cx: &App) -> Option<(Location, anthology_vim::JumpList)> {
        let editor = self.focused_editor()?;
        let ed = editor.read(cx);
        let loc = Location {
            note: ed.note_id(),
            offset: ed.note().text().cursor_offset(),
        };
        let list = ed.vim().engine().jumplist().clone();
        Some((loc, list))
    }

    fn push_jump_into_focused(
        &self,
        origin: Location,
        mut list: anthology_vim::JumpList,
        cx: &mut Context<Self>,
    ) {
        list.push(origin);
        if let Some(editor) = self.focused_editor().cloned() {
            editor.update(cx, |ed, _| {
                *ed.vim_mut().engine_mut().jumplist_mut() = list;
            });
        }
    }

    fn sync_jumplist_into_focused(&self, list: anthology_vim::JumpList, cx: &mut Context<Self>) {
        if let Some(editor) = self.focused_editor().cloned() {
            editor.update(cx, |ed, _| {
                *ed.vim_mut().engine_mut().jumplist_mut() = list;
            });
        }
    }

    fn make_tab(&mut self, note: NoteView, window: &mut Window, cx: &mut Context<Self>) -> Tab {
        let vault_root = self.vault.as_ref().map(|v| v.root().to_path_buf());
        let today_override = self.today_override;
        let theme = self.theme.clone();
        let autosave_delay = self.autosave_delay;
        let inherit_vim = self.settings.vim_enabled
            || self
                .focused_editor()
                .is_some_and(|ed| ed.read(cx).vim().is_enabled());
        let line_numbers = self.settings.line_numbers;
        let show_outline = self.settings.show_outline;
        let assigned_id = note
            .text()
            .file_path()
            .map(|p| self.note_id_for_path(p))
            .unwrap_or_else(|| {
                let id = NoteId(self.next_note_id);
                self.next_note_id += 1;
                id
            });
        let editor = cx.new(|cx| {
            let mut view = EditorView::new(note, cx);
            view.set_theme(theme, cx);
            view.set_autosave_delay(autosave_delay);
            view.set_note_id(assigned_id);
            if inherit_vim {
                view.set_vim_enabled(true, cx);
            }
            view.set_line_numbers(line_numbers, cx);
            view.set_outline_enabled(show_outline, cx);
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
                let vault_root = self.vault.as_ref().map(|v| v.root().to_path_buf());
                let saved_path = {
                    editor
                        .read(cx)
                        .note()
                        .text()
                        .file_path()
                        .map(Path::to_path_buf)
                };
                if let (Some(vault_root), Some(path)) = (vault_root, saved_path) {
                    if let Some(rel) = vault_relative_path(&vault_root, &path) {
                        let need_body =
                            self.agenda_state.is_some() || self.backlinks_index.is_some();
                        let need_search =
                            self.search_index.is_some() || self.search_index_task.is_some();
                        let (body_opt, search_payload) = if need_body || need_search {
                            let ed = editor.read(cx);
                            let text_state = ed.note().text();
                            let body_opt = need_body.then(|| text_state.text());
                            let search_payload = if need_search {
                                text_state
                                    .content()
                                    .zip(text_state.disk_hash())
                                    .map(|(content, disk_hash)| (content.to_bytes(), disk_hash))
                            } else {
                                None
                            };
                            (body_opt, search_payload)
                        } else {
                            (None, None)
                        };
                        if let Some(body) = body_opt {
                            if let Some(agenda) = self.agenda_state.as_mut() {
                                agenda.refresh_file_from_text(&rel, &body);
                            }
                            if let Some(backlinks) = self.backlinks_index.as_mut() {
                                backlinks.upsert_file_text(&rel, &body);
                            }
                        }
                        if let Some((bytes, disk_hash)) = search_payload {
                            self.pending_search_ops.push(SearchIndexOp::Upsert {
                                rel,
                                bytes,
                                disk_hash,
                            });
                            self.spawn_background_search_ops(cx);
                        }
                    }
                    if let Some(rel) = Self::vault_rel_path(&vault_root, &path)
                        && self.snapshots.is_some()
                    {
                        self.pending_snapshot_dirty.push(rel);
                        self.spawn_background_snapshot(cx);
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
            EditorEvent::JumpRequested(loc) => {
                let source_list = editor.read(cx).vim().engine().jumplist().clone();
                if let Some(path) = self.note_paths.get(&loc.note).cloned()
                    && self.open_note_path(&path, false, Some(loc.offset), window, cx)
                {
                    self.sync_jumplist_into_focused(source_list, cx);
                }
            }
            EditorEvent::OpenFileRequested { path, split } => {
                self.execute_ex_open_file(path, *split, window, cx);
            }
            EditorEvent::LinkClicked { destination, split } => match destination {
                LinkDestination::External(url) => {
                    self.open_external_url(url, window, cx);
                }
                LinkDestination::Note(target) => {
                    self.open_note_link_target(target, *split, window, cx);
                }
            },
            EditorEvent::Action(action) => match action {
                CommandAction::NewNote => {
                    self.create_new_note(window, cx);
                }
                CommandAction::NewFolder => {
                    self.create_new_folder(window, cx);
                }
                CommandAction::DeleteEntry => {
                    self.on_delete_entry(&DeleteEntry, window, cx);
                }
                CommandAction::RevealInFinder => {
                    self.on_reveal_in_finder(&RevealInFinder, window, cx);
                }
                CommandAction::DuplicateNote => {
                    self.on_duplicate_note(&DuplicateNote, window, cx);
                }
                CommandAction::CopyRelativePath => {
                    self.on_copy_relative_path(&CopyRelativePath, window, cx);
                }
                CommandAction::CopyLink => {
                    self.on_copy_link(&CopyLink, window, cx);
                }
                CommandAction::OpenSettings => {
                    self.open_settings(window, cx);
                }
                CommandAction::ZoomIn => {
                    let _ = self.zoom_in(window, cx);
                }
                CommandAction::ZoomOut => {
                    let _ = self.zoom_out(window, cx);
                }
                CommandAction::ResetZoom => {
                    let _ = self.reset_zoom(window, cx);
                }
                CommandAction::NextTab => {
                    let _ = self.next_tab(window, cx);
                }
                CommandAction::PrevTab => {
                    let _ = self.prev_tab(window, cx);
                }
                CommandAction::ReopenClosedTab => {
                    let _ = self.reopen_closed_tab(window, cx);
                }
                CommandAction::OpenFileFinder => {
                    self.open_quick_open(QuickOpenMode::Files, window, cx);
                }
                CommandAction::OpenCommandPalette => {
                    self.open_quick_open(QuickOpenMode::Commands, window, cx);
                }
                CommandAction::OpenFullTextSearch => self.open_full_text_search(window, cx),
                CommandAction::OpenVaultPicker => self.open_vault_picker(window, cx),
                CommandAction::OpenLinkPicker => self.open_link_picker(window, cx),
                CommandAction::RenameNote => self.open_rename_modal(window, cx),
                CommandAction::ToggleSidebar => self.toggle_sidebar(window, cx),
                CommandAction::RevealCurrentNote => {
                    self.reveal_current_note(window, cx);
                }
                CommandAction::ToggleTheme => self.toggle_theme(window, cx),
                CommandAction::ToggleAgenda => self.toggle_agenda(window, cx),
                CommandAction::ToggleBacklinks => self.toggle_backlinks(window, cx),
                CommandAction::ToggleOutline => self.toggle_outline(window, cx),
                CommandAction::SplitRight => self.on_split_right(&SplitRight, window, cx),
                CommandAction::ToggleVersions => self.toggle_versions_panel(window, cx),
                CommandAction::ImportVimConfig => {
                    let _ = self.import_vim_config_from(None, None, window, cx);
                }
                CommandAction::FollowLink { split } => {
                    self.follow_link_under_cursor(*split, window, cx);
                }
                CommandAction::OpenExternalUrl => {
                    self.open_external_url_under_cursor(window, cx);
                }
                CommandAction::WindowFocusLeft => self.focus_pane_direction(-1, window, cx),
                CommandAction::WindowFocusRight => self.focus_pane_direction(1, window, cx),
                CommandAction::WindowFocusUp => self.focus_pane_direction(-1, window, cx),
                CommandAction::WindowFocusDown => self.focus_pane_direction(1, window, cx),
                CommandAction::WindowFocusNext => self.cycle_pane_focus(window, cx),
                CommandAction::OpenDatePopover
                | CommandAction::OpenFind
                | CommandAction::OpenFindReplace
                | CommandAction::ToggleVim
                | CommandAction::ToggleSourceMode
                | CommandAction::CloseTab
                | CommandAction::ForceCloseTab => {}
            },
            EditorEvent::EscapeUnhandled => {
                self.exit_version_preview(window, cx);
            }
        }
    }

    pub fn execute_ex_open_file(
        &mut self,
        raw_path: &str,
        split: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            self.show_error_toast("No vault open", window, cx);
            return false;
        };
        let current_note = self
            .focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf));
        let rel = match resolve_ex_edit_path(&vault_root, current_note.as_deref(), raw_path) {
            Ok(rel) => rel,
            Err(err) => {
                self.show_error_toast(format!("Cannot open {raw_path}: {err}"), window, cx);
                return false;
            }
        };
        let origin = self.current_jump_origin(cx);
        let full = vault_root.join(&rel);
        let opened = if full.exists() {
            self.open_note_path(&rel, split, None, window, cx)
        } else {
            let state = EditorState::new_uncreated_file(full);
            let tab = self.make_tab(NoteView::open(state), window, cx);
            self.trigger_snapshot_if_dirty(None, cx);
            self.version_preview = None;
            self.agenda_open = false;
            if split && self.workspace.focused_tab().is_some() {
                self.workspace.split_right(move |_| tab);
            } else {
                self.workspace.open_tab(tab);
            }
            self.refresh_backlinks_for_active(cx);
            self.focus_current(window, cx);
            self.save_session(cx);
            cx.notify();
            true
        };
        if opened && let Some((loc, list)) = origin {
            self.push_jump_into_focused(loc, list, cx);
        }
        opened
    }

    pub fn import_vim_config_from(
        &mut self,
        source: Option<&Path>,
        config_path: Option<&Path>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<Vec<String>, String> {
        let candidates: Vec<PathBuf> = if let Some(path) = source {
            vec![path.to_path_buf()]
        } else if let Some(home) = env::var_os("HOME") {
            let h = PathBuf::from(home);
            vec![h.join(".vimrc"), h.join(".ideavimrc")]
        } else {
            Vec::new()
        };
        let Some(found) = candidates.into_iter().find(|p| p.is_file()) else {
            let msg = "No ~/.vimrc or ~/.ideavimrc found".to_owned();
            self.show_error_toast(msg.clone(), window, cx);
            return Err(msg);
        };
        let src = fs::read_to_string(&found).map_err(|err| {
            let msg = format!("Failed to read {}: {err}", found.display());
            self.show_error_toast(msg.clone(), window, cx);
            msg
        })?;
        let imported = import_vimrc(&src);
        let target_config = config_path
            .map(Path::to_path_buf)
            .or_else(crate::vim_host::VimHost::default_config_path);
        if let Some(cfg_path) = target_config {
            if let Some(parent) = cfg_path.parent() {
                fs::create_dir_all(parent).map_err(|err| {
                    let msg = format!("Failed to create {}: {err}", parent.display());
                    self.show_error_toast(msg.clone(), window, cx);
                    msg
                })?;
            }
            fs::write(&cfg_path, imported.toml.as_bytes()).map_err(|err| {
                let msg = format!("Failed to write {}: {err}", cfg_path.display());
                self.show_error_toast(msg.clone(), window, cx);
                msg
            })?;
        }
        for pane in self.workspace.panes() {
            for tab in pane.tabs() {
                tab.editor.update(cx, |ed, cx| {
                    let was_enabled = ed.vim().is_enabled();
                    let _ = ed.vim_mut().reload_toml(&imported.toml);
                    if was_enabled && !ed.vim().is_enabled() {
                        ed.set_vim_enabled(true, cx);
                    }
                    cx.notify();
                });
            }
        }
        let name = found
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| "vimrc".to_owned());
        let summary = if imported.warnings.is_empty() {
            format!("Imported {name}")
        } else {
            format!("Imported {name} ({} warnings)", imported.warnings.len())
        };
        self.show_toast(summary, window, cx);
        Ok(imported.warnings)
    }

    pub fn follow_link_under_cursor(
        &mut self,
        split: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(editor) = self.focused_editor().cloned() else {
            return false;
        };
        let (text, doc, caret) = {
            let ed = editor.read(cx);
            let note = ed.note().text();
            let text = note.text();
            let doc = anthology_parse::parse(&text);
            (text, doc, note.cursor_offset())
        };
        let Some(link) = find_link_at_caret(&text, &doc, caret) else {
            self.show_error_toast("No link under cursor", window, cx);
            return false;
        };
        if is_external_url(&link.target) {
            self.show_error_toast("Use gx to open external URLs", window, cx);
            return false;
        }
        self.open_note_link_target(&link.target, split, window, cx)
    }

    pub fn open_note_link_target(
        &mut self,
        raw_target: &str,
        split: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let current_path = self
            .focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf));
        let target_no_frag = raw_target
            .split('#')
            .next()
            .unwrap_or("")
            .replace("%20", " ");
        let trimmed = target_no_frag.trim();
        if trimmed.is_empty() {
            return false;
        }
        let candidate_raw = if trimmed.ends_with(".md") {
            trimmed.to_owned()
        } else {
            format!("{trimmed}.md")
        };
        let Some(vault_root) = self.vault.as_ref().map(|v| v.root().to_path_buf()) else {
            return false;
        };
        let rel_candidate = if candidate_raw.starts_with("./") || candidate_raw.starts_with("../") {
            resolve_ex_edit_path(&vault_root, current_path.as_deref(), &candidate_raw)
        } else {
            let by_sibling = current_path
                .as_deref()
                .and_then(|p| vault_relative_path(&vault_root, p))
                .and_then(|rel| rel.parent().map(|dir| dir.join(&candidate_raw)))
                .filter(|rel| vault_root.join(rel).is_file());
            if let Some(rel) = by_sibling {
                Ok(rel)
            } else {
                resolve_ex_edit_path(&vault_root, current_path.as_deref(), &candidate_raw)
            }
        };
        let resolved_rel = rel_candidate
            .ok()
            .filter(|rel| vault_root.join(rel).is_file())
            .or_else(|| {
                let vault = self.vault.as_deref()?;
                let lowered = trimmed.to_ascii_lowercase();
                let needle = lowered.trim_end_matches(".md");
                collect_vault_notes(vault)
                    .into_iter()
                    .find(|entry| {
                        entry.title.to_ascii_lowercase() == needle
                            || entry.display.to_ascii_lowercase() == needle
                    })
                    .map(|entry| entry.path)
            });
        let Some(rel) = resolved_rel else {
            self.show_error_toast(format!("Missing note: {candidate_raw}"), window, cx);
            return false;
        };
        let origin = self.current_jump_origin(cx);
        let opened = self.open_note_path(&rel, split, None, window, cx);
        if opened && let Some((loc, list)) = origin {
            self.push_jump_into_focused(loc, list, cx);
        }
        opened
    }

    pub fn open_external_url(
        &mut self,
        url: &str,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<String> {
        let url = url.to_owned();
        self.last_external_url = Some(url.clone());
        if !self.suppress_external_open
            && let Err(err) = Command::new("open").arg(&url).spawn()
        {
            self.show_error_toast(format!("Failed to open {url}: {err}"), window, cx);
            return None;
        }
        self.show_toast(format!("Opened {url}"), window, cx);
        Some(url)
    }

    pub fn open_external_url_under_cursor(
        &mut self,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Option<String> {
        let editor = self.focused_editor()?.clone();
        let (text, doc, caret) = {
            let ed = editor.read(cx);
            let note = ed.note().text();
            let text = note.text();
            let doc = anthology_parse::parse(&text);
            (text, doc, note.cursor_offset())
        };
        let Some(url) = find_external_url_at_caret(&text, &doc, caret) else {
            self.show_error_toast("No external URL under cursor", window, cx);
            return None;
        };
        self.open_external_url(&url, window, cx)
    }

    pub fn focus_pane_direction(
        &mut self,
        delta: isize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let pane_count = self.workspace.panes().len();
        let current = self.workspace.focused_pane();
        if delta < 0 {
            if current > 0 {
                self.workspace.focus_pane(current - 1);
                self.focus_current(window, cx);
                cx.notify();
            } else if self.sidebar_open {
                window.focus(&self.file_tree_focus);
                cx.notify();
            }
        } else if delta > 0 {
            if current + 1 < pane_count {
                self.workspace.focus_pane(current + 1);
                self.focus_current(window, cx);
                cx.notify();
            } else if self.is_backlinks_panel_visible() {
                window.focus(&self.backlinks_focus);
                cx.notify();
            } else if self.is_versions_panel_visible() {
                window.focus(&self.versions_panel_focus);
                cx.notify();
            }
        }
    }

    pub fn cycle_pane_focus(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let pane_count = self.workspace.panes().len();
        if pane_count == 0 {
            return;
        }
        let next = (self.workspace.focused_pane() + 1) % pane_count;
        self.workspace.focus_pane(next);
        self.focus_current(window, cx);
        cx.notify();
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
                    self.capture_modal_return_focus(window);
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

    fn open_non_markdown_file(
        &mut self,
        rel_path: &Path,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let Some(vault) = self.vault.as_ref() else {
            return;
        };
        let abs = vault.root().join(rel_path);
        if let Err(err) = Command::new("open").arg(abs).spawn() {
            self.show_error_toast(format!("Could not open file: {err}"), window, cx);
        }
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
                    && let Err(err) = self.rename_entry_inline(
                        &rename.rel_path,
                        rename.is_folder,
                        rename.is_markdown,
                        &rename.text,
                        window,
                        cx,
                    )
                {
                    self.show_error_toast(err.to_string(), window, cx);
                }
                cx.stop_propagation();
                cx.notify();
                return;
            }
            let text_input = if !mods.control && !mods.alt && !mods.platform {
                printable_input(keystroke)
            } else {
                None
            };
            let clipboard_text = if mods.platform && key.eq_ignore_ascii_case("v") {
                cx.read_from_clipboard().and_then(|item| item.text())
            } else {
                None
            };
            let mut copied: Option<String> = None;
            let outcome = if let Some(rename) = self.file_tree.inline_rename_mut() {
                rename.handle_key_edit(
                    key,
                    mods.platform,
                    mods.alt,
                    mods.control,
                    mods.shift,
                    text_input.as_deref(),
                    || clipboard_text,
                    |s| copied = Some(s),
                )
            } else {
                LineEditOutcome::Ignored
            };
            if let Some(s) = copied {
                cx.write_to_clipboard(ClipboardItem::new_string(s));
            }
            if outcome != LineEditOutcome::Ignored {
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

        if mods.platform && mods.shift && key.eq_ignore_ascii_case("n") {
            let folder = self.file_tree.target_folder_for_new_note();
            self.new_folder_in_folder(&folder, window, cx);
            cx.stop_propagation();
            return;
        }

        if mods.platform && key == "backspace" {
            match self.file_tree.selected_row().cloned() {
                Some(FileTreeRow::Folder { rel_path, .. }) => {
                    self.request_trash_entry(rel_path, true, window, cx);
                    cx.stop_propagation();
                    return;
                }
                Some(FileTreeRow::File { rel_path, .. }) => {
                    self.request_trash_entry(rel_path, false, window, cx);
                    cx.stop_propagation();
                    return;
                }
                _ => {}
            }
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
                    self.open_non_markdown_file(&rel_path, window, cx);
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
            if let Some(ix) = self.file_tree.selected_index() {
                self.file_tree_scroll.scroll_to_item(ix);
            }
            cx.stop_propagation();
            cx.notify();
            return;
        }

        if key == "down" {
            self.file_tree.move_down();
            if let Some(ix) = self.file_tree.selected_index() {
                self.file_tree_scroll.scroll_to_item(ix);
            }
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
            let is_deleted = editor.note().text().is_deleted_on_disk();
            if is_deleted {
                editor.state().set_status_message(DELETED_CLOSE);
            } else if let Some(message) = refused_close_message(closing, editor.vim().is_enabled())
            {
                editor.state().set_status_message(message);
            }
            cx.notify();
        });
        cx.notify();
    }

    pub fn request_close_tab(
        &mut self,
        pane: usize,
        index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(closing) = self.closing_tab(pane, index, cx) {
            self.close(closing, window, cx);
        }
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
        if let Some(closed) = self.workspace.close_tab(pane, index) {
            if let Some(path) = closed
                .editor
                .read(cx)
                .note()
                .text()
                .file_path()
                .map(Path::to_path_buf)
            {
                self.closed_tabs.retain(|p| p != &path);
                self.closed_tabs.push(path);
                if self.closed_tabs.len() > MAX_CLOSED_TABS {
                    let overflow = self.closed_tabs.len() - MAX_CLOSED_TABS;
                    self.closed_tabs.drain(0..overflow);
                }
            }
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

    fn record_recent_command(&mut self, name: CommandName) {
        self.recent_commands.retain(|existing| existing != &name);
        self.recent_commands.insert(0, name);
        self.recent_commands.truncate(5);
    }

    fn render_tab_item(
        &self,
        pane: usize,
        index: usize,
        tab: &Tab,
        is_active: bool,
        pane_focused: bool,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let editor = tab.editor.read(cx);
        let (title, dirty, is_non_utf8, is_downloading) = {
            let text = editor.note().text();
            (
                tab_title(text.file_path()),
                text.is_dirty(),
                text.is_non_utf8(),
                matches!(
                    text.download_state(),
                    Some(DownloadState::Downloading { .. })
                ),
            )
        };
        let target = tab.editor.clone();
        let close_target = tab.editor.clone();
        let group_name = SharedString::from(format!("tab-group-{pane}-{index}"));
        let marker = if is_downloading {
            div()
                .id(("tab-downloading", pane * 1024 + index))
                .flex_none()
                .w(px(TAB_DOWNLOAD_RING))
                .h(px(TAB_DOWNLOAD_RING))
                .rounded_full()
                .border_2()
                .border_color(theme.accent)
                .tooltip(a11y_tooltip(LABEL_TAB_DOWNLOADING, theme.clone()))
        } else if dirty {
            div()
                .id(("tab-dirty", pane * 1024 + index))
                .relative()
                .flex()
                .flex_none()
                .items_center()
                .justify_center()
                .w(px(16.0))
                .h(px(16.0))
                .rounded(px(4.0))
                .cursor_pointer()
                .hover(move |s| s.bg(hover_bg))
                .tooltip(a11y_tooltip(LABEL_CLOSE_DIRTY_TAB, theme.clone()))
                .child(
                    div()
                        .w(px(6.0))
                        .h(px(6.0))
                        .rounded_full()
                        .bg(theme.text_muted)
                        .group_hover(group_name.clone(), |s| s.opacity(0.0)),
                )
                .child(
                    div()
                        .absolute()
                        .inset_0()
                        .flex()
                        .items_center()
                        .justify_center()
                        .opacity(0.0)
                        .group_hover(group_name.clone(), |s| s.opacity(1.0))
                        .child(Icon::Close.render(11.0, theme.text_muted)),
                )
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
                .id(("tab-close", pane * 1024 + index))
                .flex()
                .flex_none()
                .items_center()
                .justify_center()
                .w(px(16.0))
                .h(px(16.0))
                .rounded(px(4.0))
                .cursor_pointer()
                .when(!is_active, |el| {
                    el.opacity(0.0)
                        .group_hover(group_name.clone(), |s| s.opacity(1.0))
                })
                .hover(move |s| s.bg(hover_bg))
                .child(Icon::Close.render(11.0, theme.text_muted))
                .tooltip(a11y_tooltip(LABEL_CLOSE_TAB, theme.clone()))
                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                .on_click(cx.listener(move |this, _, window, cx| {
                    cx.stop_propagation();
                    if let Some((pane, index)) =
                        this.workspace.position_of(|tab| tab.editor == close_target)
                    {
                        this.request_close_tab(pane, index, window, cx);
                    }
                }))
        };
        let tab_text_hover = theme.text;
        let mid_target = tab.editor.clone();
        let right_target = tab.editor.clone();
        let drop_target = tab.editor.clone();
        let drag_payload = DraggedTab {
            pane,
            editor: tab.editor.clone(),
            title: title.clone(),
        };
        let ghost_theme = theme.clone();
        let accent_line = theme.accent_line;
        div()
            .id(("tab", pane * 1024 + index))
            .group(group_name)
            .flex()
            .flex_row()
            .flex_shrink_0()
            .items_center()
            .gap(px(6.0))
            .h(px(TAB_H))
            .max_w(px(180.0))
            .px(px(10.0))
            .rounded(px(6.0))
            .text_size(px(12.5))
            .font_weight(FontWeight::MEDIUM)
            .cursor_pointer()
            .when(is_active && pane_focused && !is_downloading, |tab| {
                tab.bg(theme.surface)
                    .border_1()
                    .border_color(theme.border)
                    .text_color(theme.text)
            })
            .when(is_active && pane_focused && is_downloading, |tab| {
                tab.bg(theme.surface)
                    .border_1()
                    .border_color(theme.border)
                    .text_color(theme.text_muted)
            })
            .when(is_active && !pane_focused, |tab| {
                tab.bg(theme.surface_2)
                    .border_1()
                    .border_color(theme.border)
                    .text_color(theme.text_secondary)
                    .hover(move |s| s.text_color(tab_text_hover))
            })
            .when(!is_active, |tab| {
                tab.text_color(theme.text_muted)
                    .hover(move |s| s.bg(hover_bg).text_color(tab_text_hover))
            })
            .when(is_non_utf8, |tab| {
                tab.child(
                    div()
                        .id(("tab-lock", pane * 1024 + index))
                        .flex_none()
                        .child(Icon::Lock.render(12.0, theme.text_muted))
                        .tooltip(a11y_tooltip(LABEL_READ_ONLY_NON_UTF8, theme.clone())),
                )
            })
            .child(
                div()
                    .flex_1()
                    .min_w_0()
                    .overflow_hidden()
                    .whitespace_nowrap()
                    .text_ellipsis()
                    .child(SharedString::from(title)),
            )
            .child(marker)
            .on_drag(drag_payload, move |dragged, _, _, cx| {
                let title = dragged.title.clone();
                let theme = ghost_theme.clone();
                cx.new(|_| DraggedTabGhost { title, theme })
            })
            .can_drop(move |dragged, _, _| {
                dragged
                    .downcast_ref::<DraggedTab>()
                    .is_some_and(|t| t.pane == pane)
            })
            .drag_over::<DraggedTab>(move |style, _, _, _| {
                style.border_l_2().border_color(accent_line)
            })
            .on_drop(cx.listener(move |this, dragged: &DraggedTab, _, cx| {
                if dragged.pane != pane {
                    return;
                }
                if let Some((from_pane, from_idx)) = this
                    .workspace
                    .position_of(|tab| tab.editor == dragged.editor)
                    && let Some((to_pane, to_idx)) =
                        this.workspace.position_of(|tab| tab.editor == drop_target)
                    && from_pane == to_pane
                {
                    let _ = this.reorder_tab(from_pane, from_idx, to_idx, cx);
                }
            }))
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .on_mouse_down(
                MouseButton::Middle,
                cx.listener(move |this, _, window, cx| {
                    cx.stop_propagation();
                    if let Some((pane, index)) =
                        this.workspace.position_of(|tab| tab.editor == mid_target)
                    {
                        this.request_close_tab(pane, index, window, cx);
                    }
                }),
            )
            .on_mouse_down(
                MouseButton::Right,
                cx.listener(move |this, event: &gpui::MouseDownEvent, window, cx| {
                    cx.stop_propagation();
                    if let Some((pane, index)) =
                        this.workspace.position_of(|tab| tab.editor == right_target)
                    {
                        this.open_tab_context_menu(pane, index, event.position, window, cx);
                    }
                }),
            )
            .on_click(cx.listener(move |this, _, window, cx| {
                cx.stop_propagation();
                if let Some((pane, index)) = this.workspace.position_of(|tab| tab.editor == target)
                {
                    this.trigger_snapshot_if_dirty(None, cx);
                    this.version_preview = None;
                    this.agenda_open = false;
                    this.workspace.activate_tab(pane, index);
                    this.scroll_active_tab_into_view(pane);
                    this.sync_file_tree_to_active(cx);
                    if this.versions_panel_open {
                        this.refresh_versions_panel(cx);
                    }
                    this.refresh_backlinks_for_active(cx);
                    this.focus_current(window, cx);
                    this.save_session(cx);
                    cx.notify();
                }
            }))
    }

    fn render_titlebar(&self, cx: &mut Context<Self>) -> impl IntoElement + use<> {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let sidebar_open = self.sidebar_open;
        let pane_count = self.workspace.panes().len();
        let is_split = !self.agenda_open && pane_count > 1;
        let sidebar_toggle_btn = div()
            .id("titlebar-sidebar-toggle")
            .flex()
            .flex_none()
            .items_center()
            .justify_center()
            .w(px(TITLEBAR_ICON_BTN_W))
            .h(px(TAB_H))
            .when(!is_split, |btn| btn.mr(px(TITLEBAR_SIDEBAR_BTN_MR)))
            .rounded(px(6.0))
            .cursor_pointer()
            .when(sidebar_open, |btn| {
                btn.bg(theme.surface).border_1().border_color(theme.border)
            })
            .when(!sidebar_open, |btn| btn.hover(move |s| s.bg(hover_bg)))
            .child(Icon::Sidebar.render(
                15.0,
                if sidebar_open {
                    theme.text
                } else {
                    theme.text_muted
                },
            ))
            .tooltip(a11y_tooltip(
                if sidebar_open {
                    LABEL_HIDE_SIDEBAR
                } else {
                    LABEL_SHOW_SIDEBAR
                },
                theme.clone(),
            ))
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .on_click(cx.listener(|this, _, window, cx| {
                cx.stop_propagation();
                this.toggle_sidebar(window, cx);
            }));

        let mut strip = div()
            .id("workspace-titlebar")
            .relative()
            .flex()
            .flex_row()
            .items_center()
            .when(!is_split, |el| {
                el.gap(px(2.0)).pl(px(TRAFFIC_LIGHTS_W)).pr(px(TITLEBAR_PR))
            })
            .w_full()
            .h(px(TITLEBAR_H))
            .flex_none()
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
        if self.agenda_open {
            strip = strip.child(sidebar_toggle_btn);
            strip = strip.child(
                div()
                    .id("titlebar-agenda-tab")
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .h(px(TAB_H))
                    .px(px(10.0))
                    .rounded(px(6.0))
                    .bg(theme.surface)
                    .border_1()
                    .border_color(theme.border)
                    .text_size(px(12.5))
                    .font_weight(FontWeight::MEDIUM)
                    .text_color(theme.text)
                    .child(Icon::Agenda.render(13.0, theme.text_secondary))
                    .child("Agenda")
                    .child(
                        div()
                            .id("titlebar-agenda-tab-close")
                            .flex()
                            .flex_none()
                            .items_center()
                            .justify_center()
                            .w(px(16.0))
                            .h(px(16.0))
                            .rounded(px(4.0))
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .tooltip(a11y_tooltip("Close Agenda (\u{2318}J)", theme.clone()))
                            .child(Icon::Close.render(11.0, theme.text_muted))
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.toggle_agenda(window, cx);
                            })),
                    ),
            );
            let pane_ref = &self.workspace.panes()[0];
            for (index, tab) in pane_ref.tabs().iter().enumerate() {
                strip = strip.child(self.render_tab_item(0, index, tab, false, true, cx));
            }
            strip = strip.child(
                div()
                    .flex_1()
                    .h_full()
                    .window_control_area(WindowControlArea::Drag),
            );
        } else if pane_count == 1 {
            strip = strip.child(sidebar_toggle_btn);
            let pane_ref = &self.workspace.panes()[0];
            let active = pane_ref.active_index();
            let mut pane_strip = div()
                .id("titlebar-tabs-scroll-0")
                .flex()
                .flex_row()
                .items_center()
                .gap(px(2.0))
                .flex_1()
                .min_w_0()
                .h_full()
                .overflow_x_scroll()
                .track_scroll(&self.tab_scrolls[0])
                .on_scroll_wheel(cx.listener(|this, event: &ScrollWheelEvent, _, cx| {
                    let delta = event.delta.pixel_delta(px(20.0));
                    let dx = if f32::from(delta.x).abs() > f32::from(delta.y).abs() {
                        delta.x
                    } else {
                        delta.y
                    };
                    if let Some(handle) = this.tab_scrolls.first() {
                        let mut offset = handle.offset();
                        let max_x = handle.max_offset().width;
                        offset.x = (offset.x + dx).clamp(-max_x, px(0.0));
                        handle.set_offset(offset);
                        cx.notify();
                    }
                }));
            for (index, tab) in pane_ref.tabs().iter().enumerate() {
                pane_strip = pane_strip.child(self.render_tab_item(
                    0,
                    index,
                    tab,
                    active == Some(index),
                    true,
                    cx,
                ));
            }
            pane_strip = pane_strip.child(
                div()
                    .flex_1()
                    .min_w(px(16.0))
                    .h_full()
                    .window_control_area(WindowControlArea::Drag),
            );
            strip = strip.child(pane_strip);
        } else {
            let right_panel_open =
                self.is_backlinks_panel_visible() || self.is_versions_panel_visible();
            let geom = split_titlebar_geometry(sidebar_open, self.sidebar_width, right_panel_open);
            if geom.left_spacer_w > 0.0 {
                strip = strip.child(
                    div()
                        .id("titlebar-split-left-spacer")
                        .w(px(geom.left_spacer_w))
                        .h_full()
                        .flex_none()
                        .window_control_area(WindowControlArea::Drag),
                );
            }
            let focused_pane = self.workspace.focused_pane();
            let mut split_strips = div()
                .flex()
                .flex_row()
                .items_center()
                .flex_1()
                .min_w_0()
                .h_full();
            for pane in 0..pane_count {
                if pane > 0 {
                    split_strips = split_strips
                        .child(div().w(px(1.0)).h(px(18.0)).flex_none().bg(theme.border));
                }
                let pane_ref = &self.workspace.panes()[pane];
                let active = pane_ref.active_index();
                let pane_focused = pane == focused_pane;
                let pane_pl = if pane == 0 {
                    geom.first_pane_pl
                } else {
                    TITLEBAR_SPLIT_TAB_PAD
                };
                let pane_pr = if pane + 1 == pane_count {
                    geom.last_pane_pr
                } else {
                    TITLEBAR_SPLIT_TAB_PAD
                };
                let mut pane_strip = div()
                    .id(("titlebar-pane-tabs", pane))
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(2.0))
                    .flex_1()
                    .min_w_0()
                    .h_full()
                    .overflow_x_scroll()
                    .track_scroll(&self.tab_scrolls[pane])
                    .on_scroll_wheel(cx.listener(move |this, event: &ScrollWheelEvent, _, cx| {
                        let delta = event.delta.pixel_delta(px(20.0));
                        let dx = if f32::from(delta.x).abs() > f32::from(delta.y).abs() {
                            delta.x
                        } else {
                            delta.y
                        };
                        if let Some(handle) = this.tab_scrolls.get(pane) {
                            let mut offset = handle.offset();
                            let max_x = handle.max_offset().width;
                            offset.x = (offset.x + dx).clamp(-max_x, px(0.0));
                            handle.set_offset(offset);
                            cx.notify();
                        }
                    }));
                for (index, tab) in pane_ref.tabs().iter().enumerate() {
                    pane_strip = pane_strip.child(self.render_tab_item(
                        pane,
                        index,
                        tab,
                        active == Some(index),
                        pane_focused,
                        cx,
                    ));
                }
                pane_strip = pane_strip.child(
                    div()
                        .flex_1()
                        .min_w(px(16.0))
                        .h_full()
                        .window_control_area(WindowControlArea::Drag),
                );
                split_strips = split_strips.child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .flex_1()
                        .min_w_0()
                        .h_full()
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .w_full()
                                .h_full()
                                .pl(px(pane_pl))
                                .pr(px(pane_pr))
                                .child(pane_strip),
                        ),
                );
            }
            strip = strip.child(split_strips);
            if geom.right_spacer_w > 0.0 {
                strip = strip.child(
                    div()
                        .id("titlebar-split-right-spacer")
                        .w(px(geom.right_spacer_w))
                        .h_full()
                        .flex_none()
                        .window_control_area(WindowControlArea::Drag),
                );
            }
            strip = strip.child(
                div()
                    .absolute()
                    .left(px(TRAFFIC_LIGHTS_W))
                    .top_0()
                    .bottom_0()
                    .flex()
                    .items_center()
                    .child(sidebar_toggle_btn),
            );
        }

        let context_ok = self.right_panel_context_available();
        let agenda_active = self.agenda_open;
        let backlinks_active = self.backlinks_open && context_ok;
        let versions_active = self.versions_panel_open && context_ok;
        let backlinks_btn = div()
            .id("titlebar-backlinks-toggle")
            .flex()
            .flex_none()
            .items_center()
            .justify_center()
            .w(px(TITLEBAR_ICON_BTN_W))
            .h(px(TAB_H))
            .rounded(px(6.0))
            .child(Icon::Link.render(
                15.0,
                if backlinks_active {
                    theme.accent
                } else {
                    theme.text_muted
                },
            ))
            .tooltip(a11y_tooltip(
                if context_ok {
                    LABEL_TOGGLE_BACKLINKS
                } else if self.agenda_open {
                    "Backlinks unavailable in Agenda"
                } else {
                    "Open a note to view Backlinks"
                },
                theme.clone(),
            ))
            .when(context_ok, |btn| {
                btn.cursor_pointer()
                    .when(backlinks_active, |b| b.bg(theme.accent_soft))
                    .when(!backlinks_active, |b| b.hover(move |s| s.bg(hover_bg)))
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.toggle_backlinks(window, cx);
                    }))
            })
            .when(!context_ok, |btn| btn.opacity(0.35));
        let versions_btn = div()
            .id("toggle-versions-button")
            .flex()
            .flex_none()
            .items_center()
            .justify_center()
            .w(px(TITLEBAR_ICON_BTN_W))
            .h(px(TAB_H))
            .rounded(px(6.0))
            .child(Icon::History.render(
                15.0,
                if versions_active {
                    theme.accent
                } else {
                    theme.text_muted
                },
            ))
            .tooltip(a11y_tooltip(
                if context_ok {
                    LABEL_TOGGLE_VERSIONS
                } else if self.agenda_open {
                    "Versions unavailable in Agenda"
                } else {
                    "Open a note to view Previous Versions"
                },
                theme.clone(),
            ))
            .when(context_ok, |btn| {
                btn.cursor_pointer()
                    .when(versions_active, |b| b.bg(theme.accent_soft))
                    .when(!versions_active, |b| b.hover(move |s| s.bg(hover_bg)))
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.toggle_versions_panel(window, cx);
                    }))
            })
            .when(!context_ok, |btn| btn.opacity(0.35));
        let right_icons = div()
            .flex()
            .flex_row()
            .flex_none()
            .items_center()
            .gap(px(TITLEBAR_RIGHT_ICON_GAP))
            .child(
                div()
                    .id("titlebar-agenda-toggle")
                    .flex()
                    .flex_none()
                    .items_center()
                    .justify_center()
                    .w(px(TITLEBAR_ICON_BTN_W))
                    .h(px(TAB_H))
                    .rounded(px(6.0))
                    .cursor_pointer()
                    .when(agenda_active, |btn| btn.bg(theme.accent_soft))
                    .when(!agenda_active, |btn| btn.hover(move |s| s.bg(hover_bg)))
                    .child(Icon::Agenda.render(
                        15.0,
                        if agenda_active {
                            theme.accent
                        } else {
                            theme.text_muted
                        },
                    ))
                    .tooltip(a11y_tooltip(LABEL_TOGGLE_AGENDA, theme.clone()))
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.toggle_agenda(window, cx);
                    })),
            )
            .child(backlinks_btn)
            .child(versions_btn);
        if is_split {
            strip.child(
                div()
                    .absolute()
                    .right(px(TITLEBAR_PR))
                    .top_0()
                    .bottom_0()
                    .flex()
                    .items_center()
                    .child(right_icons),
            )
        } else {
            strip.child(right_icons)
        }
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

        let hover_bg = theme.hover;
        let vault_label = self
            .vault
            .as_ref()
            .map(|v| v.name().to_owned())
            .unwrap_or_else(|| "Vault".to_owned());
        let root_target_label = vault_label.clone();

        let header = div()
            .id("file-tree-header")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .h(px(34.0))
            .px(px(12.0))
            .child(
                div()
                    .flex_1()
                    .min_w_0()
                    .overflow_hidden()
                    .whitespace_nowrap()
                    .text_ellipsis()
                    .text_size(px(12.0))
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.text_secondary)
                    .child(SharedString::from(vault_label)),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .flex_none()
                    .child(
                        div()
                            .id("sidebar-all-files-toggle")
                            .flex()
                            .items_center()
                            .justify_center()
                            .w(px(22.0))
                            .h(px(22.0))
                            .rounded(px(4.0))
                            .cursor_pointer()
                            .when(show_all, |btn| btn.bg(theme.accent_soft))
                            .when(!show_all, |btn| btn.hover(move |s| s.bg(hover_bg)))
                            .child(Icon::Sliders.render(
                                13.0,
                                if show_all {
                                    theme.accent
                                } else {
                                    theme.text_muted
                                },
                            ))
                            .tooltip(a11y_tooltip(
                                if show_all {
                                    "Showing all files"
                                } else {
                                    "Showing Markdown notes"
                                },
                                theme.clone(),
                            ))
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.toggle_sidebar_all_files(cx);
                            })),
                    ),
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
            .track_scroll(&self.file_tree_scroll)
            .on_mouse_down(
                MouseButton::Right,
                cx.listener(|this, event: &gpui::MouseDownEvent, window, cx| {
                    cx.stop_propagation();
                    this.open_file_tree_empty_context_menu(event.position, window, cx);
                }),
            )
            .can_drop(|dragged, _, _| {
                dragged.downcast_ref::<DraggedNote>().is_some_and(|entry| {
                    FileTreeState::can_drop_entry_on_folder(
                        &entry.rel_path,
                        entry.is_folder,
                        Path::new(""),
                    )
                })
            })
            .on_drag_move::<DraggedNote>(cx.listener(move |this, _, _, cx| {
                if let Some(ghost) = this.tree_drag_ghost.as_ref() {
                    let target = root_target_label.clone();
                    ghost.update(cx, |g, cx| {
                        if g.target_folder.as_deref() != Some(target.as_str()) {
                            g.target_folder = Some(target);
                            cx.notify();
                        }
                    });
                }
            }))
            .on_drop(cx.listener(|this, dragged: &DraggedNote, window, cx| {
                this.tree_drag_source = None;
                this.tree_drag_ghost = None;
                this.tree_hover_expand_folder = None;
                this.tree_hover_expand_task = None;
                if let Err(err) = this.move_entry_to_folder(
                    &dragged.rel_path,
                    dragged.is_folder,
                    dragged.is_markdown,
                    Path::new(""),
                    window,
                    cx,
                ) {
                    this.show_error_toast(err.to_string(), window, cx);
                }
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
                    let is_dragging = drag_source.as_deref() == Some(rel_path.as_path());
                    let is_renaming = inline_rename
                        .as_ref()
                        .is_some_and(|r| r.rel_path == *rel_path);
                    let folder_path = rel_path.clone();
                    let click_path = rel_path.clone();
                    let right_path = rel_path.clone();
                    let drop_path = rel_path.clone();
                    let can_drop_path = rel_path.clone();
                    let hover_path = rel_path.clone();
                    let chevron_icon = if *expanded {
                        Icon::ChevronDown
                    } else {
                        Icon::ChevronRight
                    };
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT;
                    let accent_soft = theme.accent_soft;
                    let accent_line = theme.accent_line;
                    let mut folder_el = div()
                        .id(("file-tree-folder", idx))
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(5.0))
                        .h(px(TREE_ROW_H))
                        .pl(px(indent))
                        .pr(px(8.0))
                        .rounded(px(6.0))
                        .text_size(px(13.0))
                        .text_color(theme.text)
                        .cursor_pointer()
                        .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                        .when(!(is_selected && tree_focused), |el| {
                            el.hover(move |s| s.bg(hover_bg))
                        })
                        .when(is_dragging, |el| el.opacity(0.45))
                        .can_drop(move |dragged, _, _| {
                            dragged.downcast_ref::<DraggedNote>().is_some_and(|entry| {
                                FileTreeState::can_drop_entry_on_folder(
                                    &entry.rel_path,
                                    entry.is_folder,
                                    &can_drop_path,
                                )
                            })
                        })
                        .drag_over::<DraggedNote>(move |style, _, _, _| {
                            style.bg(accent_soft).border_1().border_color(accent_line)
                        })
                        .on_drag_move::<DraggedNote>(cx.listener({
                            let folder_name = name.clone();
                            move |this, _, window, cx| {
                                this.schedule_tree_hover_expand(hover_path.clone(), window, cx);
                                if let Some(ghost) = this.tree_drag_ghost.as_ref() {
                                    let target = folder_name.clone();
                                    ghost.update(cx, |g, cx| {
                                        if g.target_folder.as_deref() != Some(target.as_str()) {
                                            g.target_folder = Some(target);
                                            cx.notify();
                                        }
                                    });
                                }
                            }
                        }))
                        .on_drop(cx.listener(move |this, dragged: &DraggedNote, window, cx| {
                            this.tree_drag_source = None;
                            this.tree_drag_ghost = None;
                            this.tree_hover_expand_folder = None;
                            this.tree_hover_expand_task = None;
                            if let Err(err) = this.move_entry_to_folder(
                                &dragged.rel_path,
                                dragged.is_folder,
                                dragged.is_markdown,
                                &drop_path,
                                window,
                                cx,
                            ) {
                                this.show_error_toast(err.to_string(), window, cx);
                            }
                        }))
                        .on_mouse_down(
                            MouseButton::Right,
                            cx.listener(move |this, event: &gpui::MouseDownEvent, window, cx| {
                                cx.stop_propagation();
                                this.file_tree.select_path(&right_path);
                                window.focus(&this.file_tree_focus);
                                this.open_file_tree_folder_context_menu(
                                    right_path.clone(),
                                    event.position,
                                    window,
                                    cx,
                                );
                            }),
                        )
                        .on_click(cx.listener(move |this, _, window, cx| {
                            this.file_tree.select_path(&click_path);
                            this.file_tree
                                .toggle_folder(&folder_path, this.vault.as_deref());
                            window.focus(&this.file_tree_focus);
                            cx.notify();
                        }))
                        .child(chevron_icon.render(12.0, theme.text_muted))
                        .child(Icon::Folder.render(TREE_ICON, theme.text_muted));

                    if is_renaming {
                        let rename_el = if let Some(rename) = inline_rename.as_ref() {
                            render_line_input_text(rename.input(), theme, true, 14.0)
                        } else {
                            div()
                        };
                        folder_el = folder_el.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .overflow_hidden()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded(px(3.0))
                                .bg(theme.surface)
                                .border_1()
                                .border_color(theme.accent)
                                .text_color(theme.text)
                                .child(rename_el),
                        );
                    } else {
                        let drag_payload = DraggedNote {
                            rel_path: rel_path.clone(),
                            label: name.clone(),
                            is_folder: true,
                            is_markdown: false,
                        };
                        let ghost_theme = theme.clone();
                        let weak_view = cx.entity().downgrade();
                        folder_el = folder_el
                            .on_drag(drag_payload, move |dragged, _, _, cx| {
                                let label = dragged.label.clone();
                                let theme = ghost_theme.clone();
                                let ghost = cx.new(|_| DraggedNoteGhost {
                                    label,
                                    is_folder: true,
                                    target_folder: None,
                                    theme,
                                });
                                let ghost_ref = ghost.clone();
                                let source_path = dragged.rel_path.clone();
                                let _ = weak_view.update(cx, |this, cx| {
                                    this.tree_drag_source = Some(source_path);
                                    this.tree_drag_ghost = Some(ghost_ref);
                                    cx.notify();
                                });
                                ghost
                            })
                            .child(
                                div()
                                    .flex_1()
                                    .min_w_0()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
                                    .child(SharedString::from(name.clone())),
                            )
                            .when_some(
                                self.file_tree
                                    .folder_item_count(rel_path)
                                    .filter(|&count| count > 0),
                                |el, count| {
                                    el.child(
                                        div()
                                            .flex_none()
                                            .text_size(px(11.0))
                                            .text_color(theme.text_muted)
                                            .child(SharedString::from(count.to_string())),
                                    )
                                },
                            );
                    }
                    list = list.child(folder_el);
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
                        .gap(px(6.0))
                        .h(px(TREE_ROW_H))
                        .pl(px(indent + 17.0))
                        .pr(px(8.0))
                        .rounded(px(6.0))
                        .text_size(px(13.0))
                        .text_color(label_color)
                        .cursor_pointer()
                        .when(is_current, |el| el.font_weight(FontWeight::MEDIUM))
                        .when(is_selected && tree_focused, |el| el.bg(theme.accent_soft))
                        .when(is_current && !tree_focused, |el| el.bg(theme.hover))
                        .when(
                            !(is_selected && tree_focused) && !(is_current && !tree_focused),
                            |el| el.hover(move |s| s.bg(hover_bg)),
                        )
                        .when(is_dragging, |el| el.opacity(0.45))
                        .child(
                            (if is_md { Icon::FileText } else { Icon::File })
                                .render(TREE_ICON, icon_color),
                        );

                    if is_renaming {
                        let rename_el = if let Some(rename) = inline_rename.as_ref() {
                            render_line_input_text(rename.input(), theme, true, 14.0)
                        } else {
                            div()
                        };
                        row_el = row_el.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .overflow_hidden()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded(px(3.0))
                                .bg(theme.surface)
                                .border_1()
                                .border_color(theme.accent)
                                .text_color(theme.text)
                                .child(rename_el),
                        );
                    } else {
                        row_el = row_el.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .text_ellipsis()
                                .child(SharedString::from(display_name.clone())),
                        );
                    }

                    if !is_renaming {
                        let drag_payload = DraggedNote {
                            rel_path: rel_path.clone(),
                            label: display_name.clone(),
                            is_folder: false,
                            is_markdown: is_md,
                        };
                        let ghost_theme = theme.clone();
                        let weak_view = cx.entity().downgrade();
                        row_el = row_el.on_drag(drag_payload, move |dragged, _, _, cx| {
                            let label = dragged.label.clone();
                            let theme = ghost_theme.clone();
                            let ghost = cx.new(|_| DraggedNoteGhost {
                                label,
                                is_folder: false,
                                target_folder: None,
                                theme,
                            });
                            let ghost_ref = ghost.clone();
                            let source_path = dragged.rel_path.clone();
                            let _ = weak_view.update(cx, |this, cx| {
                                this.tree_drag_source = Some(source_path);
                                this.tree_drag_ghost = Some(ghost_ref);
                                cx.notify();
                            });
                            ghost
                        });
                    }

                    let right_file_path = rel_path.clone();
                    list = list.child(
                        row_el
                            .on_mouse_down(
                                MouseButton::Right,
                                cx.listener(
                                    move |this, event: &gpui::MouseDownEvent, window, cx| {
                                        cx.stop_propagation();
                                        this.file_tree.select_path(&right_file_path);
                                        window.focus(&this.file_tree_focus);
                                        this.open_file_tree_file_context_menu(
                                            right_file_path.clone(),
                                            is_md,
                                            event.position,
                                            window,
                                            cx,
                                        );
                                    },
                                ),
                            )
                            .on_click(cx.listener(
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
                                        this.open_non_markdown_file(&click_path, window, cx);
                                        window.focus(&this.file_tree_focus);
                                        cx.notify();
                                    }
                                },
                            )),
                    );
                }
                FileTreeRow::EmptyFolder { depth, label, .. } => {
                    let indent = 8.0 + (*depth as f32) * TREE_INDENT + 17.0;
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

        let resize_hover = theme.accent_line;
        let resize_handle = div()
            .id("file-tree-resize-handle")
            .w(px(4.0))
            .h_full()
            .flex_none()
            .cursor_col_resize()
            .hover(move |s| s.bg(resize_hover))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, event: &gpui::MouseDownEvent, _, cx| {
                    this.sidebar_resizing = true;
                    this.sidebar_resize_offset = f32::from(event.position.x) - this.sidebar_width;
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
            .bg(theme.surface_2)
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
            .overflow_y_scroll()
            .track_scroll(&self.agenda_scroll);

        if let Some(progress) = self.indexing_progress {
            list =
                list.child(self.render_indexing_progress(
                    progress,
                    "Scanning vault notes to build the Agenda.",
                ));
        } else if items.is_empty() {
            list = list.child(
                div()
                    .py(px(24.0))
                    .text_size(px(14.0))
                    .text_color(theme.text_muted)
                    .child("No open tasks in this vault."),
            );
        } else {
            let mut last_upcoming_date: Option<Date> = None;
            let hover_bg = theme.hover;
            for (idx, item) in items.into_iter().enumerate() {
                let is_selected = idx == selected_index;
                match item {
                    AgendaNavItem::Section {
                        kind,
                        count,
                        flagged,
                        collapsed,
                    } => {
                        if kind != SectionKind::Upcoming {
                            last_upcoming_date = None;
                        }
                        let is_overdue = kind == SectionKind::Overdue;
                        let chevron_icon = if collapsed {
                            Icon::ChevronRight
                        } else {
                            Icon::ChevronDown
                        };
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
                                .cursor_pointer()
                                .when(is_selected, |el| el.bg(theme.accent_soft))
                                .when(!is_selected, |el| el.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(6.0))
                                        .text_size(px(12.5))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(header_color)
                                        .child(chevron_icon.render(12.0, header_color))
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
                                            el.child(
                                                div()
                                                    .id(("agenda-section-flagged", idx))
                                                    .flex()
                                                    .flex_row()
                                                    .items_center()
                                                    .gap(px(4.0))
                                                    .text_color(theme.danger)
                                                    .tooltip(a11y_tooltip(
                                                        agenda_section_flagged_label(flagged),
                                                        theme.clone(),
                                                    ))
                                                    .child("\u{00B7}")
                                                    .child(
                                                        Icon::AlertTriangle
                                                            .render(12.0, theme.danger),
                                                    )
                                                    .child(SharedString::from(flagged.to_string())),
                                            )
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
                        if task.section == SectionKind::Upcoming
                            && let Some(placed) = task.dates.placement()
                            && last_upcoming_date != Some(placed)
                        {
                            let is_first_group = last_upcoming_date.is_none();
                            last_upcoming_date = Some(placed);
                            let label = date_label(placed, today);
                            let days_ahead = today
                                .until(placed)
                                .ok()
                                .map(|span| span.get_days())
                                .unwrap_or(0);
                            let rel_suffix = if days_ahead > 1 && placed.year() == today.year() {
                                Some(format!("in {days_ahead} days"))
                            } else {
                                None
                            };
                            list = list.child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(8.0))
                                    .px(px(10.0))
                                    .pt(px(if is_first_group { 6.0 } else { 10.0 }))
                                    .pb(px(2.0))
                                    .child(
                                        div()
                                            .text_size(px(12.0))
                                            .font_weight(FontWeight::MEDIUM)
                                            .text_color(theme.text_secondary)
                                            .child(SharedString::from(label)),
                                    )
                                    .when_some(rel_suffix, |el, suffix| {
                                        el.child(
                                            div()
                                                .text_size(px(11.5))
                                                .text_color(theme.text_muted)
                                                .child(SharedString::from(suffix)),
                                        )
                                    }),
                            );
                        }

                        let jump_path = task.rel_path.clone();
                        let jump_offset = task.byte_offset;
                        let toggle_path = task.rel_path.clone();
                        let toggle_offset = task.byte_offset;
                        let is_overdue = task.section == SectionKind::Overdue;

                        let priority_badge = match task.priority {
                            Some(Priority::High) => Some(("!", theme.warning)),
                            Some(Priority::Med) => Some(("\u{00B7}", theme.text_secondary)),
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
                                .w(px(14.0))
                                .flex()
                                .flex_none()
                                .items_center()
                                .justify_center()
                                .when_some(priority_badge, |slot, (mark, color)| {
                                    slot.text_size(px(12.0))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(color)
                                        .child(mark)
                                }),
                        );

                        let checkbox_hover_border = theme.accent;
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
                                .cursor_pointer()
                                .hover(move |s| s.border_color(checkbox_hover_border))
                                .tooltip(a11y_tooltip(LABEL_AGENDA_CHECKBOX, theme.clone()))
                                .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                                .on_click(cx.listener(move |this, _, _, cx| {
                                    cx.stop_propagation();
                                    this.toggle_agenda_task(&toggle_path, toggle_offset, cx);
                                })),
                        );

                        left = left.child(
                            div()
                                .flex_1()
                                .min_w_0()
                                .text_size(px(13.5))
                                .text_color(theme.text)
                                .overflow_hidden()
                                .whitespace_nowrap()
                                .text_ellipsis()
                                .child(SharedString::from(task.title)),
                        );

                        if task.repeat.is_some() {
                            left = left.child(
                                div()
                                    .id(("agenda-repeat", idx))
                                    .flex_none()
                                    .tooltip(a11y_tooltip(LABEL_AGENDA_REPEAT, theme.clone()))
                                    .child(Icon::Repeat.render(12.0, theme.text_muted)),
                            );
                        }

                        if task.flagged {
                            left = left.child(
                                div()
                                    .id(("agenda-flagged", idx))
                                    .flex_none()
                                    .tooltip(a11y_tooltip(
                                        agenda_ignored_token_label(None),
                                        theme.clone(),
                                    ))
                                    .child(Icon::AlertTriangle.render(12.0, theme.danger)),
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

                        if task.section != SectionKind::Upcoming
                            && let Some(when_label) = task.when_label
                        {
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
                                .cursor_pointer()
                                .when(is_selected, |row| row.bg(theme.accent_soft))
                                .when(!is_selected, |row| row.hover(move |s| s.bg(hover_bg)))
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
                    .items_end()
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
                            .items_end()
                            .gap(px(10.0))
                            .child(
                                div()
                                    .text_size(px(22.0))
                                    .font_weight(FontWeight::SEMIBOLD)
                                    .text_color(theme.text)
                                    .child("Agenda"),
                            )
                            .child(
                                div()
                                    .pb(px(3.0))
                                    .text_size(px(13.0))
                                    .text_color(theme.text_muted)
                                    .child(SharedString::from(date_str)),
                            ),
                    )
                    .child(
                        div()
                            .pb(px(3.0))
                            .text_size(px(12.0))
                            .text_color(theme.text_muted)
                            .child(SharedString::from(summary)),
                    ),
            )
            .child(list)
            .child(if self.indexing_progress.is_some() {
                render_keybind_footer(&[("\u{2318}J", "back to editor")], None, theme)
            } else {
                render_keybind_footer(
                    &[
                        ("\u{2191}\u{2193}", "move"),
                        ("\u{2190}\u{2192}", "fold"),
                        ("\u{2423}", "done"),
                        ("\u{21A9}", "open"),
                        ("\u{2318}J", "close"),
                    ],
                    None,
                    theme,
                )
            })
    }

    fn render_indexing_progress(
        &self,
        progress: IndexingProgress,
        explanation: &'static str,
    ) -> gpui::AnyElement {
        let theme = &self.theme;
        let pct = (progress.fraction() * 100.0).clamp(0.0, 100.0);
        div()
            .id("indexing-progress")
            .flex()
            .flex_col()
            .gap(px(8.0))
            .px(px(12.0))
            .py(px(20.0))
            .font_family(theme.ui_font_family)
            .child(
                div()
                    .text_size(px(13.0))
                    .font_weight(FontWeight::MEDIUM)
                    .text_color(theme.text)
                    .child(SharedString::from(progress.label())),
            )
            .child(
                div()
                    .w(px(220.0))
                    .h(px(4.0))
                    .rounded(px(2.0))
                    .bg(theme.border)
                    .overflow_hidden()
                    .child(div().h_full().w(px(220.0 * (pct / 100.0))).bg(theme.accent)),
            )
            .child(
                div()
                    .text_size(px(12.0))
                    .text_color(theme.text_muted)
                    .child(explanation),
            )
            .into_any_element()
    }

    fn render_evicted_banner(&self, cx: &mut Context<Self>) -> Option<gpui::AnyElement> {
        let text = self.evicted_banner_text()?;
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let vault_root = self.vault.as_ref().map(|v| v.root().to_path_buf());
        Some(
            div()
                .id("evicted-files-banner")
                .flex()
                .flex_row()
                .items_center()
                .justify_between()
                .gap(px(12.0))
                .w_full()
                .min_h(px(BANNER_H))
                .px(px(16.0))
                .py(px(6.0))
                .bg(theme.accent_soft)
                .border_b_1()
                .border_color(theme.accent_line)
                .font_family(theme.ui_font_family)
                .text_size(px(12.5))
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(8.0))
                        .flex_1()
                        .text_color(theme.text)
                        .child(Icon::Cloud.render(15.0, theme.accent))
                        .child(SharedString::from(text)),
                )
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(8.0))
                        .when_some(vault_root, |el, root| {
                            el.child(
                                div()
                                    .id("evicted-show-in-finder")
                                    .flex()
                                    .items_center()
                                    .h(px(24.0))
                                    .px(px(10.0))
                                    .rounded(px(5.0))
                                    .bg(theme.surface)
                                    .border_1()
                                    .border_color(theme.border_strong)
                                    .text_color(theme.text)
                                    .font_weight(FontWeight::MEDIUM)
                                    .cursor_pointer()
                                    .hover(move |s| s.bg(hover_bg))
                                    .child("Show in Finder")
                                    .on_click(cx.listener(move |_, _, _, cx| {
                                        cx.stop_propagation();
                                        let _ = reveal_in_finder(&root);
                                    })),
                            )
                        })
                        .child(
                            div()
                                .id("evicted-dismiss")
                                .flex()
                                .items_center()
                                .justify_center()
                                .w(px(22.0))
                                .h(px(22.0))
                                .rounded(px(4.0))
                                .cursor_pointer()
                                .hover(move |s| s.bg(hover_bg))
                                .tooltip(a11y_tooltip(LABEL_DISMISS_NOTICE, theme.clone()))
                                .child(Icon::Close.render(12.0, theme.text_muted))
                                .on_click(cx.listener(|this, _, _, cx| {
                                    cx.stop_propagation();
                                    this.dismiss_evicted_banner(cx);
                                })),
                        ),
                )
                .into_any_element(),
        )
    }

    fn render_right_panel_header(
        &self,
        versions_active: bool,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let backlinks_count = self.backlinks_state.entries().len();
        let shortcut_hint = if versions_active {
            "\u{2325}\u{2318}H"
        } else {
            "\u{2325}\u{2318}B"
        };
        div()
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
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(2.0))
                    .child(
                        div()
                            .id("right-panel-tab-backlinks")
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(5.0))
                            .h(px(24.0))
                            .px(px(8.0))
                            .rounded(px(5.0))
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .when(!versions_active, |el| {
                                el.bg(theme.surface)
                                    .border_1()
                                    .border_color(theme.border)
                                    .text_color(theme.text)
                            })
                            .when(versions_active, |el| {
                                el.text_color(theme.text_muted)
                                    .hover(move |s| s.bg(hover_bg))
                            })
                            .tooltip(a11y_tooltip("Backlinks (\u{2325}\u{2318}B)", theme.clone()))
                            .child("Backlinks")
                            .when(backlinks_count > 0, |el| {
                                el.child(
                                    div()
                                        .text_size(px(11.0))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(backlinks_count.to_string())),
                                )
                            })
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                if !this.backlinks_open {
                                    this.toggle_backlinks(window, cx);
                                }
                            })),
                    )
                    .child(
                        div()
                            .id("right-panel-tab-versions")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(8.0))
                            .rounded(px(5.0))
                            .text_size(px(12.0))
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .when(versions_active, |el| {
                                el.bg(theme.surface)
                                    .border_1()
                                    .border_color(theme.border)
                                    .text_color(theme.text)
                            })
                            .when(!versions_active, |el| {
                                el.text_color(theme.text_muted)
                                    .hover(move |s| s.bg(hover_bg))
                            })
                            .tooltip(a11y_tooltip(
                                "Previous Versions (\u{2325}\u{2318}H)",
                                theme.clone(),
                            ))
                            .child("Versions")
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                if !this.versions_panel_open {
                                    this.toggle_versions_panel(window, cx);
                                }
                            })),
                    ),
            )
            .child(
                div()
                    .text_size(px(11.0))
                    .text_color(theme.text_muted)
                    .child(shortcut_hint),
            )
    }

    fn render_backlinks_panel(&self, window: &Window, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let backlinks_focused = self.backlinks_focus.is_focused(window);
        let entries = self.backlinks_state.entries();
        let selected_index = self.backlinks_state.selected_index();

        let mut list = div()
            .id("backlinks-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .w_full()
            .p(px(8.0))
            .gap(px(4.0))
            .overflow_y_scroll()
            .track_scroll(&self.backlinks_scroll);

        if let Some(progress) = self.indexing_progress {
            list = list.child(
                self.render_indexing_progress(progress, "Scanning vault links to build Backlinks."),
            );
        } else if self.backlinks_state.target_path().is_none() {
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
            list = list.child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(6.0))
                    .px(px(10.0))
                    .py(px(4.0))
                    .text_size(px(11.5))
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.text_secondary)
                    .child("Linked mentions")
                    .child(
                        div()
                            .font_weight(FontWeight::NORMAL)
                            .text_color(theme.text_muted)
                            .child(SharedString::from(entries.len().to_string())),
                    ),
            );
            for (idx, entry) in entries.iter().enumerate() {
                let is_selected = idx == selected_index && backlinks_focused;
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
                        .cursor_pointer()
                        .when(is_selected, |el| el.bg(theme.accent_soft))
                        .when(!is_selected, |el| el.hover(move |s| s.bg(hover_bg)))
                        .child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .gap(px(6.0))
                                .child(
                                    div()
                                        .flex_1()
                                        .min_w_0()
                                        .text_size(px(13.0))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(theme.text)
                                        .overflow_hidden()
                                        .whitespace_nowrap()
                                        .text_ellipsis()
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
                        .child(render_backlink_snippet(
                            &entry.snippet,
                            &entry.highlight,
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
            .bg(theme.surface_2)
            .border_l_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .track_focus(&self.backlinks_focus)
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, window, cx| {
                    window.focus(&this.backlinks_focus);
                    cx.notify();
                }),
            )
            .on_key_down(cx.listener(Self::on_backlinks_key_down))
            .child(self.render_right_panel_header(false, cx))
            .child(list)
    }

    fn render_status_bar(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let tnum_font = Font {
            features: FontFeatures(Arc::new(vec![("tnum".into(), 1)])),
            ..font(theme.ui_font_family)
        };
        let vault_name = self.vault.as_ref().map(|vault| vault.name().to_owned());
        let now_secs = now_epoch_secs();
        let snapshot_label = if let Some(snapshots) = self.snapshots.as_ref() {
            if let Ok(service) = snapshots.try_lock() {
                service.status_label(now_secs)
            } else {
                match (
                    self.cached_snapshot_branch.as_deref(),
                    self.cached_last_snapshot_at,
                ) {
                    (Some(branch), Some(ts)) => {
                        let age = crate::versions::format_relative_snapshot_age(ts, now_secs);
                        format!("{branch} \u{00B7} snapshot {age}")
                    }
                    (Some(branch), None) => format!("{branch} \u{00B7} No snapshots yet"),
                    (None, Some(ts)) => {
                        let age = crate::versions::format_relative_snapshot_age(ts, now_secs);
                        format!("Snapshot {age}")
                    }
                    (None, None) => NO_SNAPSHOTS.to_owned(),
                }
            }
        } else {
            NO_SNAPSHOTS.to_owned()
        };
        let has_snapshots = snapshot_label != NO_SNAPSHOTS;

        let mut left = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(4.0))
            .min_w_0()
            .overflow_hidden()
            .whitespace_nowrap();
        if let Some(name) = vault_name {
            left = left.child(
                div()
                    .id("statusbar-vault")
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(5.0))
                    .px(px(5.0))
                    .py(px(2.0))
                    .rounded(px(4.0))
                    .cursor_pointer()
                    .hover(move |s| s.bg(hover_bg))
                    .tooltip(a11y_tooltip(
                        "Switch Vault (\u{21E7}\u{2318}O)",
                        theme.clone(),
                    ))
                    .child(Icon::Folder.render(12.0, theme.text_muted))
                    .child(SharedString::from(name))
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        this.open_vault_picker(window, cx);
                    })),
            );
        }
        left = left.child(
            div()
                .id("statusbar-snapshot")
                .flex()
                .flex_row()
                .items_center()
                .gap(px(5.0))
                .px(px(5.0))
                .py(px(2.0))
                .rounded(px(4.0))
                .cursor_pointer()
                .hover(move |s| s.bg(hover_bg))
                .tooltip(a11y_tooltip(
                    "Previous Versions (\u{2325}\u{2318}H)",
                    theme.clone(),
                ))
                .child(
                    div()
                        .w(px(6.0))
                        .h(px(6.0))
                        .rounded_full()
                        .bg(if has_snapshots {
                            theme.success
                        } else {
                            theme.faint
                        }),
                )
                .child(SharedString::from(snapshot_label.clone()))
                .on_click(cx.listener(|this, _, window, cx| {
                    cx.stop_propagation();
                    this.toggle_versions_panel(window, cx);
                })),
        );

        let mut right = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(10.0))
            .flex_none()
            .whitespace_nowrap();

        if let Some(preview) = self.version_preview.as_ref() {
            let formatted = format_version_timestamp(preview.entry.timestamp, now_secs);
            right = right.child(SharedString::from(format!(
                "{formatted} \u{00B7} read-only preview"
            )));
        } else if let Some(tab) = self.workspace.focused_tab() {
            let editor = tab.editor.clone();
            let non_utf8_status = {
                let text = editor.read(cx).note().text();
                text.non_utf8_invalid_count()
                    .map(|n| format!("Not UTF-8 \u{00B7} read-only   {n} invalid bytes"))
            };
            if let Some(non_utf8_label) = non_utf8_status {
                right = right.child(SharedString::from(non_utf8_label));
            } else {
                let status = editor.update(cx, |editor, _| editor.status());
                if let Some(mode) = status.vim_mode {
                    left = left.child(
                        div()
                            .px(px(6.0))
                            .rounded(px(4.0))
                            .bg(theme.accent_soft)
                            .text_color(theme.accent)
                            .child(mode),
                    );
                }
                if let Some(command_line) = status.vim_command_line {
                    left = left.child(div().text_color(theme.text).child(command_line));
                }
                if !status.vim_pending.is_empty() {
                    left = left.child(div().text_color(theme.accent).child(status.vim_pending));
                }
                if let Some((current, total)) = status.search_match_count {
                    right = right.child(
                        div()
                            .font(tnum_font.clone())
                            .child(SharedString::from(format!("[{current}/{total}]"))),
                    );
                }
                if !status.message.is_empty() {
                    right = right
                        .child(
                            div()
                                .text_color(theme.text_secondary)
                                .child(SharedString::from(status.message)),
                        )
                        .child(div().text_color(theme.faint).child("\u{00B7}"));
                }
                right = right
                    .child(
                        div()
                            .font(tnum_font.clone())
                            .child(SharedString::from(format!(
                                "Ln {}, Col {}",
                                status.line, status.column
                            ))),
                    )
                    .child(div().font(tnum_font).child(SharedString::from(
                        if status.word_count == 1 {
                            "1 word".to_owned()
                        } else {
                            format!("{} words", format_with_commas(status.word_count))
                        },
                    )))
                    .child(
                        div()
                            .id("statusbar-mode")
                            .px(px(5.0))
                            .py(px(2.0))
                            .rounded(px(4.0))
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .tooltip(a11y_tooltip(
                                "Toggle Source Mode (\u{2325}\u{2318}U)",
                                theme.clone(),
                            ))
                            .child(if status.source_mode {
                                SOURCE_MODE
                            } else {
                                LIVE_PREVIEW
                            })
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                if let Ok(cmd) = CommandName::new("view.source_mode") {
                                    this.execute_command_name(&cmd, window, cx);
                                }
                            })),
                    );
            }
        } else if let Some(notice) = self.notice.as_deref() {
            right = right.child(SharedString::from(notice.to_owned()));
        } else {
            let count_label = if self.vault_note_count == 1 {
                "1 note".to_owned()
            } else {
                format!("{} notes", format_with_commas(self.vault_note_count))
            };
            right = right.child(SharedString::from(count_label));
        }

        div()
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap(px(12.0))
            .w_full()
            .h(px(STATUSBAR_H))
            .flex_none()
            .px(px(14.0))
            .bg(theme.chrome)
            .border_t_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .text_color(theme.text_muted)
            .text_size(px(11.5))
            .overflow_hidden()
            .child(left)
            .child(right)
    }

    fn render_preview_banner(
        &self,
        preview: &VersionPreview,
        cx: &mut Context<Self>,
    ) -> impl IntoElement + use<> {
        let theme = &self.theme;
        let hover_bg = theme.hover;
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
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .text_color(theme.text)
                    .child(Icon::History.render(14.0, theme.accent))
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
                            .flex_row()
                            .items_center()
                            .gap(px(6.0))
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.surface)
                            .border_1()
                            .border_color(theme.border_strong)
                            .text_size(px(12.0))
                            .text_color(theme.text)
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .child("Back to current")
                            .child(render_keycap("Esc", theme))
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
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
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
        let hover_bg = theme.hover;
        let now_secs = now_epoch_secs();
        let panel = &self.versions_panel;
        let selected = panel.selected_index();

        let header = self.render_right_panel_header(true, cx);

        let mut body = div()
            .id("versions-list")
            .flex()
            .flex_col()
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .track_scroll(&self.versions_scroll)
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
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(6.0))
                        .px(px(12.0))
                        .py(px(4.0))
                        .text_size(px(11.5))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child("Auto-snapshots")
                        .child(
                            div()
                                .font_weight(FontWeight::NORMAL)
                                .text_color(theme.text_muted)
                                .child(SharedString::from(panel.snapshots().len().to_string())),
                        ),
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
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(6.0))
                        .px(px(12.0))
                        .pt(px(10.0))
                        .pb(px(4.0))
                        .text_size(px(11.5))
                        .font_weight(FontWeight::SEMIBOLD)
                        .text_color(theme.text_secondary)
                        .child("Git commits")
                        .child(
                            div()
                                .font_weight(FontWeight::NORMAL)
                                .text_color(theme.text_muted)
                                .child(SharedString::from(panel.git_commits().len().to_string())),
                        ),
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

        let mut large_files_section: Option<gpui::Div> = None;

        if !panel.large_files().is_empty() {
            let count = panel.large_files().len();
            let chevron_icon = if panel.large_files_expanded() {
                Icon::ChevronDown
            } else {
                Icon::ChevronRight
            };
            let notice = if count == 1 {
                "1 large file isn't kept in history".to_owned()
            } else {
                format!("{count} large files aren't kept in history")
            };
            let mut section = div()
                .flex()
                .flex_col()
                .border_t_1()
                .border_color(theme.border)
                .px(px(12.0))
                .py(px(6.0))
                .gap(px(4.0))
                .child(
                    div()
                        .id("versions-large-files-toggle")
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(4.0))
                        .rounded(px(4.0))
                        .text_size(px(11.0))
                        .text_color(theme.text_muted)
                        .cursor_pointer()
                        .hover(move |s| s.bg(hover_bg))
                        .child(chevron_icon.render(11.0, theme.text_muted))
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
                    section = section.child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap(px(8.0))
                            .pl(px(14.0))
                            .text_size(px(11.0))
                            .text_color(theme.text_muted)
                            .child(
                                div()
                                    .flex_1()
                                    .min_w_0()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
                                    .child(SharedString::from(skipped.path.clone())),
                            )
                            .child(div().flex_none().child(SharedString::from(size_label))),
                    );
                }
            }
            large_files_section = Some(section);
        }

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
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, window, cx| {
                    window.focus(&this.versions_panel_focus);
                    cx.notify();
                }),
            )
            .on_key_down(cx.listener(Self::on_versions_panel_key_down))
            .child(header)
            .child(body)
            .children(large_files_section)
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
        let hover_bg = theme.hover;
        let timestamp_label = format_version_timestamp(item.timestamp, now_secs);
        let (icon, subtitle) = match item.source {
            VersionSource::Snapshot => (Icon::History, "Auto-snapshot".to_owned()),
            VersionSource::GitCommit => (
                Icon::GitCommit,
                format!("{} \u{00B7} {}", item.short_oid(), item.summary),
            ),
        };
        let stats_el = item.stats.map(|stats| {
            div()
                .flex()
                .flex_row()
                .items_center()
                .gap(px(4.0))
                .flex_none()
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
                        .child(SharedString::from(format!("\u{2212}{}", stats.removed))),
                )
        });
        let entry = item.clone();
        div()
            .id(("version-row", index))
            .flex()
            .flex_row()
            .items_center()
            .gap(px(8.0))
            .h(px(VERSION_ROW_H))
            .px(px(10.0))
            .mx(px(6.0))
            .rounded(px(6.0))
            .cursor_pointer()
            .when(selected, |row| row.bg(theme.accent_soft))
            .when(!selected, |row| row.hover(move |s| s.bg(hover_bg)))
            .child(icon.render(
                14.0,
                if selected {
                    theme.accent
                } else {
                    theme.text_muted
                },
            ))
            .child(
                div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .justify_center()
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .justify_between()
                            .gap(px(6.0))
                            .child(
                                div()
                                    .flex_1()
                                    .min_w_0()
                                    .overflow_hidden()
                                    .whitespace_nowrap()
                                    .text_ellipsis()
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
                            .text_ellipsis()
                            .child(SharedString::from(subtitle)),
                    ),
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
        let hover_bg = theme.hover;
        if let ModalOverlay::ConfirmTrash(state) = modal {
            let subtitle = if state.is_folder {
                "This folder and its contents will be moved to the Trash. You can restore them from Finder."
            } else {
                "You can restore this file from the Trash in Finder."
            };
            let sheet = div()
                .id("confirm-trash-sheet")
                .flex()
                .flex_col()
                .gap(px(12.0))
                .w(px(420.0))
                .p(px(20.0))
                .bg(theme.surface)
                .rounded(px(10.0))
                .shadow(theme.popover_shadows())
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
                            "Move '{}' to Trash?",
                            state.name
                        ))),
                )
                .child(
                    div()
                        .text_size(px(13.0))
                        .text_color(theme.text_secondary)
                        .child(subtitle),
                )
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_end()
                        .gap(px(8.0))
                        .pt(px(6.0))
                        .child(
                            div()
                                .id("confirm-trash-cancel")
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
                                .cursor_pointer()
                                .hover(move |s| s.bg(hover_bg))
                                .child("Cancel")
                                .on_click(cx.listener(|this, _, window, cx| {
                                    cx.stop_propagation();
                                    this.confirm_trash_cancel(window, cx);
                                })),
                        )
                        .child(
                            div()
                                .id("confirm-trash-confirm")
                                .flex()
                                .items_center()
                                .h(px(30.0))
                                .px(px(14.0))
                                .rounded(px(6.0))
                                .border_1()
                                .border_color(theme.danger_line)
                                .bg(theme.danger)
                                .text_size(px(12.5))
                                .font_weight(FontWeight::MEDIUM)
                                .text_color(theme.accent_ink)
                                .cursor_pointer()
                                .hover(|s| s.opacity(0.9))
                                .child("Move to Trash")
                                .on_click(cx.listener(|this, _, window, cx| {
                                    cx.stop_propagation();
                                    if let Err(err) = this.confirm_trash_execute(window, cx) {
                                        this.show_error_toast(err, window, cx);
                                    }
                                })),
                        ),
                );
            return Some(
                div()
                    .id("confirm-trash-backdrop")
                    .occlude()
                    .absolute()
                    .inset_0()
                    .flex()
                    .items_center()
                    .justify_center()
                    .bg(theme.scrim)
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, window, cx| {
                            this.confirm_trash_cancel(window, cx);
                        }),
                    )
                    .child(sheet)
                    .into_any_element(),
            );
        }

        if matches!(modal, ModalOverlay::Settings) {
            return Some(self.render_settings_modal(cx));
        }

        if matches!(modal, ModalOverlay::About) {
            return Some(self.render_about_modal(cx));
        }

        if let ModalOverlay::ConfirmCloseTab(state) = modal {
            let sheet = div()
                .id("confirm-close-sheet")
                .flex()
                .flex_col()
                .gap(px(12.0))
                .w(px(420.0))
                .p(px(20.0))
                .bg(theme.surface)
                .rounded(px(10.0))
                .shadow(theme.popover_shadows())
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
                                .cursor_pointer()
                                .hover(|s| s.opacity(0.88))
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
                                        .cursor_pointer()
                                        .hover(move |s| s.bg(hover_bg))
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
                                        .cursor_pointer()
                                        .hover(|s| s.opacity(0.9))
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
                    .occlude()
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
        let (width, placeholder, count_label, query, footer_hints): (
            f32,
            &str,
            String,
            &str,
            &[(&str, &str)],
        ) = match modal {
            ModalOverlay::QuickOpen(state) => match state.mode() {
                QuickOpenMode::Files => (
                    PALETTE_W,
                    "Find a note or type > for commands\u{2026}",
                    format!(
                        "{} of {} notes",
                        format_with_commas(state.file_matches().len()),
                        format_with_commas(state.total_files())
                    ),
                    state.query(),
                    &[
                        ("\u{2191}\u{2193}", "navigate"),
                        ("\u{21A9}", "open"),
                        ("\u{2318}\u{21A9}", "split"),
                        (">", "commands"),
                        ("Esc", "close"),
                    ],
                ),
                QuickOpenMode::Commands => (
                    PALETTE_W,
                    "Type a command\u{2026}",
                    format!("{} commands", state.command_matches().len()),
                    state.query(),
                    &[
                        ("\u{2191}\u{2193}", "select"),
                        ("\u{21A9}", "run"),
                        ("\u{232B}", "files"),
                    ],
                ),
            },
            ModalOverlay::FullTextSearch(state) => (
                SEARCH_W,
                "Search vault notes\u{2026}",
                format!(
                    "{} matches in {} notes",
                    format_with_commas(state.matches().len()),
                    format_with_commas(state.note_count())
                ),
                state.query(),
                &[
                    ("\u{2191}\u{2193}", "select"),
                    ("\u{21A9}", "open"),
                    ("\u{2318}\u{21A9}", "split"),
                    ("\u{2325}C", "case"),
                ],
            ),
            ModalOverlay::LinkPicker(state) => (
                PALETTE_W,
                "Link to note or paste URL\u{2026}",
                format!(
                    "{} of {} notes",
                    format_with_commas(state.note_match_count()),
                    format_with_commas(state.total_files())
                ),
                state.query(),
                &[
                    ("\u{2191}\u{2193}", "navigate"),
                    ("\u{21A9}", "link"),
                    ("Esc", "cancel"),
                ],
            ),
            ModalOverlay::RenameNote(state) => (
                PALETTE_W,
                "New note name or path\u{2026}",
                format!(
                    "Rename {}",
                    state.old_rel.to_string_lossy().replace('\\', "/")
                ),
                state.query.as_str(),
                &[("\u{21A9}", "rename"), ("Esc", "cancel")],
            ),
            ModalOverlay::ConfirmCloseTab(_)
            | ModalOverlay::ConfirmTrash(_)
            | ModalOverlay::Settings
            | ModalOverlay::About => unreachable!(),
        };

        let link_picker_header = match modal {
            ModalOverlay::LinkPicker(state) => Some(state.header()),
            _ => None,
        };

        let is_bare_command_prefix = matches!(modal, ModalOverlay::QuickOpen(_)) && query == ">";
        let modal_input_synced = self.modal_input.text() == query;
        let modal_has_selection = modal_input_synced && self.modal_input.has_selection();
        let (modal_sel_before, modal_sel_mid, modal_sel_after) = if modal_has_selection {
            let sel = self.modal_input.selection();
            (
                query[..sel.start].to_owned(),
                query[sel.start..sel.end].to_owned(),
                query[sel.end..].to_owned(),
            )
        } else {
            (String::new(), String::new(), String::new())
        };
        let modal_before = if modal_input_synced {
            self.modal_input.before_cursor().to_owned()
        } else {
            query.to_owned()
        };
        let modal_after = if modal_input_synced {
            self.modal_input.after_cursor().to_owned()
        } else {
            String::new()
        };
        let leading_icon = match modal {
            ModalOverlay::QuickOpen(state) => match state.mode() {
                QuickOpenMode::Files => Icon::Search.render(15.0, theme.text_muted),
                QuickOpenMode::Commands => Icon::Command.render(15.0, theme.text_muted),
            },
            ModalOverlay::FullTextSearch(_) | ModalOverlay::LinkPicker(_) => {
                Icon::Search.render(15.0, theme.text_muted)
            }
            ModalOverlay::RenameNote(_) => Icon::FileText.render(15.0, theme.text_muted),
            ModalOverlay::ConfirmCloseTab(_)
            | ModalOverlay::ConfirmTrash(_)
            | ModalOverlay::Settings
            | ModalOverlay::About => unreachable!(),
        };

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
                    .gap(px(8.0))
                    .min_w_0()
                    .flex_1()
                    .child(leading_icon)
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .text_size(px(16.0))
                            .when(query.is_empty(), |el| {
                                el.child(caret_bar()).child(
                                    div()
                                        .pl(px(2.0))
                                        .text_color(theme.text_muted)
                                        .child(placeholder),
                                )
                            })
                            .when(!query.is_empty() && modal_has_selection, |el| {
                                el.text_color(theme.text)
                                    .when(!modal_sel_before.is_empty(), |el| {
                                        el.child(SharedString::from(modal_sel_before.clone()))
                                    })
                                    .child(
                                        div()
                                            .rounded(px(3.0))
                                            .bg(theme.accent_soft)
                                            .text_color(theme.text)
                                            .child(SharedString::from(modal_sel_mid.clone())),
                                    )
                                    .when(!modal_sel_after.is_empty(), |el| {
                                        el.child(SharedString::from(modal_sel_after.clone()))
                                    })
                            })
                            .when(!query.is_empty() && !modal_has_selection, |el| {
                                el.text_color(theme.text)
                                    .when(!modal_before.is_empty(), |el| {
                                        el.child(SharedString::from(modal_before.clone()))
                                    })
                                    .child(caret_bar())
                                    .when(!modal_after.is_empty(), |el| {
                                        el.child(SharedString::from(modal_after.clone()))
                                    })
                                    .when(is_bare_command_prefix, |el| {
                                        el.child(
                                            div()
                                                .pl(px(4.0))
                                                .text_color(theme.text_muted)
                                                .child(placeholder),
                                        )
                                    })
                            }),
                    ),
            );

        let mut right_controls = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(6.0))
            .flex_none()
            .text_size(px(12.0))
            .text_color(theme.text_muted);

        right_controls = right_controls.child(SharedString::from(count_label));

        if let ModalOverlay::FullTextSearch(state) = modal {
            let case_sensitive = state.case_sensitive();
            let tasks_only = state.tasks_only();
            right_controls = right_controls
                .child(
                    div()
                        .id("search-case-toggle")
                        .flex()
                        .items_center()
                        .h(px(22.0))
                        .px(px(8.0))
                        .rounded(px(5.0))
                        .border_1()
                        .cursor_pointer()
                        .when(case_sensitive, |el| {
                            el.bg(theme.accent_soft)
                                .border_color(theme.accent_line)
                                .text_color(theme.accent)
                        })
                        .when(!case_sensitive, |el| {
                            el.border_color(theme.border)
                                .text_color(theme.text_muted)
                                .hover(move |s| s.bg(hover_bg))
                        })
                        .tooltip(a11y_tooltip("Match Case", theme.clone()))
                        .child("Aa")
                        .on_click(cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            let guard = this
                                .search_index
                                .as_ref()
                                .and_then(|index| index.lock().ok());
                            if let Some(ModalOverlay::FullTextSearch(state)) = this.modal.as_mut() {
                                state.toggle_case_sensitive(guard.as_deref());
                                cx.notify();
                            }
                        })),
                )
                .child(
                    div()
                        .id("search-tasks-only-toggle")
                        .flex()
                        .items_center()
                        .h(px(22.0))
                        .px(px(8.0))
                        .rounded(px(5.0))
                        .border_1()
                        .cursor_pointer()
                        .when(tasks_only, |el| {
                            el.bg(theme.accent_soft)
                                .border_color(theme.accent_line)
                                .text_color(theme.accent)
                        })
                        .when(!tasks_only, |el| {
                            el.border_color(theme.border)
                                .text_color(theme.text_muted)
                                .hover(move |s| s.bg(hover_bg))
                        })
                        .tooltip(a11y_tooltip("Filter to task lines", theme.clone()))
                        .child("Tasks only")
                        .on_click(cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            let guard = this
                                .search_index
                                .as_ref()
                                .and_then(|index| index.lock().ok());
                            if let Some(ModalOverlay::FullTextSearch(state)) = this.modal.as_mut() {
                                state.toggle_tasks_only(guard.as_deref());
                                cx.notify();
                            }
                        })),
                );
        }

        input_row = input_row.child(right_controls);

        let mut footer_right: Option<String> = None;
        let mut list = div().flex().flex_col().py(px(6.0));
        match modal {
            ModalOverlay::QuickOpen(state) => match state.mode() {
                QuickOpenMode::Files => {
                    let matches = state.file_matches();
                    let create_title = state.create_note_title();
                    let total_rows = state.result_count();
                    let (start, end) = visible_window(state.selected_index(), total_rows);
                    if total_rows == 0 {
                        list = list.child(empty_modal_row(theme, "No matching notes"));
                    } else {
                        for abs_idx in start..end {
                            let selected = abs_idx == state.selected_index();
                            if let Some(item) = matches.get(abs_idx) {
                                list = list.child(
                                    div()
                                        .id(("finder-row", abs_idx))
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .justify_between()
                                        .h(px(MODAL_ROW_H))
                                        .px(px(12.0))
                                        .mx(px(6.0))
                                        .rounded(px(6.0))
                                        .cursor_pointer()
                                        .when(selected, |row| row.bg(theme.accent_soft))
                                        .when(!selected, |row| row.hover(move |s| s.bg(hover_bg)))
                                        .child(
                                            div()
                                                .flex()
                                                .flex_row()
                                                .items_center()
                                                .gap(px(8.0))
                                                .min_w_0()
                                                .flex_1()
                                                .text_size(px(13.5))
                                                .child(Icon::FileText.render(
                                                    14.0,
                                                    if selected {
                                                        theme.accent
                                                    } else {
                                                        theme.text_muted
                                                    },
                                                ))
                                                .child(render_highlighted_chars(
                                                    &item.entry.display,
                                                    &item.indices,
                                                    theme,
                                                )),
                                        )
                                        .when(!item.entry.folder.is_empty(), |row| {
                                            row.child(
                                                div()
                                                    .flex_none()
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
                            } else if let Some(title) = create_title {
                                list = list.child(
                                    div()
                                        .id(("finder-create-row", abs_idx))
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .justify_between()
                                        .h(px(MODAL_ROW_H))
                                        .px(px(12.0))
                                        .mx(px(6.0))
                                        .rounded(px(6.0))
                                        .cursor_pointer()
                                        .when(selected, |row| row.bg(theme.accent_soft))
                                        .when(!selected, |row| row.hover(move |s| s.bg(hover_bg)))
                                        .child(
                                            div()
                                                .flex()
                                                .flex_row()
                                                .items_center()
                                                .gap(px(8.0))
                                                .text_size(px(13.5))
                                                .font_weight(FontWeight::MEDIUM)
                                                .text_color(theme.accent)
                                                .child(Icon::FileText.render(14.0, theme.accent))
                                                .child(SharedString::from(format!(
                                                    "Create note '{title}'"
                                                ))),
                                        )
                                        .child(
                                            div()
                                                .text_size(px(11.5))
                                                .text_color(theme.text_muted)
                                                .child("\u{21A9} create"),
                                        )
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
                }
                QuickOpenMode::Commands => {
                    let matches = state.command_matches();
                    let (start, end) = visible_window(state.selected_index(), matches.len());
                    if matches.is_empty() {
                        list = list.child(empty_modal_row(theme, "No matching commands"));
                    } else {
                        list = list.child(
                            div()
                                .px(px(14.0))
                                .pt(px(2.0))
                                .pb(px(4.0))
                                .text_size(px(11.0))
                                .font_weight(FontWeight::SEMIBOLD)
                                .text_color(theme.text_muted)
                                .child("Commands"),
                        );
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
                                    .cursor_pointer()
                                    .when(selected, |row| row.bg(theme.accent_soft))
                                    .when(!selected, |row| row.hover(move |s| s.bg(hover_bg)))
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
                                                    .text_size(px(12.0))
                                                    .text_color(theme.text_muted)
                                                    .child(item.info.category()),
                                            ),
                                    )
                                    .when_some(item.info.shortcut.clone(), |row, shortcut| {
                                        row.child(render_keycap(&shortcut, theme))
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
                        if !self.recent_commands.is_empty() {
                            let all_entries = self.registry.entries();
                            let recent_items: Vec<_> = self
                                .recent_commands
                                .iter()
                                .filter_map(|name| {
                                    all_entries.iter().find(|info| &info.name == name)
                                })
                                .filter(|info| {
                                    !matches[start..end].iter().any(|m| m.info.name == info.name)
                                })
                                .take(3)
                                .collect();
                            if !recent_items.is_empty() {
                                list = list.child(
                                    div()
                                        .px(px(14.0))
                                        .pt(px(8.0))
                                        .pb(px(4.0))
                                        .text_size(px(11.0))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .text_color(theme.text_muted)
                                        .child("Recently used"),
                                );
                                for (ridx, info) in recent_items.into_iter().enumerate() {
                                    let cmd_name = info.name.clone();
                                    list = list.child(
                                        div()
                                            .id(("palette-recent-row", ridx))
                                            .flex()
                                            .flex_row()
                                            .items_center()
                                            .justify_between()
                                            .h(px(MODAL_ROW_H))
                                            .px(px(14.0))
                                            .mx(px(6.0))
                                            .rounded(px(6.0))
                                            .cursor_pointer()
                                            .hover(move |s| s.bg(hover_bg))
                                            .child(
                                                div()
                                                    .flex()
                                                    .flex_row()
                                                    .items_center()
                                                    .gap(px(8.0))
                                                    .text_size(px(13.5))
                                                    .text_color(theme.text)
                                                    .child(SharedString::from(info.label.clone()))
                                                    .child(
                                                        div()
                                                            .text_size(px(12.0))
                                                            .text_color(theme.text_muted)
                                                            .child(info.category()),
                                                    ),
                                            )
                                            .when_some(info.shortcut.clone(), |row, shortcut| {
                                                row.child(render_keycap(&shortcut, theme))
                                            })
                                            .on_click(cx.listener(move |this, _, window, cx| {
                                                cx.stop_propagation();
                                                this.close_modal(window, cx);
                                                this.record_recent_command(cmd_name.clone());
                                                this.execute_command_name(&cmd_name, window, cx);
                                            })),
                                    );
                                }
                            }
                        }
                    }
                }
            },
            ModalOverlay::FullTextSearch(state) => {
                let all_matches = state.matches();
                let (start, end) = visible_window(state.selected_index(), all_matches.len());
                if let Some(progress) = self.indexing_progress {
                    list = list.child(self.render_indexing_progress(
                        progress,
                        "Building full-text index across vault notes.",
                    ));
                } else if state.query().trim().is_empty() {
                    list = list.child(empty_modal_row(theme, "Type to search notes"));
                } else if all_matches.is_empty() {
                    list = list.child(empty_modal_row(theme, "No matching notes"));
                } else {
                    let mut note_totals: HashMap<&str, usize> = HashMap::new();
                    for m in all_matches {
                        *note_totals.entry(m.display_path.as_str()).or_insert(0) += 1;
                    }
                    let mut visible_notes = std::collections::HashSet::new();
                    for m in &all_matches[start..end] {
                        visible_notes.insert(m.display_path.as_str());
                    }
                    let more_notes = note_totals.len().saturating_sub(visible_notes.len());
                    if more_notes > 0 {
                        footer_right = Some(format!(
                            "{more_notes} more {} \u{2193}",
                            if more_notes == 1 { "note" } else { "notes" }
                        ));
                    }
                    let mut last_path: Option<&str> = None;
                    for (idx, item) in all_matches[start..end].iter().enumerate() {
                        let abs_idx = start + idx;
                        let selected = abs_idx == state.selected_index();
                        if last_path != Some(item.display_path.as_str()) {
                            let is_first = last_path.is_none();
                            last_path = Some(item.display_path.as_str());
                            let total_for_note = note_totals
                                .get(item.display_path.as_str())
                                .copied()
                                .unwrap_or(1);
                            let note_title = tab_title(Some(&item.path));
                            let folder = item
                                .path
                                .parent()
                                .map(|p| p.to_string_lossy().replace('\\', "/"))
                                .unwrap_or_default();
                            let count_text = if total_for_note == 1 {
                                "1 match".to_owned()
                            } else {
                                format!("{total_for_note} matches")
                            };
                            list = list.child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .justify_between()
                                    .px(px(14.0))
                                    .pt(px(if is_first { 4.0 } else { 10.0 }))
                                    .pb(px(3.0))
                                    .child(
                                        div()
                                            .flex()
                                            .flex_row()
                                            .items_center()
                                            .gap(px(6.0))
                                            .min_w_0()
                                            .flex_1()
                                            .child(Icon::FileText.render(13.0, theme.text_muted))
                                            .child(
                                                div()
                                                    .text_size(px(12.5))
                                                    .font_weight(FontWeight::SEMIBOLD)
                                                    .text_color(theme.text)
                                                    .overflow_hidden()
                                                    .whitespace_nowrap()
                                                    .text_ellipsis()
                                                    .child(SharedString::from(note_title)),
                                            )
                                            .when(!folder.is_empty(), |el| {
                                                el.child(
                                                    div()
                                                        .text_size(px(11.5))
                                                        .text_color(theme.text_muted)
                                                        .child(SharedString::from(folder)),
                                                )
                                            }),
                                    )
                                    .child(
                                        div()
                                            .flex_none()
                                            .text_size(px(11.5))
                                            .text_color(theme.text_muted)
                                            .child(SharedString::from(count_text)),
                                    ),
                            );
                        }
                        list = list.child(
                            div()
                                .id(("search-row", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .gap(px(10.0))
                                .h(px(28.0))
                                .pl(px(24.0))
                                .pr(px(14.0))
                                .mx(px(6.0))
                                .rounded(px(6.0))
                                .cursor_pointer()
                                .when(selected, |row| row.bg(theme.accent_soft))
                                .when(!selected, |row| row.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .w(px(28.0))
                                        .flex_none()
                                        .font_family(theme.mono_font_family)
                                        .text_size(px(11.0))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(item.line.to_string())),
                                )
                                .child(div().flex_1().min_w_0().overflow_hidden().child(
                                    render_search_snippet(
                                        &item.snippet,
                                        item.highlight.as_ref(),
                                        theme,
                                    ),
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
                                .justify_between()
                                .h(px(MODAL_ROW_H))
                                .px(px(14.0))
                                .mx(px(6.0))
                                .rounded(px(6.0))
                                .cursor_pointer()
                                .when(selected, |r| r.bg(theme.accent_soft))
                                .when(!selected, |r| r.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(8.0))
                                        .text_size(px(13.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.accent)
                                        .child(Icon::Link.render(14.0, theme.accent))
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
                                .cursor_pointer()
                                .when(selected, |r| r.bg(theme.accent_soft))
                                .when(!selected, |r| r.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(8.0))
                                        .min_w_0()
                                        .flex_1()
                                        .text_size(px(13.5))
                                        .child(Icon::FileText.render(
                                            14.0,
                                            if selected {
                                                theme.accent
                                            } else {
                                                theme.text_muted
                                            },
                                        ))
                                        .child(render_highlighted_chars(
                                            &m.entry.display,
                                            &m.indices,
                                            theme,
                                        ))
                                        .when(!m.entry.folder.is_empty(), |r| {
                                            r.child(
                                                div()
                                                    .text_size(px(12.0))
                                                    .text_color(theme.text_muted)
                                                    .child(SharedString::from(
                                                        m.entry.folder.clone(),
                                                    )),
                                            )
                                        }),
                                )
                                .when(selected, |r| {
                                    r.child(
                                        div()
                                            .flex_none()
                                            .text_size(px(11.5))
                                            .text_color(theme.text_muted)
                                            .child("\u{21A9} link"),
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
                                .cursor_pointer()
                                .when(selected, |r| r.bg(theme.accent_soft))
                                .when(!selected, |r| r.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(8.0))
                                        .text_size(px(13.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.accent)
                                        .child(Icon::FileText.render(14.0, theme.accent))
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
            ModalOverlay::ConfirmCloseTab(_)
            | ModalOverlay::ConfirmTrash(_)
            | ModalOverlay::Settings
            | ModalOverlay::About => unreachable!(),
        }

        let card_base = div()
            .id("workspace-modal-card")
            .w(px(width))
            .bg(theme.surface)
            .rounded(px(10.0))
            .shadow(theme.popover_shadows())
            .overflow_hidden()
            .font_family(theme.ui_font_family)
            .track_focus(&self.modal_focus)
            .on_key_down(cx.listener(Self::on_modal_key_down))
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .on_scroll_wheel(cx.listener(Self::on_modal_scroll_wheel))
            .when_some(link_picker_header, |card, header_text| {
                card.child(
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .gap(px(8.0))
                        .h(px(34.0))
                        .px(px(16.0))
                        .bg(theme.surface_2)
                        .border_b_1()
                        .border_color(theme.border)
                        .text_size(px(12.5))
                        .font_weight(FontWeight::MEDIUM)
                        .text_color(theme.text)
                        .child(Icon::Link.render(13.0, theme.accent))
                        .child(SharedString::from(header_text)),
                )
            })
            .child(input_row)
            .child(list)
            .child(render_keybind_footer(
                footer_hints,
                footer_right.as_deref(),
                theme,
            ));
        let card = if self.reduced_motion {
            card_base.into_any_element()
        } else {
            card_base
                .with_animation(
                    ("modal-card-open", self.modal_open_id),
                    Animation::new(Duration::from_millis(MODAL_ANIM_MS))
                        .with_easing(ease_out_quint()),
                    |card, delta| {
                        let offset_y = MODAL_ANIM_SLIDE_PX * (1.0 - delta);
                        card.mt(px(offset_y)).opacity(0.25 + 0.75 * delta)
                    },
                )
                .into_any_element()
        };

        let scrim_base = div()
            .id("workspace-modal-scrim")
            .absolute()
            .inset_0()
            .occlude()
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
            .child(card);
        let scrim = if self.reduced_motion {
            scrim_base.into_any_element()
        } else {
            scrim_base
                .with_animation(
                    ("modal-scrim-open", self.modal_open_id),
                    Animation::new(Duration::from_millis(MODAL_ANIM_MS))
                        .with_easing(ease_out_quint()),
                    |scrim, delta| scrim.opacity(delta),
                )
                .into_any_element()
        };

        Some(scrim)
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
                .border_b_1()
                .border_color(theme.accent_line)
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

fn render_line_input_text(
    input: &LineInput,
    theme: &EditorTheme,
    caret_visible: bool,
    caret_h: f32,
) -> gpui::Div {
    let text = input.text();
    let caret_color = theme.caret;
    let caret_bar = move || {
        div()
            .w(px(1.5))
            .h(px(caret_h))
            .when(caret_visible, |el| el.bg(caret_color))
    };
    if input.has_selection() {
        let sel = input.selection();
        let before = text[..sel.start].to_owned();
        let selected = text[sel.start..sel.end].to_owned();
        let after = text[sel.end..].to_owned();
        div()
            .flex()
            .flex_row()
            .items_center()
            .text_color(theme.text)
            .when(!before.is_empty(), |el| {
                el.child(SharedString::from(before))
            })
            .child(
                div()
                    .rounded(px(2.0))
                    .bg(theme.accent_soft)
                    .text_color(theme.text)
                    .child(SharedString::from(selected)),
            )
            .when(!after.is_empty(), |el| el.child(SharedString::from(after)))
    } else {
        let before = input.before_cursor().to_owned();
        let after = input.after_cursor().to_owned();
        div()
            .flex()
            .flex_row()
            .items_center()
            .text_color(theme.text)
            .when(!before.is_empty(), |el| {
                el.child(SharedString::from(before))
            })
            .child(caret_bar())
            .when(!after.is_empty(), |el| el.child(SharedString::from(after)))
    }
}

fn render_backlink_snippet(
    snippet: &str,
    highlight: &std::ops::Range<usize>,
    theme: &EditorTheme,
) -> impl IntoElement {
    let valid_range = highlight.start < highlight.end
        && highlight.end <= snippet.len()
        && snippet.is_char_boundary(highlight.start)
        && snippet.is_char_boundary(highlight.end);
    let styled = if valid_range {
        StyledText::new(snippet.to_owned()).with_highlights([(
            highlight.clone(),
            HighlightStyle {
                color: Some(theme.link),
                underline: Some(UnderlineStyle {
                    color: Some(theme.link_underline),
                    thickness: px(1.0),
                    wavy: false,
                }),
                ..Default::default()
            },
        )])
    } else {
        StyledText::new(snippet.to_owned())
    };
    div()
        .w_full()
        .font_family(theme.body_font_family)
        .text_size(px(13.0))
        .line_height(px(19.0))
        .text_color(theme.text_secondary)
        .child(styled)
}

fn render_search_snippet(
    snippet: &str,
    highlight: Option<&std::ops::Range<usize>>,
    theme: &EditorTheme,
) -> impl IntoElement {
    let base = div()
        .flex()
        .flex_row()
        .items_center()
        .font_family(theme.body_font_family)
        .text_size(px(13.0))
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

fn normalize_path_for_match(path: &Path) -> PathBuf {
    if let Ok(resolved) = fs::canonicalize(path) {
        return resolved;
    }
    if let (Some(parent), Some(name)) = (path.parent(), path.file_name())
        && let Ok(resolved_parent) = fs::canonicalize(parent)
    {
        return resolved_parent.join(name);
    }
    path.to_path_buf()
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
        if self.tree_drag_source.is_some() && !cx.has_active_drag() {
            self.tree_drag_source = None;
            self.tree_drag_ghost = None;
        }
        let theme = self.theme.clone();
        self.ensure_tab_scrolls();
        let focused = self.workspace.focused_pane();
        let titlebar = self.render_titlebar(cx);
        let main_area = if self.agenda_open {
            div()
                .flex()
                .flex_col()
                .flex_1()
                .min_w_0()
                .h_full()
                .child(self.render_agenda_view(cx))
        } else {
            let pane_count = self.workspace.panes().len();
            let mut panes = div().flex().flex_row().flex_1().min_w_0().h_full();
            for pane in 0..pane_count {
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
                } else if pane == focused && self.is_empty_vault_screen_visible() {
                    content = content.child(self.render_empty_vault_screen(cx));
                }
                let mut pane_col = div()
                    .flex()
                    .flex_col()
                    .flex_1()
                    .min_w_0()
                    .h_full()
                    .when(pane > 0, |column| {
                        column.border_l_1().border_color(theme.border)
                    });
                if pane_count > 1 {
                    let indicator_color = if pane == focused {
                        theme.accent.alpha(0.75)
                    } else {
                        gpui::Hsla::transparent_black()
                    };
                    pane_col = pane_col.child(div().w_full().h(px(2.0)).bg(indicator_color));
                }
                panes = panes.child(pane_col.child(content));
            }
            panes
        };
        let mut body = div().flex().flex_row().flex_1().w_full().min_h_0();
        if self.sidebar_open {
            body = body.child(self.render_file_tree_sidebar(window, cx));
        }
        body = body.child(main_area);
        if self.is_backlinks_panel_visible() {
            body = body.child(self.render_backlinks_panel(window, cx));
        }
        if self.is_versions_panel_visible() {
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
            .capture_key_down(cx.listener(|this, event: &KeyDownEvent, _, cx| {
                if this.context_menu.is_some() && event.keystroke.key == "escape" {
                    this.context_menu = None;
                    cx.stop_propagation();
                    cx.notify();
                }
            }))
            .on_mouse_move(cx.listener(|this, event: &MouseMoveEvent, _, cx| {
                if this.sidebar_resizing {
                    this.sidebar_width = clamp_sidebar_width(
                        f32::from(event.position.x) - this.sidebar_resize_offset,
                    );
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
            .on_mouse_up_out(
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
            .on_action(cx.listener(Self::on_new_note))
            .on_action(cx.listener(Self::on_new_folder))
            .on_action(cx.listener(Self::on_delete_entry))
            .on_action(cx.listener(Self::on_reveal_in_finder))
            .on_action(cx.listener(Self::on_duplicate_note))
            .on_action(cx.listener(Self::on_copy_relative_path))
            .on_action(cx.listener(Self::on_copy_link))
            .on_action(cx.listener(Self::on_close_active_tab))
            .on_action(cx.listener(Self::on_reopen_closed_tab))
            .on_action(cx.listener(Self::on_next_tab))
            .on_action(cx.listener(Self::on_prev_tab))
            .on_action(cx.listener(Self::on_switch_to_tab_1))
            .on_action(cx.listener(Self::on_switch_to_tab_2))
            .on_action(cx.listener(Self::on_switch_to_tab_3))
            .on_action(cx.listener(Self::on_switch_to_tab_4))
            .on_action(cx.listener(Self::on_switch_to_tab_5))
            .on_action(cx.listener(Self::on_switch_to_tab_6))
            .on_action(cx.listener(Self::on_switch_to_tab_7))
            .on_action(cx.listener(Self::on_switch_to_tab_8))
            .on_action(cx.listener(Self::on_switch_to_tab_9))
            .on_action(cx.listener(Self::on_open_settings))
            .on_action(cx.listener(Self::on_about_anthology))
            .on_action(cx.listener(Self::on_hide_app))
            .on_action(cx.listener(Self::on_minimize_window))
            .on_action(cx.listener(Self::on_toggle_full_screen))
            .on_action(cx.listener(Self::on_zoom_in))
            .on_action(cx.listener(Self::on_zoom_out))
            .on_action(cx.listener(Self::on_reset_zoom))
            .on_action(cx.listener(Self::on_toggle_sidebar))
            .on_action(cx.listener(Self::on_reveal_current_note))
            .on_action(cx.listener(Self::on_toggle_theme))
            .on_action(cx.listener(Self::on_open_file_finder))
            .on_action(cx.listener(Self::on_open_command_palette))
            .on_action(cx.listener(Self::on_open_full_text_search))
            .on_action(cx.listener(Self::on_open_vault_picker))
            .on_action(cx.listener(Self::on_open_link_picker))
            .on_action(cx.listener(Self::on_rename_note))
            .on_action(cx.listener(Self::on_toggle_versions_panel))
            .on_action(cx.listener(Self::on_toggle_agenda))
            .on_action(cx.listener(Self::on_toggle_backlinks))
            .on_action(cx.listener(Self::on_toggle_outline))
            .child(titlebar)
            .children(self.render_evicted_banner(cx))
            .child(body)
            .child(self.render_status_bar(cx))
            .when_some(self.toast_message.clone(), |root, toast| {
                let has_undo = self.pending_rename_undo.is_some();
                let is_error = self.toast_kind == ToastKind::Error;
                let toast_hover = theme.hover;
                let toast_icon = if is_error {
                    Icon::AlertTriangle.render(14.0, theme.danger)
                } else {
                    Icon::Check.render(14.0, theme.success)
                };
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
                                .flex_row()
                                .items_center()
                                .gap(px(10.0))
                                .h(px(TOAST_H))
                                .px(px(14.0))
                                .rounded(px(8.0))
                                .bg(theme.surface)
                                .when(is_error, |el| el.border_1().border_color(theme.danger_line))
                                .shadow(theme.popover_shadows())
                                .font_family(theme.ui_font_family)
                                .text_size(px(13.0))
                                .text_color(theme.text)
                                .child(toast_icon)
                                .child(SharedString::from(toast))
                                .when(has_undo, |box_el| {
                                    box_el.child(
                                        div()
                                            .id("workspace-toast-undo")
                                            .flex()
                                            .items_center()
                                            .h(px(24.0))
                                            .px(px(8.0))
                                            .rounded(px(5.0))
                                            .text_size(px(12.5))
                                            .font_weight(FontWeight::MEDIUM)
                                            .text_color(theme.accent)
                                            .cursor_pointer()
                                            .hover(move |s| s.bg(toast_hover))
                                            .child("Undo")
                                            .on_click(cx.listener(|this, _, window, cx| {
                                                cx.stop_propagation();
                                                let _ = this.undo_last_rename(window, cx);
                                            })),
                                    )
                                }),
                        ),
                )
            })
            .children(self.render_modal(now, cx))
            .children(self.render_context_menu(window, cx))
    }
}

impl WorkspaceView {
    fn render_empty_vault_screen(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let theme = self.theme.clone();
        let hover_bg = theme.hover;
        let heading = self.empty_vault_heading().unwrap_or_default();
        let path_text = self
            .vault
            .as_ref()
            .map(|v| shorten_home_path(v.root()))
            .unwrap_or_default();

        let actions = [
            ("New note", "\u{2318}N", 0usize),
            ("Find or create", "\u{2318}P", 1usize),
            ("Command palette", "\u{21E7}\u{2318}P", 2usize),
            ("Open another vault", "\u{21E7}\u{2318}O", 3usize),
        ];

        let mut action_list = div().flex().flex_col().gap(px(2.0)).w(px(300.0));
        for (label, shortcut, kind) in actions {
            let row = div()
                .id(("empty-vault-action", kind))
                .flex()
                .flex_row()
                .items_center()
                .justify_between()
                .h(px(34.0))
                .px(px(12.0))
                .rounded(px(6.0))
                .cursor_pointer()
                .hover(move |s| s.bg(hover_bg))
                .on_mouse_down(
                    MouseButton::Left,
                    cx.listener(move |this, _, window, cx| match kind {
                        0 => {
                            this.create_new_note(window, cx);
                        }
                        1 => {
                            this.open_quick_open(QuickOpenMode::Files, window, cx);
                        }
                        2 => {
                            this.open_quick_open(QuickOpenMode::Commands, window, cx);
                        }
                        _ => {
                            this.open_vault_picker(window, cx);
                        }
                    }),
                )
                .child(
                    div()
                        .text_size(px(13.0))
                        .text_color(theme.text)
                        .child(label),
                )
                .child(render_keycap(shortcut, &theme));
            action_list = action_list.child(row);
        }

        let subtitle = format!("Notes live as plain .md files in {path_text}");

        div()
            .flex()
            .flex_col()
            .flex_1()
            .size_full()
            .items_center()
            .justify_center()
            .gap(px(10.0))
            .bg(theme.bg)
            .font_family(theme.ui_font_family)
            .child(
                div()
                    .font_family(theme.body_font_family)
                    .text_size(px(22.0))
                    .font_weight(FontWeight::BOLD)
                    .text_color(theme.text)
                    .child(SharedString::from(heading)),
            )
            .child(
                div()
                    .text_size(px(13.0))
                    .text_color(theme.text_muted)
                    .child(SharedString::from(subtitle)),
            )
            .child(div().pt(px(10.0)).child(action_list))
    }

    fn open_file_tree_file_context_menu(
        &mut self,
        rel_path: PathBuf,
        is_markdown: bool,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let parent_folder = rel_path.parent().map(Path::to_path_buf).unwrap_or_default();
        let mut items = vec![ContextMenuItem::Action {
            label: "Open",
            shortcut: None,
            destructive: false,
            action: ContextMenuAction::OpenFile(rel_path.clone(), false),
        }];
        if is_markdown {
            items.push(ContextMenuItem::Action {
                label: "Open in Split",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::OpenFile(rel_path.clone(), true),
            });
        }
        items.extend([
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(parent_folder.clone()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(parent_folder),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Rename",
                shortcut: Some("F2"),
                destructive: false,
                action: ContextMenuAction::RenameTreeEntry(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Duplicate",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::DuplicateFile(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Copy Relative Path",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyRelativePath(rel_path.clone()),
            },
        ]);
        if is_markdown {
            items.push(ContextMenuItem::Action {
                label: "Copy Link",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyLink(rel_path.clone()),
            });
        }
        items.extend([
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Move to Trash\u{2026}",
                shortcut: Some("\u{2318}\u{232B}"),
                destructive: true,
                action: ContextMenuAction::TrashEntry(rel_path, false),
            },
        ]);
        self.context_menu = Some(ContextMenuState { position, items });
        window.focus(&self.context_menu_focus);
        cx.notify();
    }

    fn open_file_tree_folder_context_menu(
        &mut self,
        rel_path: PathBuf,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let items = vec![
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(rel_path.clone()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Rename",
                shortcut: Some("F2"),
                destructive: false,
                action: ContextMenuAction::RenameTreeEntry(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(rel_path.clone()),
            },
            ContextMenuItem::Action {
                label: "Copy Relative Path",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CopyRelativePath(rel_path.clone()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Move to Trash\u{2026}",
                shortcut: Some("\u{2318}\u{232B}"),
                destructive: true,
                action: ContextMenuAction::TrashEntry(rel_path, true),
            },
        ];
        self.context_menu = Some(ContextMenuState { position, items });
        window.focus(&self.context_menu_focus);
        cx.notify();
    }

    pub fn open_file_tree_empty_context_menu(
        &mut self,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let items = vec![
            ContextMenuItem::Action {
                label: "New Note",
                shortcut: Some("\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewNoteInFolder(PathBuf::new()),
            },
            ContextMenuItem::Action {
                label: "New Folder",
                shortcut: Some("\u{21E7}\u{2318}N"),
                destructive: false,
                action: ContextMenuAction::NewFolderInFolder(PathBuf::new()),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Reveal in Finder",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::RevealInFinder(PathBuf::new()),
            },
        ];
        self.context_menu = Some(ContextMenuState { position, items });
        window.focus(&self.context_menu_focus);
        cx.notify();
    }

    fn open_tab_context_menu(
        &mut self,
        pane: usize,
        index: usize,
        position: gpui::Point<gpui::Pixels>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let rel_path = self
            .workspace
            .panes()
            .get(pane)
            .and_then(|p| p.tabs().get(index))
            .and_then(|tab| {
                tab.editor
                    .read(cx)
                    .note()
                    .text()
                    .file_path()
                    .map(Path::to_path_buf)
            })
            .and_then(|abs| {
                let root = self.vault.as_ref()?.root();
                vault_relative_path(root, &abs)
            });

        let mut items = vec![
            ContextMenuItem::Action {
                label: "Close",
                shortcut: Some("\u{2318}W"),
                destructive: false,
                action: ContextMenuAction::CloseTab(pane, index),
            },
            ContextMenuItem::Action {
                label: "Close Other Tabs",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CloseOtherTabs(pane, index),
            },
            ContextMenuItem::Action {
                label: "Close All Tabs",
                shortcut: None,
                destructive: false,
                action: ContextMenuAction::CloseAllTabs(pane),
            },
            ContextMenuItem::Separator,
            ContextMenuItem::Action {
                label: "Split Right",
                shortcut: Some("\u{2318}\\"),
                destructive: false,
                action: ContextMenuAction::SplitRightTab(pane, index),
            },
        ];
        if let Some(rel) = rel_path {
            items.extend([
                ContextMenuItem::Separator,
                ContextMenuItem::Action {
                    label: "Reveal in Finder",
                    shortcut: None,
                    destructive: false,
                    action: ContextMenuAction::RevealInFinder(rel.clone()),
                },
                ContextMenuItem::Action {
                    label: "Copy Relative Path",
                    shortcut: None,
                    destructive: false,
                    action: ContextMenuAction::CopyRelativePath(rel.clone()),
                },
                ContextMenuItem::Separator,
                ContextMenuItem::Action {
                    label: "Move to Trash\u{2026}",
                    shortcut: None,
                    destructive: true,
                    action: ContextMenuAction::TrashEntry(rel, false),
                },
            ]);
        }
        self.context_menu = Some(ContextMenuState { position, items });
        window.focus(&self.context_menu_focus);
        cx.notify();
    }

    fn close_context_menu(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        if self.context_menu.take().is_some() {
            self.focus_current(window, cx);
            cx.notify();
        }
    }

    fn execute_context_menu_action(
        &mut self,
        action: ContextMenuAction,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.context_menu = None;
        match action {
            ContextMenuAction::OpenFile(rel, split) => {
                if crate::fuzzy_finder::is_markdown_path(&rel) {
                    self.open_note_path(&rel, split, None, window, cx);
                } else {
                    self.open_non_markdown_file(&rel, window, cx);
                }
            }
            ContextMenuAction::NewNoteInFolder(folder) => {
                self.new_note_in_folder(&folder, window, cx);
            }
            ContextMenuAction::NewFolderInFolder(folder) => {
                self.new_folder_in_folder(&folder, window, cx);
            }
            ContextMenuAction::RenameTreeEntry(rel) => {
                if self.file_tree.start_inline_rename_for_path(&rel) {
                    window.focus(&self.file_tree_focus);
                    cx.notify();
                }
            }
            ContextMenuAction::DuplicateFile(rel) => {
                if let Err(err) = self.duplicate_file_path(&rel, window, cx) {
                    self.show_error_toast(err, window, cx);
                }
            }
            ContextMenuAction::RevealInFinder(rel) => {
                self.reveal_path_in_finder(&rel, window, cx);
            }
            ContextMenuAction::CopyRelativePath(rel) => {
                self.copy_relative_path(&rel, window, cx);
            }
            ContextMenuAction::CopyLink(rel) => {
                self.copy_note_link(&rel, window, cx);
            }
            ContextMenuAction::TrashEntry(rel, is_folder) => {
                self.request_trash_entry(rel, is_folder, window, cx);
            }
            ContextMenuAction::CloseTab(pane, index) => {
                self.request_close_tab(pane, index, window, cx);
            }
            ContextMenuAction::CloseOtherTabs(pane, index) => {
                self.close_other_tabs(pane, index, window, cx);
            }
            ContextMenuAction::CloseAllTabs(pane) => {
                self.close_all_tabs(pane, window, cx);
            }
            ContextMenuAction::SplitRightTab(pane, index) => {
                if self.workspace.activate_tab(pane, index) {
                    self.on_split_right(&SplitRight, window, cx);
                }
            }
        }
        cx.notify();
    }

    fn render_context_menu(
        &self,
        window: &Window,
        cx: &mut Context<Self>,
    ) -> Option<gpui::AnyElement> {
        let menu = self.context_menu.as_ref()?;
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let danger_soft = theme.danger_soft;
        let menu_w = 210.0_f32;
        let estimated_h = menu.items.iter().fold(12.0_f32, |acc, item| {
            acc + match item {
                ContextMenuItem::Action { .. } => 28.0,
                ContextMenuItem::Separator => 9.0,
            }
        });
        let viewport = window.viewport_size();
        let max_x = (f32::from(viewport.width) - menu_w - 8.0).max(8.0);
        let max_y = (f32::from(viewport.height) - estimated_h - 8.0).max(8.0);
        let left = f32::from(menu.position.x).clamp(8.0, max_x);
        let top = f32::from(menu.position.y).clamp(8.0, max_y);

        let mut popup = div()
            .id("context-menu-popup")
            .absolute()
            .left(px(left))
            .top(px(top))
            .w(px(menu_w))
            .py(px(5.0))
            .px(px(5.0))
            .rounded(px(8.0))
            .bg(theme.surface)
            .border_1()
            .border_color(theme.border)
            .shadow(theme.popover_shadows())
            .font_family(theme.ui_font_family)
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .on_mouse_down(MouseButton::Right, |_, _, cx| cx.stop_propagation());

        for (idx, item) in menu.items.iter().enumerate() {
            match item {
                ContextMenuItem::Separator => {
                    popup = popup.child(div().h(px(1.0)).my(px(4.0)).mx(px(4.0)).bg(theme.border));
                }
                ContextMenuItem::Action {
                    label,
                    shortcut,
                    destructive,
                    action,
                } => {
                    let action = action.clone();
                    let text_color = if *destructive {
                        theme.danger
                    } else {
                        theme.text
                    };
                    let item_hover = if *destructive { danger_soft } else { hover_bg };
                    let mut row = div()
                        .id(("context-menu-item", idx))
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .h(px(26.0))
                        .px(px(8.0))
                        .rounded(px(5.0))
                        .text_size(px(12.5))
                        .text_color(text_color)
                        .cursor_pointer()
                        .hover(move |s| s.bg(item_hover))
                        .child(*label)
                        .on_click(cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            this.execute_context_menu_action(action.clone(), window, cx);
                        }));
                    if let Some(shortcut) = shortcut {
                        row = row.child(
                            div()
                                .text_size(px(11.0))
                                .text_color(theme.text_muted)
                                .child(*shortcut),
                        );
                    }
                    popup = popup.child(row);
                }
            }
        }

        Some(
            div()
                .id("context-menu-scrim")
                .occlude()
                .absolute()
                .inset_0()
                .track_focus(&self.context_menu_focus)
                .on_key_down(cx.listener(|this, event: &KeyDownEvent, window, cx| {
                    if event.keystroke.key == "escape" {
                        this.close_context_menu(window, cx);
                        cx.stop_propagation();
                    }
                }))
                .on_mouse_down(
                    MouseButton::Left,
                    cx.listener(|this, _, window, cx| {
                        this.close_context_menu(window, cx);
                    }),
                )
                .on_mouse_down(
                    MouseButton::Right,
                    cx.listener(|this, _, window, cx| {
                        this.close_context_menu(window, cx);
                    }),
                )
                .child(popup)
                .into_any_element(),
        )
    }

    fn render_settings_modal(&self, cx: &mut Context<Self>) -> gpui::AnyElement {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let current_theme = self.settings.theme;
        let current_font = self.settings.body_font_size;
        let current_vim = self.settings.vim_enabled;
        let current_lines = self.settings.line_numbers;
        let current_outline = self.settings.show_outline;

        let theme_options = [
            ("System", ThemePreference::System, "settings-theme-system"),
            ("Light", ThemePreference::Light, "settings-theme-light"),
            ("Dark", ThemePreference::Dark, "settings-theme-dark"),
        ];
        let mut theme_group = div()
            .flex()
            .flex_row()
            .items_center()
            .p(px(2.0))
            .gap(px(2.0))
            .rounded(px(6.0))
            .bg(theme.surface_2)
            .border_1()
            .border_color(theme.border);
        for (label, pref, id) in theme_options {
            let active = current_theme == pref;
            theme_group = theme_group.child(
                div()
                    .id(id)
                    .px(px(10.0))
                    .h(px(24.0))
                    .flex()
                    .items_center()
                    .rounded(px(4.0))
                    .text_size(px(12.0))
                    .font_weight(FontWeight::MEDIUM)
                    .cursor_pointer()
                    .when(active, |el| {
                        el.bg(theme.surface)
                            .text_color(theme.text)
                            .border_1()
                            .border_color(theme.border)
                    })
                    .when(!active, |el| {
                        el.text_color(theme.text_muted)
                            .hover(move |s| s.bg(hover_bg))
                    })
                    .child(label)
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        this.set_theme_preference(pref, window, cx);
                    })),
            );
        }

        let line_options = [
            ("Off", LineNumbersMode::Off, "settings-lines-off"),
            (
                "Absolute",
                LineNumbersMode::Absolute,
                "settings-lines-absolute",
            ),
            (
                "Relative",
                LineNumbersMode::Relative,
                "settings-lines-relative",
            ),
        ];
        let mut lines_group = div()
            .flex()
            .flex_row()
            .items_center()
            .p(px(2.0))
            .gap(px(2.0))
            .rounded(px(6.0))
            .bg(theme.surface_2)
            .border_1()
            .border_color(theme.border);
        for (label, mode, id) in line_options {
            let active = current_lines == mode;
            lines_group = lines_group.child(
                div()
                    .id(id)
                    .px(px(10.0))
                    .h(px(24.0))
                    .flex()
                    .items_center()
                    .rounded(px(4.0))
                    .text_size(px(12.0))
                    .font_weight(FontWeight::MEDIUM)
                    .cursor_pointer()
                    .when(active, |el| {
                        el.bg(theme.surface)
                            .text_color(theme.text)
                            .border_1()
                            .border_color(theme.border)
                    })
                    .when(!active, |el| {
                        el.text_color(theme.text_muted)
                            .hover(move |s| s.bg(hover_bg))
                    })
                    .child(label)
                    .on_click(cx.listener(move |this, _, window, cx| {
                        cx.stop_propagation();
                        this.set_line_numbers_mode(mode, window, cx);
                    })),
            );
        }

        let font_controls = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(6.0))
            .child(
                div()
                    .id("settings-zoom-out")
                    .w(px(26.0))
                    .h(px(26.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .rounded(px(6.0))
                    .border_1()
                    .border_color(theme.border_strong)
                    .text_size(px(13.0))
                    .text_color(theme.text)
                    .cursor_pointer()
                    .hover(move |s| s.bg(hover_bg))
                    .tooltip(a11y_tooltip(
                        "Decrease Font Size (\u{2318}-)",
                        theme.clone(),
                    ))
                    .child("-")
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        let _ = this.zoom_out(window, cx);
                    })),
            )
            .child(
                div()
                    .w(px(46.0))
                    .flex()
                    .justify_center()
                    .text_size(px(12.5))
                    .font_weight(FontWeight::MEDIUM)
                    .text_color(theme.text)
                    .child(SharedString::from(format!(
                        "{} px",
                        current_font.round() as u32
                    ))),
            )
            .child(
                div()
                    .id("settings-zoom-in")
                    .w(px(26.0))
                    .h(px(26.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .rounded(px(6.0))
                    .border_1()
                    .border_color(theme.border_strong)
                    .text_size(px(13.0))
                    .text_color(theme.text)
                    .cursor_pointer()
                    .hover(move |s| s.bg(hover_bg))
                    .tooltip(a11y_tooltip(
                        "Increase Font Size (\u{2318}+)",
                        theme.clone(),
                    ))
                    .child("+")
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        let _ = this.zoom_in(window, cx);
                    })),
            )
            .child(
                div()
                    .id("settings-zoom-reset")
                    .px(px(8.0))
                    .h(px(26.0))
                    .flex()
                    .items_center()
                    .rounded(px(6.0))
                    .border_1()
                    .border_color(theme.border)
                    .text_size(px(12.0))
                    .text_color(theme.text_secondary)
                    .cursor_pointer()
                    .hover(move |s| s.bg(hover_bg))
                    .child("Reset")
                    .on_click(cx.listener(|this, _, window, cx| {
                        cx.stop_propagation();
                        let _ = this.reset_zoom(window, cx);
                    })),
            );

        let vim_toggle = div()
            .id("settings-vim-toggle")
            .px(px(12.0))
            .h(px(26.0))
            .flex()
            .items_center()
            .rounded(px(6.0))
            .border_1()
            .cursor_pointer()
            .text_size(px(12.0))
            .font_weight(FontWeight::MEDIUM)
            .when(current_vim, |el| {
                el.bg(theme.accent)
                    .border_color(theme.accent)
                    .text_color(theme.accent_ink)
            })
            .when(!current_vim, |el| {
                el.bg(theme.surface_2)
                    .border_color(theme.border_strong)
                    .text_color(theme.text_secondary)
                    .hover(move |s| s.bg(hover_bg))
            })
            .child(if current_vim { "Enabled" } else { "Off" })
            .on_click(cx.listener(|this, _, window, cx| {
                cx.stop_propagation();
                this.toggle_global_vim(window, cx);
            }));

        let outline_toggle = div()
            .id("settings-outline-toggle")
            .px(px(12.0))
            .h(px(26.0))
            .flex()
            .items_center()
            .rounded(px(6.0))
            .border_1()
            .cursor_pointer()
            .text_size(px(12.0))
            .font_weight(FontWeight::MEDIUM)
            .when(current_outline, |el| {
                el.bg(theme.accent)
                    .border_color(theme.accent)
                    .text_color(theme.accent_ink)
            })
            .when(!current_outline, |el| {
                el.bg(theme.surface_2)
                    .border_color(theme.border_strong)
                    .text_color(theme.text_secondary)
                    .hover(move |s| s.bg(hover_bg))
            })
            .child(if current_outline { "Enabled" } else { "Off" })
            .on_click(cx.listener(|this, _, window, cx| {
                cx.stop_propagation();
                this.toggle_outline(window, cx);
            }));

        let sheet = div()
            .id("settings-sheet")
            .flex()
            .flex_col()
            .gap(px(16.0))
            .w(px(460.0))
            .p(px(20.0))
            .bg(theme.surface)
            .rounded(px(10.0))
            .border_1()
            .border_color(theme.border)
            .shadow(theme.popover_shadows())
            .font_family(theme.ui_font_family)
            .track_focus(&self.modal_focus)
            .on_key_down(cx.listener(Self::on_modal_key_down))
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(15.0))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(theme.text)
                            .child("Settings"),
                    )
                    .child(
                        div()
                            .id("settings-close")
                            .flex()
                            .items_center()
                            .justify_center()
                            .w(px(24.0))
                            .h(px(24.0))
                            .rounded(px(5.0))
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .tooltip(a11y_tooltip("Close Settings (Esc)", theme.clone()))
                            .child(Icon::Close.render(12.0, theme.text_muted))
                            .on_click(cx.listener(|this, _, window, cx| {
                                cx.stop_propagation();
                                this.close_modal(window, cx);
                            })),
                    ),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text)
                            .child("Theme"),
                    )
                    .child(theme_group),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text)
                            .child("Font Size"),
                    )
                    .child(font_controls),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text)
                            .child("Vim Mode"),
                    )
                    .child(vim_toggle),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text)
                            .child("Line Numbers"),
                    )
                    .child(lines_group),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .child(
                        div()
                            .text_size(px(13.0))
                            .text_color(theme.text)
                            .child("Document Outline"),
                    )
                    .child(outline_toggle),
            );

        div()
            .id("settings-backdrop")
            .occlude()
            .absolute()
            .inset_0()
            .flex()
            .items_center()
            .justify_center()
            .bg(theme.scrim)
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, window, cx| {
                    this.close_modal(window, cx);
                }),
            )
            .child(sheet)
            .into_any_element()
    }

    fn render_about_modal(&self, cx: &mut Context<Self>) -> gpui::AnyElement {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let version = env!("CARGO_PKG_VERSION");
        let sheet = div()
            .id("about-sheet")
            .flex()
            .flex_col()
            .items_center()
            .gap(px(10.0))
            .w(px(320.0))
            .p(px(20.0))
            .bg(theme.surface)
            .rounded(px(10.0))
            .border_1()
            .border_color(theme.border)
            .shadow(theme.popover_shadows())
            .font_family(theme.ui_font_family)
            .track_focus(&self.modal_focus)
            .on_key_down(cx.listener(Self::on_modal_key_down))
            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
            .child(
                div()
                    .text_size(px(16.0))
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.text)
                    .child("Anthology"),
            )
            .child(
                div()
                    .text_size(px(12.5))
                    .text_color(theme.text_muted)
                    .child(SharedString::from(format!("Version {version}"))),
            )
            .child(
                div().pt(px(6.0)).child(
                    div()
                        .id("about-close")
                        .px(px(14.0))
                        .h(px(30.0))
                        .flex()
                        .items_center()
                        .rounded(px(6.0))
                        .border_1()
                        .border_color(theme.border_strong)
                        .text_size(px(12.5))
                        .text_color(theme.text)
                        .cursor_pointer()
                        .hover(move |s| s.bg(hover_bg))
                        .child("Done")
                        .on_click(cx.listener(|this, _, window, cx| {
                            cx.stop_propagation();
                            this.close_modal(window, cx);
                        })),
                ),
            );

        div()
            .id("about-backdrop")
            .occlude()
            .absolute()
            .inset_0()
            .flex()
            .items_center()
            .justify_center()
            .bg(theme.scrim)
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, window, cx| {
                    this.close_modal(window, cx);
                }),
            )
            .child(sheet)
            .into_any_element()
    }
}
