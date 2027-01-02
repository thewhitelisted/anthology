pub mod a11y;
pub mod agenda_panel;
pub mod agenda_view;
pub mod backlinks;
pub mod caret_blink;
pub mod clock;
mod cluster_stops;
mod code_highlight;
pub mod command_palette;
pub mod command_registry;
pub mod crash_log;
pub mod date_popover;
pub mod draft_recovery;
mod editor_banners;
mod editor_images;
pub mod editor_state;
pub mod editor_view;
pub mod emphasis_word;
pub mod file_tree;
pub mod find_bar;
pub mod fonts;
pub mod full_text_search;
pub mod fuzzy_finder;
pub mod icons;
pub mod images;
pub mod integrity;
pub mod launch;
pub mod layout_adapter;
pub mod line_input;
pub mod links_ui;
pub mod list_editing;
pub mod math_cache;
pub mod math_snippets;
pub mod mouse_selection;
pub mod note_views;
pub mod outline;
pub mod pill;
pub mod quick_open;
pub mod session;
pub mod settings;
pub mod shaper;
pub mod sidebar_panel;
pub mod task_feedback;
pub mod task_line;
pub mod theme;
pub mod ui_chrome;
pub mod vault;
pub mod vault_picker;
pub mod vault_picker_window;
pub mod versions;
pub mod versions_panel;
pub mod vim_host;
pub mod workspace;
pub mod workspace_view;

pub use a11y::{
    A11yTooltip, LABEL_AGENDA_CHECKBOX, LABEL_AGENDA_REPEAT, LABEL_CLOSE_DIRTY_TAB,
    LABEL_CLOSE_TAB, LABEL_CLOSE_VERSIONS_PANEL, LABEL_DISMISS_NOTICE, LABEL_HIDE_SIDEBAR,
    LABEL_READ_ONLY_NON_UTF8, LABEL_REMOVE_MISSING_VAULT, LABEL_SHOW_SIDEBAR,
    LABEL_TAB_DOWNLOADING, LABEL_TOGGLE_AGENDA, LABEL_TOGGLE_BACKLINKS, LABEL_TOGGLE_VERSIONS,
    REDUCED_MOTION_ENV, a11y_tooltip, agenda_ignored_token_label, agenda_section_flagged_label,
    modal_animation_duration, parse_reduced_motion_value, prefers_reduced_motion,
    resolve_reduced_motion,
};
pub use agenda_panel::AgendaPanel;
pub use agenda_view::{
    AgendaNavItem, AgendaState, AgendaTaskItem, SECTION_ORDER, section_title,
    split_title_and_inline_tags,
};
pub use backlinks::{BacklinkEntry, BacklinksPanelState, VaultBacklinksIndex};
pub use caret_blink::CaretBlink;
pub use cluster_stops::cluster_stops;
pub use command_palette::{CommandMatch, CommandPaletteState, rank_commands};
pub use command_registry::{
    CommandAction, CommandInfo, CommandRegistry, CommandResult, RepeatCompletion, TaskCommand,
    repeat_completion_toast,
};
pub use crash_log::{
    CrashReport, DEFAULT_MAX_CRASH_LOGS, crash_log_dir_for_home, crash_log_filename,
    default_crash_log_dir, install_panic_hook, install_panic_hook_in, is_crash_log_filename,
    prune_crash_logs, write_crash_log,
};
pub use date_popover::{
    DATE_POPOVER_W, DatePopoverKind, DatePopoverPreview, DatePopoverState, DatePopoverTrigger,
    existing_sched_on_line, is_editable_date_pill, is_task_line_at,
};
pub use editor_state::{
    BufferChange, BufferState, DocumentSource, EditStamp, EditorSaveError, EditorState,
    MOUSE_DRAG_THRESHOLD_PX, MouseDragTracker, ViewPosition, derive_draft_stem,
    resolve_draft_save_path,
};
pub use editor_view::{
    CancelTask, CaretRect, ConflictKeepMine, ConflictTakeTheirs, Copy, Cut, DeleteToLineEnd,
    DeleteToLineStart, DeleteWordBackward, DeleteWordForward, DocumentEnd, DocumentStart,
    EditorContextMenuState, EditorEvent, EditorStatus, EditorView, FindNext, FindPrev, OpenFind,
    OpenFindReplace, OverlayScrollbarGeometry, Paste, Quit, Redo, Save, SelectAll,
    SelectDocumentEnd, SelectDocumentStart, SelectWordLeft, SelectWordRight, ShiftTab, ToggleBold,
    ToggleBulletLine, ToggleCode, ToggleItalic, ToggleSourceMode, ToggleStrikethrough, ToggleTask,
    ToggleTaskLine, Undo, WordLeft, WordRight, bind_editor_keys, caret_rect,
    collapsed_display_math_center_offset, editor_key_bindings, heading_hang_offset,
    overlay_scrollbar_geometry, resolve_ime_selection, smart_paste_text, utf8_offset_to_utf16,
    utf16_offset_to_utf8,
};
pub use emphasis_word::{emphasis_delimiters, emphasis_word_at};
pub use file_tree::{
    FileTreeRow, FileTreeState, InlineRenameState, SIDEBAR_W_DEFAULT, SIDEBAR_W_MAX, SIDEBAR_W_MIN,
    TREE_HOVER_EXPAND_MS, TREE_ICON, TREE_INDENT, TREE_ROW_H, clamp_sidebar_width,
    create_folder_in_vault, default_trash_dir, duplicate_file_in_vault, move_to_trash,
    move_to_trash_in, natural_cmp, sanitize_entry_name, sort_entries_natural,
};
pub use find_bar::{FindBarField, FindBarState, find_all_matches};
pub use fonts::{BUNDLED_BODY_FAMILY, load_bundled_fonts};
pub use full_text_search::{FullTextSearchState, SearchMatch, VaultSearchIndex};
pub use fuzzy_finder::{FileEntry, FileFinderState, FileMatch, collect_vault_notes, rank_files};
pub use images::{
    ATTACHMENTS_DIR, IMAGE_CORNER_RADIUS, IMAGE_LOADING_HEIGHT, IMAGE_MARGIN_Y, IMAGE_MAX_HEIGHT,
    IMAGE_PLACEHOLDER_HEIGHT, ImageCache, ImageLookup, ImageRequestKey, ImageResolveError,
    clipboard_image, decode_image_bytes, decode_percent_path, encode_clipboard_image_as_png,
    encode_markdown_path, image_display_size, image_placeholder_label, import_dropped_images,
    is_supported_image_extension, note_slug, resolve_image_path, save_clipboard_image,
    unique_attachment_path,
};
pub use integrity::{
    BANNER_H, BYTE_MARKER_RADIUS, CONFLICT_BANNER_TEXT, ConflictDiff, DEFAULT_AUTOSAVE_DELAY,
    DELETED_BANNER_TEXT, DELETED_CLOSE, DOWNLOAD_FAILED_TEXT, DOWNLOADING_TEXT, DiffItem, DiffLine,
    DiffLineKind, DiffSegment, DownloadState, IndexingProgress, NonUtf8Line, NonUtf8Span,
    NonUtf8View, TAB_DOWNLOAD_RING, evicted_banner_text, reveal_in_finder,
};
pub use layout_adapter::VimLayoutAdapter;
pub use line_input::{LineEditOutcome, LineInput};
pub use links_ui::{
    CreatedNote, ExistingLink, LINK_PICKER_MAX_ROWS, LINK_PICKER_ROW_H, LINK_PICKER_W,
    LinkDestination, LinkPickerContext, LinkPickerItem, LinkPickerState, RenameError,
    RenameModalState, RenameOutcome, ResolvedLinkAt, create_note_in_folder, detect_url,
    detect_wikilink_trigger, escape_link_label, find_any_link_at, find_link_at_caret,
    format_note_link, format_url_link, preview_new_note_rel_path, rename_folder_in_vault_to_rel,
    rename_non_markdown_file_in_vault_to_rel, rename_note_in_vault, rename_note_in_vault_to_rel,
    sanitize_note_stem,
};
pub use math_cache::{MathCacheStats, MathRenderCache};
pub use math_snippets::{
    MATH_SNIPPETS, MathSnippet, SnippetSession, SnippetStack, SnippetTabOutcome,
};
pub use mouse_selection::{MouseSelection, Press, PressOutcome};
pub use note_views::{NoteText, NoteView};
pub use outline::{
    OUTLINE_MIN_HEADINGS, OUTLINE_SCROLL_TOP_OFFSET, OutlineHeading, OutlineInk, OutlinePlace,
    OutlineRow, OutlineSpace, OutlineTitleClip, OutlineTitlePaint, active_heading_index,
    available_left_margin, extract_document_headings, listed_outline_heading, main_outline_level,
    outline_scroll_to_show,
};
pub use quick_open::{QuickOpenMode, QuickOpenState};
pub use session::{
    RestoredPane, RestoredSession, RestoredTab, SESSION_FILE_NAME, SESSION_VERSION, Session,
    SessionPane, SessionTab, SessionWindowBounds, WINDOW_DEFAULT_H, WINDOW_DEFAULT_W, WINDOW_MIN_H,
    WINDOW_MIN_W, relative_session_path, resolve_session,
};
pub use settings::{
    AppSettings, DEFAULT_BODY_FONT_SIZE, FONT_ZOOM_STEP, LineNumbersMode, MAX_BODY_FONT_SIZE,
    MIN_BODY_FONT_SIZE, SETTINGS_FILE_NAME, SETTINGS_VERSION, ThemePreference,
    default_settings_path, settings_path_for_home,
};
pub use shaper::GpuiTextShaper;
pub use sidebar_panel::SidebarPanel;
pub use task_feedback::{CompletionFeedback, Toast};
pub use theme::{EditorTheme, SYSTEM_UI_MEDIUM, TaskTone};
pub use ui_chrome::{render_keybind_footer, render_keybind_footer_compact, render_keycap};
pub use vault_picker::{
    DiskSnapshotInspector, DynBookmarks, DynVolume, EMPTY_VAULT_HELPER, FolderPickOrigin,
    LocateAction, MISSING_LABEL, MissingVaultItem, PICKER_HEADER, PICKER_W, RecentVaultItem,
    RefusalKind, SHEET_W, SnapshotInspector, VAULT_PICKER_MIN_H, VAULT_PICKER_MIN_W,
    VAULT_PICKER_SIDEBAR_W, VAULT_PICKER_TITLEBAR_H, VAULT_PICKER_WIN_H, VAULT_PICKER_WIN_W,
    VaultPaths, VaultPickerState, VaultRegistryController, VaultSheet, format_last_opened,
    shorten_home_path, shorten_path_with_home, vault_display_name, vault_paths_for_id,
};
pub use vault_picker_window::{VaultPickerWindow, default_registry_controller};
pub use versions::{
    IDLE_SNAPSHOT_DELAY, PANEL_HEADER_H, QUIT_SNAPSHOT_TIMEOUT, SnapshotService, VERSION_ROW_H,
    VaultDbVersionSink, VersionListItem, VersionsPanelState, format_relative_snapshot_age,
    format_version_timestamp,
};
pub use versions_panel::VersionsPanel;
pub use vim_host::{VimHost, VimStepReport};
pub use workspace::{Closing, Pane, TabState, Workspace};
pub use workspace_view::{
    AGENDA_MAX_W, AGENDA_ROW_H, AGENDA_SECTION_H, AboutAnthology, ActiveModal, CloseActiveTab,
    ConfirmCloseState, ConfirmTrashState, CopyLink, CopyRelativePath, DeleteEntry, DuplicateNote,
    HideApp, MAX_CLOSED_TABS, MinimizeWindow, NewFolder, NewNote, NextTab, OpenCommandPalette,
    OpenFileFinder, OpenFullTextSearch, OpenLinkPicker, OpenSettings, OpenVaultPicker, PrevTab,
    RenameNote, ReopenClosedTab, ResetZoom, RevealCurrentNote, RevealInFinder, SIDE_PANEL_W,
    SplitRight, ToggleAgenda, ToggleBacklinks, ToggleFullScreen, ToggleOutline, ToggleSidebar,
    ToggleTheme, ToggleVersionsPanel, WorkspaceView, ZoomIn, ZoomOut, allows_quit, bind_quit,
    bind_workspace_keys, prepare_app_quit, register_app_menus,
};
