use std::cell::RefMut;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anthology_layout::{
    BlockHeightCache, BoxKind, CaretShape, CursorState, Layout, LayoutConfig, RunKind, RunStyle,
    TokenClass, VisualLineLayout,
};
use anthology_math::MathPrimitive;
use anthology_parse::{BlockKind, Document, Inline, Span, TaskState};
use anthology_text::{Edit, INDENT};
use anthology_vim::{CommandName, Input, Invocation, Location, Mode, NoteId};
use gpui::{
    App, BorderStyle, Bounds, ClipboardItem, Context, Corners, CursorStyle, Element, ElementId,
    ElementInputHandler, Entity, EntityInputHandler, EventEmitter, ExternalPaths, FocusHandle,
    Focusable, FontWeight, GlobalElementId, Hsla, IntoElement, KeyBinding, KeyDownEvent, Keystroke,
    LayoutId, Modifiers, ModifiersChangedEvent, MouseButton, MouseDownEvent, MouseMoveEvent,
    MouseUpEvent, PaintQuad, PathBuilder, Pixels, Point, RenderImage, ScrollWheelEvent, ShapedLine,
    SharedString, Style, Subscription, Task, UTF16Selection, Window, actions, canvas, div, fill,
    point, prelude::*, px, quad, relative, size,
};
use jiff::civil::Date;

use crate::a11y::{a11y_tooltip, prefers_reduced_motion};
use crate::caret_blink::CaretBlink;
use crate::clock::{local_now, until_next_date_check};
use crate::command_registry::{CommandAction, RepeatCompletion, TaskCommand};
use crate::date_popover::{
    DATE_POPOVER_W, DatePopoverKind, DatePopoverPreview, DatePopoverState, DatePopoverTrigger,
    existing_sched_on_line, is_task_line_at,
};
use crate::editor_state::{BufferChange, EditStamp, EditorState, MouseDragTracker};
use crate::find_bar::{FindBarField, FindBarState};
use crate::icons::Icon;
use crate::images::{
    IMAGE_CORNER_RADIUS, IMAGE_MARGIN_Y, IMAGE_MAX_HEIGHT, ImageCache, ImageLookup,
    ImageRequestKey, clipboard_image, image_display_size, image_placeholder_label,
    import_dropped_images, save_clipboard_image,
};
use crate::integrity::{
    BANNER_H, BYTE_MARKER_RADIUS, CONFLICT_BANNER_TEXT, DEFAULT_AUTOSAVE_DELAY,
    DELETED_BANNER_TEXT, DOWNLOAD_FAILED_TEXT, DOWNLOADING_TEXT, DiffItem, DiffLineKind,
    DownloadState, NonUtf8Span, NonUtf8View, reveal_in_finder,
};
use crate::line_input::{LineEditOutcome, LineInput};
use crate::links_ui::{
    LINK_PICKER_MAX_ROWS, LINK_PICKER_ROW_H, LINK_PICKER_W, LinkDestination, LinkPickerContext,
    LinkPickerItem, LinkPickerState, ResolvedLinkAt, create_note_in_folder,
    detect_wikilink_trigger, format_note_link, format_url_link,
};
use crate::list_editing::{enter, outdent_lines, try_indent_lines};
use crate::math_cache::{DISPLAY_MATH_SPACE_ABOVE, INLINE_MATH_PAD_X, MathRenderCache};
use crate::math_snippets::{SnippetStack, SnippetTabOutcome};
use crate::mouse_selection::{MouseSelection, Press, PressOutcome};
use crate::note_views::NoteView;
use crate::pill::{
    IconShape, PILL_ICON_GAP, PILL_ICON_SIZE, PillIcon, invalid_token_error_message, token_class,
};
use crate::session::relative_session_path;
use crate::settings::LineNumbersMode;
use crate::shaper::{GpuiTextShaper, ShapedLineCache, pill_geometry, pixels_to_f32};
use crate::task_feedback::{CompletionFeedback, Toast};
use crate::theme::{EditorTheme, TaskTone};
use crate::ui_chrome::{render_keybind_footer_compact, render_keycap};
use crate::vault::DiskVault;
use crate::vim_host::{VimHost, selection_ranges_for_paint};

const EDITOR_PADDING_X: f32 = 52.0;
pub const CODE_BLOCK_PAD_X: f32 = 14.0;

fn render_fuzzy_highlighted(text: &str, indices: &[u32], theme: &EditorTheme) -> impl IntoElement {
    let mut row = div().flex().flex_row().items_center();
    let mut current = String::new();
    let mut in_match = false;

    for (char_idx, ch) in text.chars().enumerate() {
        let matched = indices.binary_search(&(char_idx as u32)).is_ok();
        if matched != in_match && !current.is_empty() {
            let segment = std::mem::take(&mut current);
            row = if in_match {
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
            };
        }
        in_match = matched;
        current.push(ch);
    }
    if !current.is_empty() {
        row = if in_match {
            row.child(
                div()
                    .font_weight(FontWeight::SEMIBOLD)
                    .text_color(theme.accent)
                    .border_b_1()
                    .border_color(theme.accent_line)
                    .child(SharedString::from(current)),
            )
        } else {
            row.child(
                div()
                    .text_color(theme.text)
                    .child(SharedString::from(current)),
            )
        };
    }
    row
}

actions!(
    anthology_editor,
    [
        Backspace,
        Delete,
        DeleteWordBackward,
        DeleteWordForward,
        DeleteToLineStart,
        DeleteToLineEnd,
        Enter,
        Tab,
        ShiftTab,
        Escape,
        Left,
        Right,
        Up,
        Down,
        SelectLeft,
        SelectRight,
        SelectUp,
        SelectDown,
        WordLeft,
        WordRight,
        SelectWordLeft,
        SelectWordRight,
        LineStart,
        LineEnd,
        SelectLineStart,
        SelectLineEnd,
        DocumentStart,
        DocumentEnd,
        SelectDocumentStart,
        SelectDocumentEnd,
        SelectAll,
        Undo,
        Redo,
        Save,
        Reload,
        Copy,
        Cut,
        Paste,
        ToggleBold,
        ToggleItalic,
        ToggleCode,
        ToggleStrikethrough,
        OpenFind,
        OpenFindReplace,
        FindNext,
        FindPrev,
        ToggleCaretShape,
        ToggleSourceMode,
        ToggleTask,
        CancelTask,
        ToggleTaskLine,
        ToggleBulletLine,
        ConflictTakeTheirs,
        ConflictKeepMine,
        Quit,
    ]
);

pub fn utf16_offset_to_utf8(text: &str, utf16_offset: usize) -> usize {
    let mut utf8_offset = 0;
    let mut utf16_count = 0;
    for ch in text.chars() {
        if utf16_count >= utf16_offset {
            break;
        }
        utf16_count += ch.len_utf16();
        utf8_offset += ch.len_utf8();
    }
    utf8_offset
}

pub fn utf8_offset_to_utf16(text: &str, utf8_offset: usize) -> usize {
    let mut utf16_offset = 0;
    let mut utf8_count = 0;
    for ch in text.chars() {
        if utf8_count >= utf8_offset {
            break;
        }
        utf8_count += ch.len_utf8();
        utf16_offset += ch.len_utf16();
    }
    utf16_offset
}

pub fn resolve_ime_selection(
    insert_start: usize,
    new_text: &str,
    relative_utf16: Range<usize>,
) -> Range<usize> {
    let rel_start = utf16_offset_to_utf8(new_text, relative_utf16.start);
    let rel_end = utf16_offset_to_utf8(new_text, relative_utf16.end);
    insert_start + rel_start..insert_start + rel_end
}

const ENTER_KEY: &str = "enter";
const TAB_KEY: &str = "tab";
const BACKSPACE_KEY: &str = "backspace";
const ESCAPE_KEY: &str = "escape";

pub fn bind_editor_keys(cx: &mut App) {
    cx.bind_keys(editor_key_bindings());
}

pub fn editor_key_bindings() -> Vec<KeyBinding> {
    vec![
        KeyBinding::new(BACKSPACE_KEY, Backspace, None),
        KeyBinding::new("delete", Delete, None),
        KeyBinding::new("alt-backspace", DeleteWordBackward, None),
        KeyBinding::new("alt-delete", DeleteWordForward, None),
        KeyBinding::new("cmd-backspace", DeleteToLineStart, None),
        KeyBinding::new("cmd-delete", DeleteToLineEnd, None),
        KeyBinding::new(ENTER_KEY, Enter, None),
        KeyBinding::new(TAB_KEY, Tab, None),
        KeyBinding::new("shift-tab", ShiftTab, None),
        KeyBinding::new(ESCAPE_KEY, Escape, None),
        KeyBinding::new("left", Left, None),
        KeyBinding::new("right", Right, None),
        KeyBinding::new("up", Up, None),
        KeyBinding::new("down", Down, None),
        KeyBinding::new("shift-left", SelectLeft, None),
        KeyBinding::new("shift-right", SelectRight, None),
        KeyBinding::new("shift-up", SelectUp, None),
        KeyBinding::new("shift-down", SelectDown, None),
        KeyBinding::new("alt-left", WordLeft, None),
        KeyBinding::new("alt-right", WordRight, None),
        KeyBinding::new("alt-shift-left", SelectWordLeft, None),
        KeyBinding::new("alt-shift-right", SelectWordRight, None),
        KeyBinding::new("home", LineStart, None),
        KeyBinding::new("end", LineEnd, None),
        KeyBinding::new("cmd-left", LineStart, None),
        KeyBinding::new("cmd-right", LineEnd, None),
        KeyBinding::new("shift-home", SelectLineStart, None),
        KeyBinding::new("shift-end", SelectLineEnd, None),
        KeyBinding::new("cmd-shift-left", SelectLineStart, None),
        KeyBinding::new("cmd-shift-right", SelectLineEnd, None),
        KeyBinding::new("cmd-up", DocumentStart, None),
        KeyBinding::new("cmd-down", DocumentEnd, None),
        KeyBinding::new("cmd-shift-up", SelectDocumentStart, None),
        KeyBinding::new("cmd-shift-down", SelectDocumentEnd, None),
        KeyBinding::new("cmd-a", SelectAll, None),
        KeyBinding::new("cmd-z", Undo, None),
        KeyBinding::new("cmd-shift-z", Redo, None),
        KeyBinding::new("cmd-s", Save, None),
        KeyBinding::new("cmd-r", Reload, None),
        KeyBinding::new("cmd-c", Copy, None),
        KeyBinding::new("cmd-x", Cut, None),
        KeyBinding::new("cmd-v", Paste, None),
        KeyBinding::new("cmd-b", ToggleBold, None),
        KeyBinding::new("cmd-i", ToggleItalic, None),
        KeyBinding::new("cmd-`", ToggleCode, None),
        KeyBinding::new("cmd-shift-c", ToggleCode, None),
        KeyBinding::new("cmd-shift-x", ToggleStrikethrough, None),
        KeyBinding::new("cmd-f", OpenFind, None),
        KeyBinding::new("cmd-alt-f", OpenFindReplace, None),
        KeyBinding::new("cmd-g", FindNext, None),
        KeyBinding::new("cmd-shift-g", FindPrev, None),
        KeyBinding::new("cmd-shift-b", ToggleCaretShape, None),
        KeyBinding::new("cmd-alt-u", ToggleSourceMode, None),
        KeyBinding::new("cmd-enter", ToggleTask, None),
        KeyBinding::new("cmd-alt-enter", CancelTask, None),
        KeyBinding::new("cmd-l", ToggleTaskLine, None),
        KeyBinding::new("cmd-shift-l", ToggleBulletLine, None),
        KeyBinding::new("alt-cmd-t", ConflictTakeTheirs, None),
        KeyBinding::new("alt-cmd-k", ConflictKeepMine, None),
        KeyBinding::new("cmd-q", Quit, None),
    ]
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EditorEvent {
    CloseRequested {
        force: bool,
    },
    Saved,
    NoteCreated(PathBuf),
    Action(CommandAction),
    JumpRequested(Location),
    OpenFileRequested {
        path: String,
        split: bool,
    },
    LinkClicked {
        destination: LinkDestination,
        split: bool,
    },
    EscapeUnhandled,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OverlayScrollbarGeometry {
    pub track_top: f32,
    pub track_height: f32,
    pub thumb_top: f32,
    pub thumb_height: f32,
    pub max_scroll: f32,
}

pub const SCROLLBAR_TRACK_MARGIN_Y: f32 = 4.0;
pub const SCROLLBAR_THUMB_MIN_H: f32 = 28.0;

pub fn overlay_scrollbar_geometry(
    scroll_y: f32,
    total_height: f32,
    viewport_height: f32,
) -> Option<OverlayScrollbarGeometry> {
    if total_height <= viewport_height + 1.0 || viewport_height <= SCROLLBAR_TRACK_MARGIN_Y * 2.0 {
        return None;
    }
    let track_top = SCROLLBAR_TRACK_MARGIN_Y;
    let track_height = (viewport_height - SCROLLBAR_TRACK_MARGIN_Y * 2.0).max(1.0);
    let max_scroll = (total_height - viewport_height).max(1.0);
    let ratio = (viewport_height / total_height).clamp(0.0, 1.0);
    let thumb_height =
        (track_height * ratio).clamp(SCROLLBAR_THUMB_MIN_H.min(track_height), track_height);
    let travel = (track_height - thumb_height).max(0.0);
    let frac = (scroll_y / max_scroll).clamp(0.0, 1.0);
    let thumb_top = track_top + frac * travel;
    Some(OverlayScrollbarGeometry {
        track_top,
        track_height,
        thumb_top,
        thumb_height,
        max_scroll,
    })
}

pub fn collapsed_display_math_center_offset(line: &VisualLineLayout, content_width: f32) -> f32 {
    if !line.is_collapsed {
        return 0.0;
    }
    let is_display_math = line
        .runs
        .first()
        .is_some_and(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::DisplayMath { .. })));
    if is_display_math {
        ((content_width - line.width) * 0.5).max(0.0)
    } else {
        0.0
    }
}

enum InlinePopover {
    Link(LinkPickerState),
    Date(DatePopoverState),
}

#[derive(Debug, Clone, PartialEq)]
pub struct EditorContextMenuState {
    pub x: f32,
    pub y: f32,
    pub link: Option<ResolvedLinkAt>,
}

pub const LINE_NUMBER_GUTTER_W: f32 = 42.0;

pub fn count_words(text: &str) -> usize {
    text.split_whitespace().count()
}

pub fn line_number_label(
    logical_line: usize,
    caret_line: usize,
    number: bool,
    relativenumber: bool,
) -> Option<String> {
    if !number && !relativenumber {
        return None;
    }
    if logical_line == caret_line {
        if number {
            Some((logical_line + 1).to_string())
        } else {
            Some("0".to_owned())
        }
    } else if relativenumber {
        Some(logical_line.abs_diff(caret_line).to_string())
    } else {
        Some((logical_line + 1).to_string())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EditorStatus {
    pub line: usize,
    pub column: usize,
    pub word_count: usize,
    pub source_mode: bool,
    pub search_match_count: Option<(usize, usize)>,
    pub vim_mode: Option<&'static str>,
    pub vim_pending: String,
    pub vim_command_line: Option<String>,
    pub message: String,
}

pub struct EditorView {
    note: NoteView,
    vim: VimHost,
    focus_handle: FocusHandle,
    theme: EditorTheme,
    last_layout: Option<Layout>,
    last_bounds: Option<Bounds<Pixels>>,
    last_root_bounds: Option<Bounds<Pixels>>,
    hovered_cursor: CursorStyle,
    hovered_link: Option<ResolvedLinkAt>,
    last_mouse_position: Option<Point<Pixels>>,
    platform_held: bool,
    popover_scroll_accum: f32,
    scrollbar_dragging: bool,
    scrollbar_drag_offset_y: f32,
    scrollbar_hovered: bool,
    drag_tracker: MouseDragTracker,
    mouse: MouseSelection,
    marked_range: Option<Range<usize>>,
    layout_key: Option<LayoutKey>,
    blink: CaretBlink,
    last_input_key: Option<InputKey>,
    feedback: Option<CompletionFeedback>,
    toast: Option<Toast>,
    frame_task: Option<Task<()>>,
    subscriptions: Vec<Subscription>,
    date_watch: Option<Task<()>>,
    today: Date,
    today_override: Option<Date>,
    vault_root: Option<PathBuf>,
    inline_popover: Option<InlinePopover>,
    find_bar: Option<FindBarState>,
    context_menu: Option<EditorContextMenuState>,
    math_cache: Arc<MathRenderCache>,
    shaped_line_cache: Arc<ShapedLineCache>,
    image_cache: Arc<ImageCache>,
    block_height_cache: BlockHeightCache,
    snippets: SnippetStack,
    source_mode: bool,
    autosave_delay: Duration,
    autosave_task: Option<Task<()>>,
    last_autosave_stamp: Option<EditStamp>,
    conflict_diff_expanded: bool,
    line_numbers: LineNumbersMode,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct LayoutKey {
    stamp: Option<EditStamp>,
    cursor: CursorState,
    width_bits: u32,
    height_bits: u32,
    today: Date,
    source_mode: bool,
    gutter_active: bool,
    image_generation: u64,
}

type InputKey = (Option<EditStamp>, CursorState, Option<Range<usize>>);

impl EditorView {
    pub fn new(mut note: NoteView, cx: &mut Context<Self>) -> Self {
        let today = local_now().date();
        let mut vim = VimHost::load_default_config();
        vim.registry_mut().set_today(today);
        if vim.is_enabled() {
            note.state()
                .set_caret_shape(VimHost::caret_shape_for_mode(vim.mode()));
        }
        if let Some(err) = vim.last_config_error() {
            note.state().set_status_message(err.to_owned());
        }
        let initial_stamp = note.state().edit_stamp();
        let now = Instant::now();
        let mut blink = CaretBlink::new(now);
        blink.set_reduced_motion(prefers_reduced_motion(), now);
        Self {
            note,
            vim,
            focus_handle: cx.focus_handle(),
            theme: EditorTheme::default(),
            last_layout: None,
            last_bounds: None,
            last_root_bounds: None,
            hovered_cursor: CursorStyle::IBeam,
            hovered_link: None,
            last_mouse_position: None,
            platform_held: false,
            popover_scroll_accum: 0.0,
            scrollbar_dragging: false,
            scrollbar_drag_offset_y: 0.0,
            scrollbar_hovered: false,
            drag_tracker: MouseDragTracker::default(),
            mouse: MouseSelection::default(),
            marked_range: None,
            layout_key: None,
            blink,
            last_input_key: None,
            feedback: None,
            toast: None,
            frame_task: None,
            subscriptions: Vec::new(),
            date_watch: None,
            today,
            today_override: None,
            vault_root: None,
            inline_popover: None,
            find_bar: None,
            context_menu: None,
            math_cache: Arc::new(MathRenderCache::new()),
            shaped_line_cache: Arc::new(ShapedLineCache::new()),
            image_cache: Arc::new(ImageCache::new()),
            block_height_cache: BlockHeightCache::new(),
            snippets: SnippetStack::new(),
            source_mode: false,
            autosave_delay: DEFAULT_AUTOSAVE_DELAY,
            autosave_task: None,
            last_autosave_stamp: initial_stamp,
            conflict_diff_expanded: true,
            line_numbers: LineNumbersMode::Off,
        }
    }

    pub fn is_source_mode(&self) -> bool {
        self.source_mode
    }

    pub fn hovered_cursor(&self) -> CursorStyle {
        self.hovered_cursor
    }

    pub fn hovered_link(&self) -> Option<&ResolvedLinkAt> {
        self.hovered_link.as_ref()
    }

    pub fn last_bounds(&self) -> Option<Bounds<Pixels>> {
        self.last_bounds
    }

    pub fn last_layout(&self) -> Option<&Layout> {
        self.last_layout.as_ref()
    }

    pub fn inline_popover_date_kind(&self) -> Option<DatePopoverKind> {
        match self.inline_popover.as_ref() {
            Some(InlinePopover::Date(d)) => Some(d.effective_kind()),
            _ => None,
        }
    }

    pub fn inline_popover_date_query(&self) -> Option<&str> {
        match self.inline_popover.as_ref() {
            Some(InlinePopover::Date(d)) => Some(d.query()),
            _ => None,
        }
    }

    pub fn set_inline_date_popover_kind(&mut self, kind: DatePopoverKind, cx: &mut Context<Self>) {
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut() {
            date_pop.set_kind(kind);
            cx.notify();
        }
    }

    pub fn reduced_motion(&self) -> bool {
        self.blink.reduced_motion()
    }

    pub fn set_reduced_motion(&mut self, reduced: bool) {
        self.blink.set_reduced_motion(reduced, Instant::now());
    }

    pub fn set_source_mode(&mut self, enabled: bool, cx: &mut Context<Self>) {
        if self.source_mode != enabled {
            self.source_mode = enabled;
            self.layout_key = None;
            cx.notify();
        }
    }

    pub fn toggle_source_mode(&mut self, cx: &mut Context<Self>) -> bool {
        let next = !self.source_mode;
        self.set_source_mode(next, cx);
        next
    }

    pub fn note_id(&self) -> NoteId {
        self.vim.note_id()
    }

    pub fn set_note_id(&mut self, note_id: NoteId) {
        self.vim.set_note_id(note_id);
    }

    pub fn vim_mut(&mut self) -> &mut VimHost {
        &mut self.vim
    }

    pub fn set_line_numbers(&mut self, mode: LineNumbersMode, cx: &mut Context<Self>) {
        if self.line_numbers != mode {
            self.line_numbers = mode;
            self.layout_key = None;
            cx.notify();
        }
    }

    pub fn line_number_mode(&self) -> (bool, bool) {
        match self.line_numbers {
            LineNumbersMode::Off => {
                let cfg = self.vim.engine().config();
                (cfg.number, cfg.relativenumber)
            }
            LineNumbersMode::Absolute => (true, false),
            LineNumbersMode::Relative => (true, true),
        }
    }

    pub fn gutter_width(&self) -> f32 {
        let (num, rel) = self.line_number_mode();
        if num || rel {
            LINE_NUMBER_GUTTER_W
        } else {
            0.0
        }
    }

    pub fn content_left_offset(&self) -> f32 {
        CODE_BLOCK_PAD_X + self.gutter_width()
    }

    pub fn search_match_ranges(&self) -> Vec<Range<usize>> {
        if let Some(find_bar) = self.find_bar.as_ref() {
            return find_bar.matches().to_vec();
        }
        if !self.vim.is_enabled() {
            return Vec::new();
        }
        let text = self.note.text().text();
        self.vim.engine().search_matches(&text)
    }

    pub fn find_bar(&self) -> Option<&FindBarState> {
        self.find_bar.as_ref()
    }

    pub fn find_bar_mut(&mut self) -> Option<&mut FindBarState> {
        self.find_bar.as_mut()
    }

    pub fn has_context_menu(&self) -> bool {
        self.context_menu.is_some()
    }

    pub fn context_menu(&self) -> Option<&EditorContextMenuState> {
        self.context_menu.as_ref()
    }

    pub fn open_context_menu_at(
        &mut self,
        x: f32,
        y: f32,
        link: Option<ResolvedLinkAt>,
        cx: &mut Context<Self>,
    ) {
        self.inline_popover = None;
        self.context_menu = Some(EditorContextMenuState { x, y, link });
        cx.notify();
    }

    pub fn dismiss_context_menu(&mut self, cx: &mut Context<Self>) {
        if self.context_menu.take().is_some() {
            cx.notify();
        }
    }

    fn sync_find_bar_matches(&mut self, prefer_offset: usize, scroll_to_active: bool) {
        let text = self.note.state().text();
        let active_range = if let Some(fb) = self.find_bar.as_mut() {
            fb.recompute_matches(&text, prefer_offset);
            fb.active_match_range()
        } else {
            None
        };
        if scroll_to_active && let Some(range) = active_range {
            self.focus_find_match_range(range);
        }
    }

    fn focus_find_match_range(&mut self, range: Range<usize>) {
        self.note.state().set_caret(range.start);
        if let Some(layout) = self.last_layout.as_mut() {
            self.note.state().follow_caret(layout);
        }
    }

    pub fn open_find(&mut self, replace: bool, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.context_menu = None;
        self.inline_popover = None;
        let single_line_sel = self
            .note
            .state()
            .selected_text()
            .filter(|s| !s.is_empty() && !s.contains('\n') && !s.contains('\r'));
        let prefer = self.note.state().selected_range().start;
        if let Some(fb) = self.find_bar.as_mut() {
            if replace {
                fb.set_replace_open(true);
            }
            if let Some(sel) = single_line_sel {
                fb.set_query(sel);
            }
            fb.set_active_field(FindBarField::Query);
            fb.query_input_mut().select_all();
        } else {
            self.find_bar = Some(FindBarState::new(single_line_sel.as_deref(), replace));
        }
        self.sync_find_bar_matches(prefer, true);
        cx.notify();
    }

    pub fn close_find(&mut self, cx: &mut Context<Self>) {
        if self.find_bar.take().is_some() {
            cx.notify();
        }
    }

    pub fn find_next(&mut self, cx: &mut Context<Self>) {
        let range = self.find_bar.as_mut().and_then(FindBarState::next_match);
        if let Some(range) = range {
            self.focus_find_match_range(range);
            cx.notify();
        }
    }

    pub fn find_prev(&mut self, cx: &mut Context<Self>) {
        let range = self.find_bar.as_mut().and_then(FindBarState::prev_match);
        if let Some(range) = range {
            self.focus_find_match_range(range);
            cx.notify();
        }
    }

    pub fn replace_current_match(&mut self, cx: &mut Context<Self>) -> bool {
        self.catch_up_with_other_views();
        if self.note.state().is_read_only() {
            return false;
        }
        let (range, replacement) = {
            let Some(fb) = self.find_bar.as_ref() else {
                return false;
            };
            let Some(range) = fb.active_match_range() else {
                return false;
            };
            (range, fb.replacement().to_owned())
        };
        let next_prefer = range.start + replacement.len();
        let Some(applied) = self
            .note
            .state()
            .replace_range_with_edits(range, &replacement)
        else {
            return false;
        };
        self.snippets.on_edited(&applied);
        self.vim.notify_edited(&applied);
        self.sync_find_bar_matches(next_prefer, true);
        cx.notify();
        true
    }

    pub fn replace_all_matches(&mut self, cx: &mut Context<Self>) -> usize {
        self.catch_up_with_other_views();
        if self.note.state().is_read_only() {
            return 0;
        }
        let (matches, replacement) = {
            let Some(fb) = self.find_bar.as_ref() else {
                return 0;
            };
            if fb.matches().is_empty() {
                return 0;
            }
            (fb.matches().to_vec(), fb.replacement().to_owned())
        };
        let count = matches.len();
        let edits: Vec<Edit> = matches
            .into_iter()
            .map(|r| Edit::new(r, replacement.clone()))
            .collect();
        let Some(applied) = self.note.state().replace_ranges_with_edits(&edits) else {
            return 0;
        };
        self.snippets.on_edited(&applied);
        self.vim.notify_edited(&applied);
        let head = self.note.state().selection().head;
        self.sync_find_bar_matches(head, false);
        cx.notify();
        count
    }

    pub fn active_error_tooltip(&self) -> Option<String> {
        let note = self.note.text();
        let text = note.text();
        let caret = note.cursor_offset();
        let doc = anthology_parse::parse(&text);

        for block in doc.blocks() {
            for node in block.nodes() {
                for inline in &node.inlines {
                    if let Inline::TaskToken { span, .. } = inline
                        && span.start <= caret
                        && caret <= span.end
                        && let Some(raw) = text.get(span.start..span.end)
                        && token_class(raw) == TokenClass::Invalid
                        && let Some(msg) = invalid_token_error_message(raw)
                    {
                        return Some(msg);
                    }
                }
            }
        }

        if let Some(layout) = self.last_layout.as_ref() {
            for err in layout.math_errors() {
                if err.span.start <= caret && caret <= err.span.end {
                    return Some(err.message.clone());
                }
            }
        }

        for block in doc.blocks() {
            let block_span = block.span();
            if let BlockKind::DisplayMath {
                content: tex_content,
                ..
            } = block.kind()
                && block_span.start <= caret
                && caret <= block_span.end
                && let Some(tex) = text.get(tex_content.span.start..tex_content.span.end)
                && let Err(err) =
                    self.math_cache
                        .render(tex, true, self.theme.body_font_size, self.theme.text)
            {
                return Some(err.message);
            }
            for node in block.nodes() {
                for inline in &node.inlines {
                    if let Inline::Math {
                        span,
                        content: tex_content,
                        display,
                    } = inline
                        && span.start <= caret
                        && caret <= span.end
                        && let Some(tex) = text.get(tex_content.span.start..tex_content.span.end)
                        && let Err(err) = self.math_cache.render(
                            tex,
                            *display,
                            self.theme.body_font_size,
                            self.theme.text,
                        )
                    {
                        return Some(err.message);
                    }
                }
            }
        }
        None
    }

    pub fn set_autosave_delay(&mut self, delay: Duration) {
        self.autosave_delay = delay;
    }

    pub fn autosave_delay(&self) -> Duration {
        self.autosave_delay
    }

    pub fn has_pending_autosave(&self) -> bool {
        self.autosave_task.is_some()
    }

    pub fn cancel_autosave(&mut self) {
        self.autosave_task = None;
    }

    pub fn schedule_autosave_if_needed(&mut self, cx: &mut Context<Self>) {
        let (stamp, should_save) = {
            let state = self.note.state();
            (state.edit_stamp(), state.should_autosave())
        };
        if !should_save {
            self.autosave_task = None;
            self.last_autosave_stamp = stamp;
            return;
        }
        if stamp == self.last_autosave_stamp {
            return;
        }
        self.last_autosave_stamp = stamp;
        let delay = self.autosave_delay;
        self.autosave_task = Some(cx.spawn(async move |this, cx| {
            cx.background_executor().timer(delay).await;
            let _ = this.update(cx, |view, cx| {
                view.run_autosave(cx);
            });
        }));
    }

    fn run_autosave(&mut self, cx: &mut Context<Self>) {
        self.autosave_task = None;
        if !self.note.state().should_autosave() {
            return;
        }
        let saved = self.note.state().save().is_ok();
        self.last_autosave_stamp = self.note.state().edit_stamp();
        if saved {
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
    }

    pub fn flush_autosave(&mut self, cx: &mut Context<Self>) -> bool {
        self.autosave_task = None;
        if !self.note.state().should_autosave() {
            return false;
        }
        let saved = self.note.state().save().is_ok();
        self.last_autosave_stamp = self.note.state().edit_stamp();
        if saved {
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
        saved
    }

    pub fn is_conflict_diff_expanded(&self) -> bool {
        self.conflict_diff_expanded
    }

    pub fn toggle_conflict_diff(&mut self, cx: &mut Context<Self>) {
        self.conflict_diff_expanded = !self.conflict_diff_expanded;
        cx.notify();
    }

    pub fn resolve_conflict_take_theirs(&mut self, cx: &mut Context<Self>) -> bool {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.snippets.clear();
        self.autosave_task = None;
        let reloaded = self.note.state().resolve_conflict_take_theirs();
        let ok = match reloaded {
            Ok(Some(applied)) => {
                self.vim.notify_edited(&applied);
                self.vim.settle_normal_caret(&mut self.note.state());
                true
            }
            Ok(None) | Err(_) => false,
        };
        self.last_autosave_stamp = self.note.state().edit_stamp();
        self.conflict_diff_expanded = true;
        cx.notify();
        ok
    }

    pub fn resolve_conflict_keep_mine(&mut self, cx: &mut Context<Self>) -> bool {
        self.autosave_task = None;
        let ok = self.note.state().resolve_conflict_keep_mine().is_ok();
        self.last_autosave_stamp = self.note.state().edit_stamp();
        if ok {
            self.conflict_diff_expanded = true;
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
        ok
    }

    pub fn save_to_recreate(&mut self, cx: &mut Context<Self>) -> bool {
        self.autosave_task = None;
        let ok = self.note.state().save_to_recreate().is_ok();
        self.last_autosave_stamp = self.note.state().edit_stamp();
        if ok {
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
        ok
    }

    pub fn apply_external_reload(&mut self, cx: &mut Context<Self>) -> bool {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.snippets.clear();
        self.autosave_task = None;
        let reloaded = self.note.state().reload_from_disk_with_edits();
        let ok = match reloaded {
            Ok(Some(applied)) => {
                self.vim.notify_edited(&applied);
                self.vim.settle_normal_caret(&mut self.note.state());
                true
            }
            Ok(None) | Err(_) => false,
        };
        self.last_autosave_stamp = self.note.state().edit_stamp();
        cx.notify();
        ok
    }

    pub fn set_vault_root(&mut self, root: PathBuf) {
        self.vault_root = Some(root);
        self.image_cache.invalidate_resolved();
        self.block_height_cache.invalidate_all();
        self.layout_key = None;
    }

    pub fn image_cache(&self) -> &Arc<ImageCache> {
        &self.image_cache
    }

    fn schedule_image_loads(&mut self, pending: Vec<ImageRequestKey>, cx: &mut Context<Self>) {
        if pending.is_empty() {
            return;
        }
        let cache = self.image_cache.clone();
        cx.spawn(async move |this, cx| {
            let cache_bg = cache.clone();
            cx.background_executor()
                .spawn(async move {
                    for key in pending {
                        cache_bg.load_request(&key);
                    }
                })
                .await;
            let _ = this.update(cx, |view, cx| {
                view.block_height_cache.invalidate_all();
                view.layout_key = None;
                cx.notify();
            });
        })
        .detach();
    }

    pub fn handle_external_image_drop(
        &mut self,
        paths: &[PathBuf],
        cx: &mut Context<Self>,
    ) -> bool {
        let Some(vault_root) = self.vault_root.clone() else {
            return false;
        };
        self.catch_up_with_other_views();
        if self.note.state().is_read_only() {
            return false;
        }
        let Ok(snippets) = import_dropped_images(&vault_root, paths) else {
            return false;
        };
        if snippets.is_empty() {
            return false;
        }
        let insertion = snippets.join("\n");
        self.marked_range = None;
        let range = self.note.state().selected_range();
        let applied = self
            .note
            .state()
            .replace_range_with_edits(range, &insertion);
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
            true
        } else {
            false
        }
    }

    fn on_drop_external_paths(
        &mut self,
        paths: &ExternalPaths,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.handle_external_image_drop(paths.paths(), cx);
    }

    pub fn set_theme(&mut self, theme: EditorTheme, cx: &mut Context<Self>) {
        self.theme = theme;
        self.block_height_cache.invalidate_all();
        self.layout_key = None;
        cx.notify();
    }

    pub fn theme(&self) -> &EditorTheme {
        &self.theme
    }

    pub fn block_height_cache(&self) -> &BlockHeightCache {
        &self.block_height_cache
    }

    pub fn shaped_line_cache(&self) -> &Arc<ShapedLineCache> {
        &self.shaped_line_cache
    }

    fn set_today(&mut self, today: Date) -> bool {
        self.vim.registry_mut().set_today(today);
        if self.today != today {
            self.today = today;
            self.block_height_cache.invalidate_all();
            self.layout_key = None;
            true
        } else {
            false
        }
    }

    pub fn set_today_override(&mut self, today: Date) {
        self.today_override = Some(today);
        self.set_today(today);
    }

    pub fn has_inline_popover(&self) -> bool {
        self.inline_popover.is_some()
    }

    pub fn inline_link_popover(&self) -> Option<&LinkPickerState> {
        match self.inline_popover.as_ref() {
            Some(InlinePopover::Link(state)) => Some(state),
            _ => None,
        }
    }

    pub fn inline_date_popover(&self) -> Option<&DatePopoverState> {
        match self.inline_popover.as_ref() {
            Some(InlinePopover::Date(state)) => Some(state),
            _ => None,
        }
    }

    pub fn open_date_popover(&mut self, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.refresh_today();
        let caret = self.note.state().selection().head;
        let existing_sched = {
            let state = self.note.state();
            state
                .content()
                .and_then(|c| existing_sched_on_line(c, state.document(), caret))
        };
        let state = DatePopoverState::for_insert(caret, self.today, existing_sched);
        self.inline_popover = Some(InlinePopover::Date(state));
        cx.notify();
    }

    pub fn apply_link_replacement(
        &mut self,
        range: Range<usize>,
        link_text: &str,
        cx: &mut Context<Self>,
    ) {
        self.catch_up_with_other_views();
        self.marked_range = None;
        let end = range.start + link_text.len();
        let applied = self.note.state().replace_range_with_edits(range, link_text);
        if let Some(applied) = applied {
            self.note.state().set_caret(end);
            self.vim.mark_insert_session_external_edit();
            self.vim.notify_edited(&applied);
            self.vim.settle_normal_caret(&mut self.note.state());
            self.snippets.on_edited(&applied);
            let head = self.note.state().selection().head;
            self.snippets.on_cursor_moved(head);
            cx.notify();
        }
    }

    pub fn rebind_and_reload(&mut self, new_path: PathBuf, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.note.state().rebind_file_path(new_path);
        if let Ok(Some(applied)) = self.note.state().reload_from_disk_with_edits() {
            self.vim.notify_edited(&applied);
        }
        cx.notify();
    }

    pub fn reload_after_external_rewrite(&mut self, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        if let Ok(Some(applied)) = self.note.state().reload_from_disk_with_edits() {
            self.vim.notify_edited(&applied);
        }
        cx.notify();
    }

    fn active_note_rel(&self) -> Option<PathBuf> {
        let root = self.vault_root.as_deref()?;
        let note_text = self.note.text();
        let path = note_text.file_path()?;
        relative_session_path(root, path)
            .or_else(|| {
                let canon_file = std::fs::canonicalize(path).ok()?;
                let canon_root = std::fs::canonicalize(root).ok()?;
                relative_session_path(&canon_root, &canon_file)
            })
            .map(PathBuf::from)
    }

    fn current_folder_rel(&self) -> PathBuf {
        self.active_note_rel()
            .and_then(|rel| rel.parent().map(Path::to_path_buf))
            .unwrap_or_default()
    }

    fn try_open_inline_link_popover(&mut self, trigger_start: usize) {
        let Some(root) = self.vault_root.as_deref() else {
            return;
        };
        let Ok(vault) = DiskVault::open(root) else {
            return;
        };
        let folder = self.current_folder_rel();
        let picker = LinkPickerState::from_vault(
            LinkPickerContext::InlineTrigger { trigger_start },
            &vault,
            folder,
            "",
        );
        self.inline_popover = Some(InlinePopover::Link(picker));
    }

    fn sync_inline_popover_after_edit(&mut self) {
        let Some(popover) = self.inline_popover.as_mut() else {
            return;
        };
        let caret = self.note.state().selection().head;
        let text = self.note.state().text();
        let keep = match popover {
            InlinePopover::Link(picker) => {
                if let LinkPickerContext::InlineTrigger { trigger_start } = *picker.context() {
                    let query_start = trigger_start + 2;
                    if caret < query_start
                        || caret > text.len()
                        || !text.is_char_boundary(trigger_start)
                        || !text.is_char_boundary(caret)
                        || text.get(trigger_start..query_start) != Some("[[")
                    {
                        false
                    } else {
                        let query = &text[query_start..caret];
                        if query.contains('\n') || query.contains("]]") {
                            false
                        } else {
                            picker.set_query(query);
                            true
                        }
                    }
                } else {
                    false
                }
            }
            InlinePopover::Date(date_pop) => match *date_pop.trigger() {
                DatePopoverTrigger::InlineAt { trigger_start } => {
                    let query_start = trigger_start + 1;
                    if caret < query_start
                        || caret > text.len()
                        || !text.is_char_boundary(trigger_start)
                        || !text.is_char_boundary(caret)
                        || text.get(trigger_start..query_start) != Some("@")
                    {
                        false
                    } else {
                        let query = &text[query_start..caret];
                        if query.contains('\n') {
                            false
                        } else {
                            date_pop.set_query(query);
                            true
                        }
                    }
                }
                DatePopoverTrigger::ReplaceToken { .. } | DatePopoverTrigger::InsertAt { .. } => {
                    true
                }
            },
        };
        if !keep {
            self.inline_popover = None;
        }
    }

    fn handle_text_inserted_for_popovers(&mut self, new_text: &str) {
        if self.inline_popover.is_some() {
            self.sync_inline_popover_after_edit();
            return;
        }
        let caret = self.note.state().selection().head;
        let text = self.note.state().text();
        if new_text.ends_with('[') {
            let trigger = {
                let state = self.note.state();
                detect_wikilink_trigger(&text, state.document(), caret)
            };
            if let Some(trigger_start) = trigger
                && trigger_start + 2 == caret
            {
                self.try_open_inline_link_popover(trigger_start);
                return;
            }
        }
        if new_text == "@" && caret >= 1 {
            let on_task = {
                let state = self.note.state();
                state
                    .content()
                    .is_some_and(|c| is_task_line_at(c, state.document(), caret))
            };
            if on_task {
                self.refresh_today();
                let existing_sched = {
                    let state = self.note.state();
                    state
                        .content()
                        .and_then(|c| existing_sched_on_line(c, state.document(), caret))
                };
                self.inline_popover = Some(InlinePopover::Date(DatePopoverState::for_inline_at(
                    caret - 1,
                    self.today,
                    existing_sched,
                )));
            }
        }
    }

    fn confirm_inline_popover(&mut self, cx: &mut Context<Self>) -> bool {
        self.catch_up_with_other_views();
        let Some(popover) = self.inline_popover.take() else {
            return false;
        };
        match popover {
            InlinePopover::Link(picker) => {
                let LinkPickerContext::InlineTrigger { trigger_start } = *picker.context() else {
                    return false;
                };
                let caret = self.note.state().selection().head;
                let range = trigger_start..caret.max(trigger_start);
                let current_rel = self.active_note_rel();
                let replacement = match picker.selected_item() {
                    Some(LinkPickerItem::Note(m)) => Some(format_note_link(
                        current_rel.as_deref(),
                        &m.entry.path,
                        &m.entry.title,
                    )),
                    Some(LinkPickerItem::Url(url)) => Some(format_url_link(url, None)),
                    Some(LinkPickerItem::Create { raw_title, .. }) => {
                        if let Some(root) = self.vault_root.as_deref() {
                            match create_note_in_folder(root, picker.target_folder_rel(), raw_title)
                            {
                                Ok(created) => {
                                    let link = format_note_link(
                                        current_rel.as_deref(),
                                        &created.rel_path,
                                        &created.title,
                                    );
                                    cx.emit(EditorEvent::NoteCreated(created.rel_path));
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
                if let Some(link_text) = replacement {
                    let end = range.start + link_text.len();
                    let applied = self
                        .note
                        .state()
                        .replace_range_with_edits(range, &link_text);
                    if let Some(applied) = applied {
                        self.note.state().set_caret(end);
                        self.vim.mark_insert_session_external_edit();
                        self.vim.notify_edited(&applied);
                        self.snippets.on_edited(&applied);
                        let head = self.note.state().selection().head;
                        self.snippets.on_cursor_moved(head);
                    }
                }
                cx.notify();
                true
            }
            InlinePopover::Date(date_pop) => {
                let Some(token) = date_pop.canonical_token() else {
                    self.inline_popover = Some(InlinePopover::Date(date_pop));
                    cx.notify();
                    return true;
                };
                let range = match *date_pop.trigger() {
                    DatePopoverTrigger::InlineAt { trigger_start } => {
                        let caret = self.note.state().selection().head;
                        trigger_start..caret.max(trigger_start)
                    }
                    DatePopoverTrigger::ReplaceToken { ref range } => range.clone(),
                    DatePopoverTrigger::InsertAt { offset } => offset..offset,
                };
                let end = range.start + token.len();
                let applied = self.note.state().replace_range_with_edits(range, &token);
                if let Some(applied) = applied {
                    self.note.state().set_caret(end);
                    self.vim.mark_insert_session_external_edit();
                    self.vim.notify_edited(&applied);
                    self.vim.settle_normal_caret(&mut self.note.state());
                    self.snippets.on_edited(&applied);
                    let head = self.note.state().selection().head;
                    self.snippets.on_cursor_moved(head);
                }
                cx.notify();
                true
            }
        }
    }

    fn handle_popover_key_down(&mut self, keystroke: &Keystroke, cx: &mut Context<Self>) -> bool {
        if self.inline_popover.is_none()
            || self.marked_range.is_some()
            || self.vim.engine().confirm_active()
        {
            return false;
        }
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;
        let is_non_inline_date = matches!(
            self.inline_popover.as_ref(),
            Some(InlinePopover::Date(d)) if !d.is_inline()
        );

        if key == "escape" || (mods.control && matches!(key, "[" | "c")) {
            self.inline_popover = None;
            cx.stop_propagation();
            cx.notify();
            return true;
        }

        if key == "enter" {
            self.confirm_inline_popover(cx);
            cx.stop_propagation();
            return true;
        }

        if key == "tab" && !mods.control && !mods.alt && !mods.platform {
            match self.inline_popover.as_mut() {
                Some(InlinePopover::Link(_)) => {
                    self.confirm_inline_popover(cx);
                }
                Some(InlinePopover::Date(date_pop)) => {
                    date_pop.cycle_kind();
                    cx.notify();
                }
                None => {}
            }
            cx.stop_propagation();
            return true;
        }

        if mods.alt
            && !mods.platform
            && !mods.control
            && matches!(key, "left" | "right")
            && let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
        {
            if key == "left" {
                date_pop.prev_month();
            } else {
                date_pop.next_month();
            }
            cx.stop_propagation();
            cx.notify();
            return true;
        }

        if is_non_inline_date {
            let text_input = if !mods.control && !mods.alt && !mods.platform {
                keystroke
                    .key_char
                    .as_deref()
                    .filter(|s| !s.is_empty() && !s.chars().any(char::is_control))
                    .map(str::to_owned)
                    .or_else(|| {
                        if key == "space" {
                            Some(" ".to_owned())
                        } else {
                            let mut chars = key.chars();
                            let ch = chars.next()?;
                            if chars.next().is_none() && !ch.is_control() {
                                Some(if mods.shift {
                                    ch.to_uppercase().collect()
                                } else {
                                    ch.to_string()
                                })
                            } else {
                                None
                            }
                        }
                    })
            } else {
                None
            };
            let clipboard_text = if mods.platform && key.eq_ignore_ascii_case("v") {
                cx.read_from_clipboard().and_then(|item| item.text())
            } else {
                None
            };
            let mut copied: Option<String> = None;
            let outcome = if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            {
                let res = date_pop.input_mut().handle_key_edit(
                    key,
                    mods.platform,
                    mods.alt,
                    mods.control,
                    mods.shift,
                    text_input.as_deref(),
                    || clipboard_text,
                    |s| copied = Some(s),
                );
                if res == LineEditOutcome::Changed {
                    date_pop.sync_calendar_to_query();
                }
                res
            } else {
                LineEditOutcome::Ignored
            };
            if let Some(s) = copied {
                cx.write_to_clipboard(ClipboardItem::new_string(s));
            }
            if outcome != LineEditOutcome::Ignored {
                cx.stop_propagation();
                cx.notify();
                return true;
            }
            if mods.platform {
                return false;
            }
        }

        if mods.platform {
            return false;
        }

        if (key == "up" || (mods.control && matches!(key, "p" | "k")))
            && let Some(InlinePopover::Link(picker)) = self.inline_popover.as_mut()
        {
            picker.move_up();
            cx.stop_propagation();
            cx.notify();
            return true;
        }

        if (key == "down" || (mods.control && matches!(key, "n" | "j")))
            && let Some(InlinePopover::Link(picker)) = self.inline_popover.as_mut()
        {
            picker.move_down();
            cx.stop_propagation();
            cx.notify();
            return true;
        }

        false
    }

    pub fn math_cache(&self) -> &Arc<MathRenderCache> {
        &self.math_cache
    }

    pub fn snippet_session_active(&self) -> bool {
        self.snippets.is_active() || self.vim.snippet_session_active()
    }

    fn refresh_today(&mut self) -> bool {
        let today = self.today_override.unwrap_or_else(|| local_now().date());
        self.set_today(today)
    }

    fn start_completion_feedback(
        &mut self,
        previous_status: String,
        completions: Vec<RepeatCompletion>,
    ) {
        let now = Instant::now();
        let Some(feedback) =
            CompletionFeedback::start(completions, self.note.state().edit_stamp(), now)
        else {
            return;
        };
        self.feedback = Some(feedback);
        let current = self.note.state().status_message().to_owned();
        self.toast = Toast::after_completion(self.toast.take(), current, previous_status, now);
    }

    fn sync_animation_state(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        let now = Instant::now();
        if self.subscriptions.is_empty() {
            let focus_handle = self.focus_handle.clone();
            self.subscriptions
                .push(cx.observe_window_activation(window, |view, window, cx| {
                    view.refresh_today();
                    if !window.is_window_active() {
                        view.clear_hover_state(true, cx);
                    }
                    cx.notify();
                }));
            self.subscriptions
                .push(cx.on_focus_in(&focus_handle, window, |_, _, cx| cx.notify()));
            self.subscriptions
                .push(cx.on_blur(&focus_handle, window, |view, _, cx| {
                    view.clear_hover_state(true, cx);
                    view.inline_popover = None;
                    cx.notify();
                }));
        }
        let focused = self.focus_handle.is_focused(window) && window.is_window_active();
        self.blink.set_focused(focused, now);
        self.blink.set_composing(self.marked_range.is_some(), now);
        let input_key = {
            let state = self.note.state();
            (
                state.edit_stamp(),
                state.cursor(),
                self.marked_range.clone(),
            )
        };
        if self.last_input_key.as_ref() != Some(&input_key) {
            self.blink.input(now);
            self.last_input_key = Some(input_key);
        }
        let restore =
            Toast::take_expired_restore(&mut self.toast, self.note.text().status_message(), now);
        if let Some(restore) = restore {
            self.note.state().set_status_message(restore);
        }
        let stamp = self.note.state().edit_stamp();
        self.feedback
            .take_if(|feedback| !feedback.is_live(stamp, now));
        self.schedule_autosave_if_needed(cx);
        self.refresh_today();
        if self.date_watch.is_none() {
            self.date_watch = Some(cx.spawn_in(window, async move |this, cx| {
                loop {
                    let wait = until_next_date_check(&local_now());
                    cx.background_executor().timer(wait).await;
                    let watched = this.update(cx, |view, cx| {
                        if view.refresh_today() {
                            cx.notify();
                        }
                    });
                    if watched.is_err() {
                        break;
                    }
                }
            }));
        }

        let next = [
            self.blink.next_change(now).map(|delay| now + delay),
            self.feedback.as_ref().map(CompletionFeedback::deadline),
            self.toast.as_ref().map(Toast::deadline),
        ]
        .into_iter()
        .flatten()
        .min();
        self.frame_task = next.map(|at| {
            let delay = at.saturating_duration_since(now);
            cx.spawn_in(window, async move |this, cx| {
                cx.background_executor().timer(delay).await;
                let _ = this.update(cx, |_, cx| cx.notify());
            })
        });
    }

    pub fn state(&mut self) -> RefMut<'_, EditorState> {
        self.note.state()
    }

    pub fn note(&self) -> &NoteView {
        &self.note
    }

    fn catch_up_with_other_views(&mut self) {
        for change in self.note.take_unseen_changes() {
            if let BufferChange::Edited(applied) = change {
                self.vim.notify_edited(&applied);
            }
        }
    }

    pub fn vim(&self) -> &VimHost {
        &self.vim
    }

    pub fn set_vim_enabled(&mut self, enabled: bool, cx: &mut Context<Self>) {
        self.vim.set_enabled(enabled, &mut self.note.state());
        cx.notify();
    }

    fn routes_to_vim(&self, keystroke: &Keystroke) -> bool {
        self.marked_range.is_none() && self.vim.should_route_to_vim_key_down(keystroke)
    }

    fn passed_on_to_vim(&self, key: &str, cx: &mut Context<Self>) -> bool {
        let keystroke = Keystroke {
            modifiers: Modifiers::none(),
            key: key.to_owned(),
            key_char: None,
        };
        let routed = self.routes_to_vim(&keystroke);
        if routed {
            cx.propagate();
        }
        routed
    }

    fn find_bar_after_input_edit(&mut self, query_edited: bool) {
        if query_edited {
            let prefer = self.note.state().selection().head;
            self.sync_find_bar_matches(prefer, true);
        }
    }

    fn on_backspace(&mut self, _: &Backspace, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            let is_query = fb.active_field() == FindBarField::Query;
            let _ = fb.active_input_mut().backspace();
            self.find_bar_after_input_edit(is_query);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.pop_char();
            cx.notify();
            return;
        }
        if self.passed_on_to_vim(BACKSPACE_KEY, cx) {
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = self
            .try_backspace_empty_pair()
            .or_else(|| self.note.state().backspace_with_edits());
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            self.sync_inline_popover_after_edit();
            cx.notify();
        }
    }

    fn try_handle_auto_pair(&mut self, new_text: &str) -> bool {
        self.catch_up_with_other_views();
        if new_text.len() != 1 || self.note.state().is_read_only() {
            return false;
        }
        let ch = new_text.as_bytes()[0];
        let (sel, text, in_code_or_verbatim) = {
            let state = self.note.state();
            let sel = state.selected_range();
            let text = state.text();
            let in_code = is_in_code_or_verbatim(state.document(), sel.start);
            (sel, text, in_code)
        };

        if !sel.is_empty() {
            let Some(close) = auto_close_pair(ch) else {
                return false;
            };
            if in_code_or_verbatim {
                return false;
            }
            let selected = text.get(sel.clone()).unwrap_or_default().to_owned();
            let wrapped = format!("{}{selected}{}", ch as char, close as char);
            let applied = self
                .note
                .state()
                .replace_range_with_edits(sel.clone(), &wrapped);
            if let Some(applied) = applied {
                self.note
                    .state()
                    .set_selection(sel.start + 1, sel.start + 1 + selected.len());
                self.snippets.on_edited(&applied);
                self.snippets
                    .on_cursor_moved(self.note.state().selection().head);
                self.vim.mark_insert_session_external_edit();
                self.vim.notify_edited(&applied);
                return true;
            }
            return false;
        }

        let caret = sel.start;
        if ch == b'['
            && caret >= 1
            && text.as_bytes().get(caret - 1) == Some(&b'[')
            && text.as_bytes().get(caret) == Some(&b']')
        {
            let applied = self
                .note
                .state()
                .replace_range_with_edits(caret..caret + 1, "[");
            if let Some(applied) = applied {
                self.note.state().set_caret(caret + 1);
                self.snippets.on_edited(&applied);
                self.snippets
                    .on_cursor_moved(self.note.state().selection().head);
                self.vim.mark_insert_session_external_edit();
                self.vim.notify_edited(&applied);
                self.handle_text_inserted_for_popovers("[");
                return true;
            }
            return false;
        }

        if is_closing_delim(ch)
            && text.as_bytes().get(caret) == Some(&ch)
            && !in_code_or_verbatim
            && !is_escaped_at(&text, caret)
        {
            self.note.state().set_caret(caret + 1);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            return true;
        }

        let Some(close) = auto_close_pair(ch) else {
            return false;
        };
        if in_code_or_verbatim
            || is_escaped_at(&text, caret)
            || !next_char_allows_autoclose(&text, caret)
        {
            return false;
        }
        if ch == b'[' && caret >= 1 && text.as_bytes().get(caret - 1) == Some(&b'[') {
            return false;
        }
        let pair = format!("{}{}", ch as char, close as char);
        let applied = self
            .note
            .state()
            .replace_range_with_edits(caret..caret, &pair);
        if let Some(applied) = applied {
            self.note.state().set_caret(caret + 1);
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.mark_insert_session_external_edit();
            self.vim.notify_edited(&applied);
            self.handle_text_inserted_for_popovers(new_text);
            return true;
        }
        false
    }

    fn try_backspace_empty_pair(&mut self) -> Option<Vec<anthology_text::AppliedEdit>> {
        self.catch_up_with_other_views();
        if self.vim.is_enabled() && self.vim.mode() != Mode::Insert {
            return None;
        }
        let range = self.note.state().selected_range();
        if !range.is_empty() {
            return None;
        }
        let text = self.note.state().text();
        let caret = range.start;
        if caret == 0 || caret >= text.len() {
            return None;
        }
        let prev = text.as_bytes()[caret - 1];
        let next = text.as_bytes()[caret];
        if auto_close_pair(prev) == Some(next) {
            return self
                .note
                .state()
                .replace_range_with_edits((caret - 1)..(caret + 1), "");
        }
        None
    }

    fn on_delete(&mut self, _: &Delete, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            let is_query = fb.active_field() == FindBarField::Query;
            let _ = fb.active_input_mut().delete_forward();
            self.find_bar_after_input_edit(is_query);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            let _ = date_pop.input_mut().delete_forward();
            cx.notify();
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = self.note.state().delete_forward_with_edits();
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_delete_word_backward(
        &mut self,
        _: &DeleteWordBackward,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(fb) = self.find_bar.as_mut() {
            let is_query = fb.active_field() == FindBarField::Query;
            let _ = fb.active_input_mut().delete_word_backward();
            self.find_bar_after_input_edit(is_query);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            let _ = date_pop.input_mut().delete_word_backward();
            cx.notify();
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = self.note.state().delete_word_backward_with_edits();
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            self.sync_inline_popover_after_edit();
            cx.notify();
        }
    }

    fn on_delete_word_forward(
        &mut self,
        _: &DeleteWordForward,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.find_bar.is_some() {
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = self.note.state().delete_word_forward_with_edits();
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_delete_to_line_start(
        &mut self,
        _: &DeleteToLineStart,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(fb) = self.find_bar.as_mut() {
            let is_query = fb.active_field() == FindBarField::Query;
            let _ = fb.active_input_mut().delete_to_start();
            self.find_bar_after_input_edit(is_query);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            let _ = date_pop.input_mut().delete_to_start();
            cx.notify();
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = self.note.state().delete_to_line_start_with_edits();
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            self.sync_inline_popover_after_edit();
            cx.notify();
        }
    }

    fn on_delete_to_line_end(
        &mut self,
        _: &DeleteToLineEnd,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.find_bar.is_some() {
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = self.note.state().delete_to_line_end_with_edits();
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_enter(&mut self, _: &Enter, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_ref() {
            match fb.active_field() {
                FindBarField::Query => self.find_next(cx),
                FindBarField::Replacement => {
                    self.replace_current_match(cx);
                }
            }
            return;
        }
        if self.inline_popover.is_some() {
            self.confirm_inline_popover(cx);
            return;
        }
        if self.passed_on_to_vim(ENTER_KEY, cx) {
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        let applied = enter(&mut self.note.state());
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_tab(&mut self, _: &Tab, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.toggle_field();
            cx.notify();
            return;
        }
        if let Some(popover) = self.inline_popover.as_mut() {
            match popover {
                InlinePopover::Link(_) => {
                    self.confirm_inline_popover(cx);
                }
                InlinePopover::Date(date_pop) => {
                    date_pop.cycle_kind();
                    cx.notify();
                }
            }
            return;
        }
        if self.passed_on_to_vim(TAB_KEY, cx) {
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        match self.snippets.try_tab(&mut self.note.state()) {
            SnippetTabOutcome::Expanded { applied, .. } => {
                self.vim.notify_edited(&applied);
                cx.notify();
                return;
            }
            SnippetTabOutcome::Jumped { .. } => {
                cx.notify();
                return;
            }
            SnippetTabOutcome::NotHandled => {}
        }
        let indented = try_indent_lines(&mut self.note.state());
        if let Some(applied) = indented {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
            return;
        }
        let range = self.note.state().selected_range();
        let applied = self.note.state().replace_range_with_edits(range, INDENT);
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_shift_tab(&mut self, _: &ShiftTab, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.toggle_field();
            cx.notify();
            return;
        }
        let shift_tab = Keystroke {
            modifiers: Modifiers {
                shift: true,
                ..Modifiers::none()
            },
            key: TAB_KEY.to_owned(),
            key_char: None,
        };
        if self.routes_to_vim(&shift_tab) {
            cx.propagate();
            return;
        }
        self.catch_up_with_other_views();
        self.marked_range = None;
        if self
            .snippets
            .try_shift_tab(&mut self.note.state())
            .is_some()
        {
            cx.notify();
            return;
        }
        let outdented = outdent_lines(&mut self.note.state());
        if let Some(applied) = outdented {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_escape(&mut self, _: &Escape, window: &mut Window, cx: &mut Context<Self>) {
        if self.context_menu.take().is_some() {
            cx.notify();
            return;
        }
        if self.find_bar.take().is_some() {
            window.focus(&self.focus_handle);
            cx.notify();
            return;
        }
        if self.marked_range.is_none()
            && !self.vim.engine().confirm_active()
            && self.inline_popover.take().is_some()
        {
            cx.notify();
            return;
        }
        if self.passed_on_to_vim(ESCAPE_KEY, cx) {
            return;
        }
        if self.marked_range.is_some() {
            self.marked_range = None;
            cx.notify();
            return;
        }
        if self.snippets.is_active() {
            self.snippets.clear();
            cx.notify();
            return;
        }
        cx.emit(EditorEvent::EscapeUnhandled);
    }

    fn on_left(&mut self, _: &Left, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_left(false);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_left(false);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_left(false);
        self.snippets
            .on_cursor_moved(self.note.state().selection().head);
        cx.notify();
    }

    fn on_right(&mut self, _: &Right, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_right(false);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_right(false);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_right(false);
        self.snippets
            .on_cursor_moved(self.note.state().selection().head);
        cx.notify();
    }

    fn on_select_left(&mut self, _: &SelectLeft, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_left(true);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_left(true);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_left(true);
        cx.notify();
    }

    fn on_select_right(&mut self, _: &SelectRight, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_right(true);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_right(true);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_right(true);
        cx.notify();
    }

    fn on_word_left(&mut self, _: &WordLeft, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_word_left(false);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut() {
            date_pop.prev_month();
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_word_left(false);
        self.snippets
            .on_cursor_moved(self.note.state().selection().head);
        cx.notify();
    }

    fn on_word_right(&mut self, _: &WordRight, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_word_right(false);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut() {
            date_pop.next_month();
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_word_right(false);
        self.snippets
            .on_cursor_moved(self.note.state().selection().head);
        cx.notify();
    }

    fn on_select_word_left(&mut self, _: &SelectWordLeft, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_word_left(true);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_word_left(true);
        cx.notify();
    }

    fn on_select_word_right(
        &mut self,
        _: &SelectWordRight,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_word_right(true);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_word_right(true);
        cx.notify();
    }

    fn on_up(&mut self, _: &Up, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(InlinePopover::Link(picker)) = self.inline_popover.as_mut() {
            picker.move_up();
            cx.notify();
            return;
        }
        self.marked_range = None;
        if let Some(layout) = self.last_layout.as_ref() {
            self.note.state().move_up_in_layout(layout, false);
            self.sync_inline_popover_after_edit();
            cx.notify();
        }
    }

    fn on_down(&mut self, _: &Down, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(InlinePopover::Link(picker)) = self.inline_popover.as_mut() {
            picker.move_down();
            cx.notify();
            return;
        }
        self.marked_range = None;
        if let Some(layout) = self.last_layout.as_ref() {
            self.note.state().move_down_in_layout(layout, false);
            self.sync_inline_popover_after_edit();
            cx.notify();
        }
    }

    fn on_select_up(&mut self, _: &SelectUp, _: &mut Window, cx: &mut Context<Self>) {
        self.marked_range = None;
        if let Some(layout) = self.last_layout.as_ref() {
            self.note.state().move_up_in_layout(layout, true);
            cx.notify();
        }
    }

    fn on_select_down(&mut self, _: &SelectDown, _: &mut Window, cx: &mut Context<Self>) {
        self.marked_range = None;
        if let Some(layout) = self.last_layout.as_ref() {
            self.note.state().move_down_in_layout(layout, true);
            cx.notify();
        }
    }

    fn on_line_start(&mut self, _: &LineStart, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_home(false);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_home(false);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_line_start(false);
        cx.notify();
    }

    fn on_line_end(&mut self, _: &LineEnd, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_end(false);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_end(false);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_line_end(false);
        cx.notify();
    }

    fn on_select_line_start(
        &mut self,
        _: &SelectLineStart,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_home(true);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_home(true);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_line_start(true);
        cx.notify();
    }

    fn on_select_line_end(&mut self, _: &SelectLineEnd, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().move_end(true);
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().move_end(true);
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().move_line_end(true);
        cx.notify();
    }

    fn on_document_start(&mut self, _: &DocumentStart, _: &mut Window, cx: &mut Context<Self>) {
        if self.find_bar.is_some() {
            return;
        }
        self.marked_range = None;
        self.note.state().move_document_start(false);
        self.snippets
            .on_cursor_moved(self.note.state().selection().head);
        cx.notify();
    }

    fn on_document_end(&mut self, _: &DocumentEnd, _: &mut Window, cx: &mut Context<Self>) {
        if self.find_bar.is_some() {
            return;
        }
        self.marked_range = None;
        self.note.state().move_document_end(false);
        self.snippets
            .on_cursor_moved(self.note.state().selection().head);
        cx.notify();
    }

    fn on_select_document_start(
        &mut self,
        _: &SelectDocumentStart,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.find_bar.is_some() {
            return;
        }
        self.marked_range = None;
        self.note.state().move_document_start(true);
        cx.notify();
    }

    fn on_select_document_end(
        &mut self,
        _: &SelectDocumentEnd,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.find_bar.is_some() {
            return;
        }
        self.marked_range = None;
        self.note.state().move_document_end(true);
        cx.notify();
    }

    fn on_select_all(&mut self, _: &SelectAll, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            fb.active_input_mut().select_all();
            cx.notify();
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            date_pop.input_mut().select_all();
            cx.notify();
            return;
        }
        self.marked_range = None;
        self.note.state().select_all();
        cx.notify();
    }

    fn on_undo(&mut self, _: &Undo, _: &mut Window, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.snippets.clear();
        if let Some(applied) = self.note.state().undo_with_edits() {
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_redo(&mut self, _: &Redo, _: &mut Window, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.snippets.clear();
        if let Some(applied) = self.note.state().redo_with_edits() {
            self.vim.notify_edited(&applied);
            cx.notify();
        }
    }

    fn on_save(&mut self, _: &Save, _: &mut Window, cx: &mut Context<Self>) {
        self.autosave_task = None;
        if self.note.state().save().is_ok() {
            self.last_autosave_stamp = self.note.state().edit_stamp();
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
    }

    fn on_conflict_take_theirs(
        &mut self,
        _: &ConflictTakeTheirs,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.note.state().conflict().is_some() {
            self.resolve_conflict_take_theirs(cx);
        }
    }

    fn on_conflict_keep_mine(
        &mut self,
        _: &ConflictKeepMine,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        if self.note.state().conflict().is_some() {
            self.resolve_conflict_keep_mine(cx);
        }
    }

    fn on_reload(&mut self, _: &Reload, _: &mut Window, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.snippets.clear();
        if let Ok(Some(applied)) = self.note.state().reload_from_disk_with_edits() {
            self.vim.notify_edited(&applied);
        }
        cx.notify();
    }

    fn on_copy(&mut self, _: &Copy, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_ref() {
            if let Some(text) = fb.active_input().copy_text() {
                cx.write_to_clipboard(ClipboardItem::new_string(text));
            }
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_ref()
            && !date_pop.is_inline()
        {
            if let Some(text) = date_pop.input().copy_text() {
                cx.write_to_clipboard(ClipboardItem::new_string(text));
            }
            return;
        }
        if let Some(text) = self.note.state().selected_text() {
            cx.write_to_clipboard(ClipboardItem::new_string(text));
        }
    }

    fn on_cut(&mut self, _: &Cut, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            let is_query = fb.active_field() == FindBarField::Query;
            if let Some(text) = fb.active_input_mut().cut_text() {
                cx.write_to_clipboard(ClipboardItem::new_string(text));
                self.find_bar_after_input_edit(is_query);
                cx.notify();
            }
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            if let Some(text) = date_pop.input_mut().cut_text() {
                cx.write_to_clipboard(ClipboardItem::new_string(text));
                cx.notify();
            }
            return;
        }
        self.catch_up_with_other_views();
        let selected = self.note.state().selected_text();
        if let Some(text) = selected {
            self.marked_range = None;
            cx.write_to_clipboard(ClipboardItem::new_string(text));
            let applied = self.note.state().backspace_with_edits();
            if let Some(applied) = applied {
                self.snippets.on_edited(&applied);
                self.snippets
                    .on_cursor_moved(self.note.state().selection().head);
                self.vim.notify_edited(&applied);
            }
            cx.notify();
        }
    }

    fn on_paste(&mut self, _: &Paste, _: &mut Window, cx: &mut Context<Self>) {
        if let Some(fb) = self.find_bar.as_mut() {
            let is_query = fb.active_field() == FindBarField::Query;
            if let Some(text) = cx.read_from_clipboard().and_then(|item| item.text()) {
                let _ = fb.active_input_mut().insert_str(&text);
                self.find_bar_after_input_edit(is_query);
                cx.notify();
            }
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            if let Some(text) = cx.read_from_clipboard().and_then(|item| item.text()) {
                let _ = date_pop.input_mut().insert_str(&text);
                cx.notify();
            }
            return;
        }
        self.catch_up_with_other_views();
        if let Some(item) = cx.read_from_clipboard() {
            if let Some(clip_img) = clipboard_image(&item)
                && let Some(vault_root) = self.vault_root.clone()
            {
                let note_path = self.note.text().file_path().map(Path::to_path_buf);
                let now = local_now();
                let timestamp = format!(
                    "{:04}{:02}{:02}-{:02}{:02}{:02}",
                    now.year(),
                    now.month(),
                    now.day(),
                    now.hour(),
                    now.minute(),
                    now.second()
                );
                if let Ok(markdown) =
                    save_clipboard_image(&vault_root, note_path.as_deref(), &clip_img, &timestamp)
                {
                    self.marked_range = None;
                    let range = self.note.state().selected_range();
                    let applied = self.note.state().replace_range_with_edits(range, &markdown);
                    if let Some(applied) = applied {
                        self.snippets.on_edited(&applied);
                        self.snippets
                            .on_cursor_moved(self.note.state().selection().head);
                        self.vim.notify_edited(&applied);
                        cx.notify();
                    }
                    return;
                }
            }
            if let Some(text) = item.text() {
                self.marked_range = None;
                let range = self.note.state().selected_range();
                let replacement = if !range.is_empty()
                    && let Some(selected) = self.note.state().selected_text()
                    && let Some(link) = paste_url_over_selection(&selected, &text)
                {
                    link
                } else {
                    text
                };
                let applied = self
                    .note
                    .state()
                    .replace_range_with_edits(range, &replacement);
                if let Some(applied) = applied {
                    self.snippets.on_edited(&applied);
                    self.snippets
                        .on_cursor_moved(self.note.state().selection().head);
                    self.vim.notify_edited(&applied);
                    cx.notify();
                }
            }
        }
    }

    fn on_toggle_bold(&mut self, _: &ToggleBold, _: &mut Window, cx: &mut Context<Self>) {
        self.run_command("format.bold", cx);
    }

    fn on_toggle_italic(&mut self, _: &ToggleItalic, _: &mut Window, cx: &mut Context<Self>) {
        self.run_command("format.italic", cx);
    }

    fn on_toggle_code(&mut self, _: &ToggleCode, _: &mut Window, cx: &mut Context<Self>) {
        self.run_command("format.code", cx);
    }

    fn on_toggle_strikethrough(
        &mut self,
        _: &ToggleStrikethrough,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.run_command("format.strikethrough", cx);
    }

    fn on_open_find(&mut self, _: &OpenFind, _: &mut Window, cx: &mut Context<Self>) {
        self.open_find(false, cx);
    }

    fn on_open_find_replace(
        &mut self,
        _: &OpenFindReplace,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.open_find(true, cx);
    }

    fn on_find_next(&mut self, _: &FindNext, _: &mut Window, cx: &mut Context<Self>) {
        self.find_next(cx);
    }

    fn on_find_prev(&mut self, _: &FindPrev, _: &mut Window, cx: &mut Context<Self>) {
        self.find_prev(cx);
    }

    fn on_toggle_caret_shape(
        &mut self,
        _: &ToggleCaretShape,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.note.state().toggle_caret_shape();
        cx.notify();
    }

    fn on_toggle_task(&mut self, _: &ToggleTask, _: &mut Window, cx: &mut Context<Self>) {
        self.run_command("task.toggle", cx);
    }

    fn on_cancel_task(&mut self, _: &CancelTask, _: &mut Window, cx: &mut Context<Self>) {
        self.run_command("task.cancel", cx);
    }

    fn on_toggle_task_line(&mut self, _: &ToggleTaskLine, _: &mut Window, cx: &mut Context<Self>) {
        self.run_command("task.toggle_line", cx);
    }

    fn on_toggle_bullet_line(
        &mut self,
        _: &ToggleBulletLine,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.run_command("task.toggle_bullet", cx);
    }

    pub fn jump_to_offset(&mut self, offset: usize, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.marked_range = None;
        self.note.state().set_caret(offset);
        self.vim.settle_normal_caret(&mut self.note.state());
        cx.notify();
    }

    pub fn apply_restored_text(&mut self, text: &str, cx: &mut Context<Self>) -> bool {
        self.catch_up_with_other_views();
        self.marked_range = None;
        let Some(applied) = self.note.state().replace_all_as_transaction(text) else {
            return false;
        };
        self.vim.notify_edited(&applied);
        self.vim.settle_normal_caret(&mut self.note.state());
        cx.notify();
        true
    }

    pub fn execute_command(&mut self, name: &CommandName, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.marked_range = None;
        let invocation = Invocation {
            name: name.clone(),
            count: None,
        };
        self.refresh_today();
        let previous_status = self.note.state().status_message().to_owned();
        let was_dirty = self.note.state().is_dirty();
        let result = self
            .vim
            .registry()
            .execute(&invocation, &mut self.note.state());
        self.vim.notify_edited(&result.applied);
        self.vim.settle_normal_caret(&mut self.note.state());
        self.start_completion_feedback(previous_status, result.repeat_completions);
        if name.as_str() == "file.save" && was_dirty && !self.note.state().is_dirty() {
            cx.emit(EditorEvent::Saved);
        }
        if let Some(action) = result.action {
            self.apply_command_action(action, cx);
        }
        cx.notify();
    }

    fn apply_command_action(&mut self, action: CommandAction, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        match action {
            CommandAction::ToggleVim => {
                self.vim.toggle_enabled(&mut self.note.state());
            }
            CommandAction::ToggleSourceMode => {
                self.toggle_source_mode(cx);
            }
            CommandAction::OpenDatePopover => {
                self.open_date_popover(cx);
            }
            CommandAction::OpenFind => {
                self.open_find(false, cx);
            }
            CommandAction::OpenFindReplace => {
                self.open_find(true, cx);
            }
            CommandAction::CloseTab => cx.emit(EditorEvent::CloseRequested { force: false }),
            CommandAction::ForceCloseTab => {
                cx.emit(EditorEvent::CloseRequested { force: true });
            }
            other => cx.emit(EditorEvent::Action(other)),
        }
    }

    fn run_command(&mut self, name: &str, cx: &mut Context<Self>) {
        if let Ok(name) = CommandName::new(name) {
            self.execute_command(&name, cx);
        }
    }

    pub fn toggle_task_at(
        &mut self,
        offset: usize,
        today: Option<Date>,
        cx: &mut Context<Self>,
    ) -> bool {
        self.catch_up_with_other_views();
        if let Some(today) = today {
            self.set_today(today);
        } else {
            self.refresh_today();
        }
        let was_dirty = self.note.state().is_dirty();
        let previous_status = self.note.state().status_message().to_owned();
        let result = self.vim.registry().execute_task_at(
            TaskCommand::Toggle,
            offset,
            &mut self.note.state(),
        );
        if !result.mutated {
            return false;
        }
        self.vim.notify_edited(&result.applied);
        self.start_completion_feedback(previous_status, result.repeat_completions);
        if !was_dirty && self.note.state().file_path().is_some() && self.note.state().save().is_ok()
        {
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
        true
    }

    fn run_task_command_at(&mut self, command: TaskCommand, offset: usize, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.refresh_today();
        let previous_status = self.note.state().status_message().to_owned();
        let result = self
            .vim
            .registry()
            .execute_task_at(command, offset, &mut self.note.state());
        self.vim.notify_edited(&result.applied);
        self.start_completion_feedback(previous_status, result.repeat_completions);
        cx.notify();
    }

    pub fn cancel_task_at(
        &mut self,
        offset: usize,
        today: Option<Date>,
        cx: &mut Context<Self>,
    ) -> bool {
        self.catch_up_with_other_views();
        if let Some(today) = today {
            self.set_today(today);
        } else {
            self.refresh_today();
        }
        let was_dirty = self.note.state().is_dirty();
        let previous_status = self.note.state().status_message().to_owned();
        let result = self.vim.registry().execute_task_at(
            TaskCommand::Cancel,
            offset,
            &mut self.note.state(),
        );
        if !result.mutated {
            return false;
        }
        self.vim.notify_edited(&result.applied);
        self.start_completion_feedback(previous_status, result.repeat_completions);
        if !was_dirty && self.note.state().file_path().is_some() && self.note.state().save().is_ok()
        {
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
        true
    }

    pub fn replace_buffer_text_preserving_save(
        &mut self,
        new_text: &str,
        cx: &mut Context<Self>,
    ) -> bool {
        self.catch_up_with_other_views();
        let was_dirty = self.note.state().is_dirty();
        let old_len = self
            .note
            .state()
            .content()
            .map(anthology_text::Content::len_bytes)
            .unwrap_or(0);
        let Some(applied) = self
            .note
            .state()
            .replace_range_with_edits(0..old_len, new_text)
        else {
            return false;
        };
        self.vim.notify_edited(&applied);
        if !was_dirty && self.note.state().file_path().is_some() && self.note.state().save().is_ok()
        {
            cx.emit(EditorEvent::Saved);
        }
        cx.notify();
        true
    }

    fn on_toggle_source_mode(
        &mut self,
        _: &ToggleSourceMode,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.toggle_source_mode(cx);
    }

    fn local_point_for_mouse(&mut self, position: Point<Pixels>) -> Option<(f32, f32)> {
        let bounds = self.last_bounds.as_ref()?;
        let layout = self.last_layout.as_ref()?;
        let content_offset_x = self.content_left_offset();
        let width =
            (pixels_to_f32(bounds.size.width) - content_offset_x - CODE_BLOCK_PAD_X).max(0.0);
        let raw_x = pixels_to_f32(position.x - bounds.left()) - content_offset_x;
        let local_y = pixels_to_f32(position.y - bounds.top()) + self.note.state().scroll_y();
        let line = layout.line_at_y(local_y);
        let hang = heading_hang_offset(line);
        let math_center = collapsed_display_math_center_offset(line, width);
        Some((raw_x + hang - math_center, local_y))
    }

    fn handle_find_bar_key_down(
        &mut self,
        keystroke: &Keystroke,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        if self.find_bar.is_none() {
            return false;
        }
        let key = keystroke.key.as_str();
        let mods = keystroke.modifiers;
        if key == "escape" || (mods.control && matches!(key, "[" | "c")) {
            self.find_bar = None;
            window.focus(&self.focus_handle);
            cx.stop_propagation();
            cx.notify();
            return true;
        }
        if key == "enter" && mods.shift && !mods.platform && !mods.alt && !mods.control {
            self.find_prev(cx);
            cx.stop_propagation();
            return true;
        }
        if key == "enter" && !mods.platform && !mods.alt && !mods.control {
            let field = self.find_bar.as_ref().map(FindBarState::active_field);
            match field {
                Some(FindBarField::Query) => self.find_next(cx),
                Some(FindBarField::Replacement) => {
                    self.replace_current_match(cx);
                }
                None => {}
            }
            cx.stop_propagation();
            return true;
        }
        let text_input = if !mods.control && !mods.alt && !mods.platform {
            keystroke
                .key_char
                .as_deref()
                .filter(|s| !s.is_empty() && !s.chars().any(char::is_control))
                .map(str::to_owned)
        } else {
            None
        };
        let is_query = self
            .find_bar
            .as_ref()
            .is_some_and(|fb| fb.active_field() == FindBarField::Query);
        let outcome = if let Some(fb) = self.find_bar.as_mut() {
            let mut copied: Option<String> = None;
            let outcome = fb.active_input_mut().handle_key_edit(
                key,
                mods.platform,
                mods.alt,
                mods.control,
                mods.shift,
                text_input.as_deref(),
                || cx.read_from_clipboard().and_then(|item| item.text()),
                |text| {
                    copied = Some(text);
                },
            );
            if let Some(text) = copied {
                cx.write_to_clipboard(ClipboardItem::new_string(text));
            }
            outcome
        } else {
            LineEditOutcome::Ignored
        };
        if outcome != LineEditOutcome::Ignored {
            if outcome == LineEditOutcome::Changed {
                self.find_bar_after_input_edit(is_query);
            }
            cx.stop_propagation();
            cx.notify();
            return true;
        }
        cx.stop_propagation();
        true
    }

    fn on_key_down(&mut self, event: &KeyDownEvent, window: &mut Window, cx: &mut Context<Self>) {
        self.catch_up_with_other_views();
        self.blink.input(Instant::now());
        if self.context_menu.is_some() {
            if event.keystroke.key == "escape" {
                self.context_menu = None;
                cx.stop_propagation();
                cx.notify();
            }
            return;
        }
        if self.handle_find_bar_key_down(&event.keystroke, window, cx) {
            return;
        }
        if self.handle_popover_key_down(&event.keystroke, cx) {
            return;
        }
        if !self.routes_to_vim(&event.keystroke) {
            return;
        }
        let Some(key) = VimHost::translate_keystroke(&event.keystroke) else {
            return;
        };
        self.refresh_today();
        let Some(layout) = self.last_layout.as_mut() else {
            return;
        };
        self.note.state().apply_scroll(layout);
        let diagnostics: Vec<Span> = layout
            .math_errors()
            .iter()
            .map(|err| Span::new(err.error_range.start, err.error_range.end))
            .collect();
        let previous_status = self.note.state().status_message().to_owned();
        let report = self.vim.step(
            Input::Key(key),
            &mut self.note.state(),
            layout,
            &diagnostics,
        );
        self.sync_inline_popover_after_edit();
        self.start_completion_feedback(previous_status, report.repeat_completions);
        if let Some(loc) = report.jump {
            if loc.note == self.vim.note_id() {
                if let Some(layout) = self.last_layout.as_mut() {
                    self.note.state().follow_caret(layout);
                }
            } else {
                cx.emit(EditorEvent::JumpRequested(loc));
            }
        }
        if let Some((path, split)) = report.open_file {
            cx.emit(EditorEvent::OpenFileRequested { path, split });
        }
        if report.saved {
            cx.emit(EditorEvent::Saved);
        }
        for action in report.actions {
            self.apply_command_action(action, cx);
        }
        let is_escape = key.code() == anthology_vim::KeyCode::Esc
            || (key.modifiers() == anthology_vim::Modifiers::CTRL
                && matches!(key.code(), anthology_vim::KeyCode::Char('c' | '[')));
        if report.consumed {
            cx.stop_propagation();
        } else if is_escape {
            cx.emit(EditorEvent::EscapeUnhandled);
        }
        cx.notify();
    }

    fn offset_for_mouse_position(&mut self, position: Point<Pixels>) -> usize {
        let Some((local_x, local_y)) = self.local_point_for_mouse(position) else {
            return 0;
        };
        let Some(layout) = self.last_layout.as_ref() else {
            return 0;
        };
        self.note.state().hit_test_point(layout, local_x, local_y)
    }

    fn on_mouse_down(
        &mut self,
        event: &MouseDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        cx.stop_propagation();
        window.focus(&self.focus_handle);
        self.context_menu = None;
        self.catch_up_with_other_views();
        self.blink.input(Instant::now());
        self.marked_range = None;
        self.last_mouse_position = Some(event.position);
        self.platform_held = event.modifiers.platform;
        let (Some((x, y)), Some(layout)) = (
            self.local_point_for_mouse(event.position),
            self.last_layout.as_ref(),
        ) else {
            return;
        };
        let clicked_link = if event.modifiers.platform && event.click_count == 1 {
            self.note.state().link_at_point(layout, x, y)
        } else {
            None
        };
        if let Some(link) = clicked_link {
            self.inline_popover = None;
            self.drag_tracker.end();
            self.clear_hover_state(false, cx);
            cx.emit(EditorEvent::LinkClicked {
                destination: link.destination,
                split: event.modifiers.shift,
            });
            cx.notify();
            return;
        }
        let press = Press {
            x,
            y,
            click_count: event.click_count,
            shift: event.modifiers.shift,
            alt: event.modifiers.alt,
        };
        let clicked_date_pill = if event.click_count == 1 && !event.modifiers.shift {
            self.note.state().date_pill_at_point(layout, x, y)
        } else {
            None
        };
        let outcome = self
            .mouse
            .press(press, &mut self.note.state(), &mut self.vim, layout);
        match outcome {
            PressOutcome::Task { command, offset } => {
                self.inline_popover = None;
                self.drag_tracker.end();
                self.run_task_command_at(command, offset, cx);
            }
            PressOutcome::Selected => {
                if let Some((pill_range, raw_token)) = clicked_date_pill {
                    self.refresh_today();
                    let existing_sched = {
                        let state = self.note.state();
                        state.content().and_then(|c| {
                            existing_sched_on_line(c, state.document(), pill_range.start)
                        })
                    };
                    self.inline_popover = Some(InlinePopover::Date(DatePopoverState::for_token(
                        pill_range,
                        &raw_token,
                        self.today,
                        existing_sched,
                    )));
                    self.drag_tracker.end();
                    cx.notify();
                    return;
                }
                self.inline_popover = None;
                self.snippets
                    .on_cursor_moved(self.note.state().selection().head);
                self.drag_tracker.begin(
                    pixels_to_f32(event.position.x),
                    pixels_to_f32(event.position.y),
                );
                cx.notify();
            }
        }
    }

    fn on_right_mouse_down(
        &mut self,
        event: &MouseDownEvent,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        cx.stop_propagation();
        window.focus(&self.focus_handle);
        self.catch_up_with_other_views();
        self.inline_popover = None;
        self.drag_tracker.end();
        let (link, clicked_offset) = match (
            self.local_point_for_mouse(event.position),
            self.last_layout.as_ref(),
        ) {
            (Some((local_x, local_y)), Some(layout)) => {
                let state = self.note.state();
                (
                    state.link_at_point(layout, local_x, local_y),
                    Some(state.hit_test_point(layout, local_x, local_y)),
                )
            }
            _ => (None, None),
        };
        if let Some(offset) = clicked_offset {
            let sel = self.note.state().selected_range();
            if sel.is_empty() || offset < sel.start || offset > sel.end {
                self.note.state().set_caret(offset);
            }
        }
        let (menu_x, menu_y) = match self.last_root_bounds.as_ref() {
            Some(root_bounds) => (
                pixels_to_f32(event.position.x - root_bounds.left()),
                pixels_to_f32(event.position.y - root_bounds.top()),
            ),
            None => (
                pixels_to_f32(event.position.x),
                pixels_to_f32(event.position.y),
            ),
        };
        self.context_menu = Some(EditorContextMenuState {
            x: menu_x,
            y: menu_y,
            link,
        });
        cx.notify();
    }

    fn clear_hover_state(&mut self, clear_platform: bool, cx: &mut Context<Self>) {
        self.last_mouse_position = None;
        if clear_platform {
            self.platform_held = false;
        }
        if self.hovered_link.is_some() || self.hovered_cursor != CursorStyle::IBeam {
            self.hovered_link = None;
            self.hovered_cursor = CursorStyle::IBeam;
            cx.notify();
        }
    }

    fn update_hover_state(
        &mut self,
        position: Point<Pixels>,
        platform: bool,
        cx: &mut Context<Self>,
    ) {
        let (next_cursor, next_link) = if self.scrollbar_dragging || self.scrollbar_hovered {
            (CursorStyle::Arrow, None)
        } else if let (Some((x, y)), Some(layout)) = (
            self.local_point_for_mouse(position),
            self.last_layout.as_ref(),
        ) {
            let state = self.note.state();
            if platform && let Some(link) = state.link_at_point(layout, x, y) {
                (CursorStyle::PointingHand, Some(link))
            } else if state.is_clickable_at_point(layout, x, y) {
                (CursorStyle::PointingHand, None)
            } else {
                (CursorStyle::IBeam, None)
            }
        } else {
            (CursorStyle::IBeam, None)
        };
        if self.hovered_cursor != next_cursor || self.hovered_link != next_link {
            self.hovered_cursor = next_cursor;
            self.hovered_link = next_link;
            cx.notify();
        }
    }

    fn on_modifiers_changed(
        &mut self,
        event: &ModifiersChangedEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.platform_held = event.modifiers.platform;
        if let Some(pos) = self.last_mouse_position {
            self.update_hover_state(pos, event.modifiers.platform, cx);
        } else if !event.modifiers.platform
            && (self.hovered_link.is_some() || self.hovered_cursor == CursorStyle::PointingHand)
        {
            self.hovered_link = None;
            self.hovered_cursor = CursorStyle::IBeam;
            cx.notify();
        }
    }

    fn current_scrollbar_geometry(&self) -> Option<(OverlayScrollbarGeometry, Bounds<Pixels>)> {
        let layout = self.last_layout.as_ref()?;
        let bounds = self.last_bounds.or(self.last_root_bounds)?;
        let viewport_h = pixels_to_f32(bounds.size.height);
        let geom = overlay_scrollbar_geometry(
            self.note.text().scroll_y(),
            layout.total_height(),
            viewport_h,
        )?;
        Some((geom, bounds))
    }

    fn apply_scrollbar_thumb_top(&mut self, thumb_top: f32, geom: OverlayScrollbarGeometry) {
        let travel = (geom.track_height - geom.thumb_height).max(0.0);
        let next_scroll = if travel <= 0.0 {
            0.0
        } else {
            (((thumb_top - geom.track_top) / travel).clamp(0.0, 1.0)) * geom.max_scroll
        };
        self.note.state().set_scroll_y(next_scroll);
        if let Some(layout) = self.last_layout.as_mut() {
            self.note.state().apply_scroll(layout);
        }
    }

    fn on_scrollbar_mouse_down(
        &mut self,
        event: &MouseDownEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        cx.stop_propagation();
        let Some((geom, bounds)) = self.current_scrollbar_geometry() else {
            return;
        };
        let local_y = pixels_to_f32(event.position.y - bounds.top());
        if local_y >= geom.thumb_top && local_y <= geom.thumb_top + geom.thumb_height {
            self.scrollbar_dragging = true;
            self.scrollbar_drag_offset_y = local_y - geom.thumb_top;
        } else {
            let target_top = local_y - geom.thumb_height * 0.5;
            self.apply_scrollbar_thumb_top(target_top, geom);
            self.scrollbar_dragging = true;
            self.scrollbar_drag_offset_y = geom.thumb_height * 0.5;
        }
        cx.notify();
    }

    fn on_mouse_move(&mut self, event: &MouseMoveEvent, _: &mut Window, cx: &mut Context<Self>) {
        self.last_mouse_position = Some(event.position);
        self.platform_held = event.modifiers.platform;
        if self.scrollbar_dragging {
            if let Some((geom, bounds)) = self.current_scrollbar_geometry() {
                let local_y = pixels_to_f32(event.position.y - bounds.top());
                self.apply_scrollbar_thumb_top(local_y - self.scrollbar_drag_offset_y, geom);
                cx.notify();
            }
            return;
        }
        if !self.drag_tracker.update(
            pixels_to_f32(event.position.x),
            pixels_to_f32(event.position.y),
        ) {
            self.update_hover_state(event.position, event.modifiers.platform, cx);
            return;
        }
        let (Some((x, y)), Some(layout)) = (
            self.local_point_for_mouse(event.position),
            self.last_layout.as_ref(),
        ) else {
            return;
        };
        if !self
            .mouse
            .drag(x, y, &mut self.note.state(), &self.vim, layout)
        {
            let offset = self.note.state().hit_test_point(layout, x, y);
            self.note.state().extend_selection_to(offset);
        }
        cx.notify();
    }

    fn on_mouse_up(&mut self, _: &MouseUpEvent, _: &mut Window, cx: &mut Context<Self>) {
        self.drag_tracker.end();
        if self.scrollbar_dragging {
            self.scrollbar_dragging = false;
            cx.notify();
        }
    }

    fn on_link_popover_scroll_wheel(
        &mut self,
        event: &ScrollWheelEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        cx.stop_propagation();
        let delta = event.delta.pixel_delta(px(LINK_PICKER_ROW_H));
        self.popover_scroll_accum += -pixels_to_f32(delta.y);
        let step_px = LINK_PICKER_ROW_H * 0.6;
        let mut changed = false;
        if let Some(InlinePopover::Link(picker)) = self.inline_popover.as_mut() {
            while self.popover_scroll_accum >= step_px {
                self.popover_scroll_accum -= step_px;
                picker.move_down();
                changed = true;
            }
            while self.popover_scroll_accum <= -step_px {
                self.popover_scroll_accum += step_px;
                picker.move_up();
                changed = true;
            }
        }
        if changed {
            cx.notify();
        }
    }

    fn on_scroll_wheel(
        &mut self,
        event: &ScrollWheelEvent,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let delta = event.delta.pixel_delta(px(self.theme.body_line_height));
        let max_scroll = match (self.last_layout.as_ref(), self.last_bounds.as_ref()) {
            (Some(layout), Some(bounds)) => {
                (layout.total_height() - pixels_to_f32(bounds.size.height)).max(0.0)
            }
            _ => 0.0,
        };
        self.note
            .state()
            .scroll_by(-pixels_to_f32(delta.y), max_scroll);
        if let Some(layout) = self.last_layout.as_mut() {
            self.note.state().apply_scroll(layout);
        }
        cx.notify();
    }

    fn offset_from_utf16(&self, offset: usize) -> usize {
        self.note
            .text()
            .content()
            .map_or(0, |content| content.utf16_to_utf8(offset))
    }

    fn offset_to_utf16(&self, offset: usize) -> usize {
        self.note
            .text()
            .content()
            .map_or(0, |content| content.utf8_to_utf16(offset))
    }

    fn range_from_utf16(&self, range_utf16: &Range<usize>) -> Range<usize> {
        self.offset_from_utf16(range_utf16.start)..self.offset_from_utf16(range_utf16.end)
    }

    fn range_to_utf16(&self, range: &Range<usize>) -> Range<usize> {
        self.offset_to_utf16(range.start)..self.offset_to_utf16(range.end)
    }

    pub fn status(&mut self) -> EditorStatus {
        let mut state = self.note.state();
        let (line, column) = state.caret_line_column().unwrap_or((1, 1));
        let word_count = state.word_count();
        let head = state.selection().head;
        let enabled = self.vim.is_enabled();
        let search_match_count = if enabled && self.vim.engine().search_highlight_active() {
            let text = state.text();
            self.vim.engine().search_match_status(&text, head)
        } else {
            None
        };
        EditorStatus {
            line,
            column,
            word_count,
            source_mode: self.source_mode,
            search_match_count,
            vim_mode: enabled.then(|| self.vim.mode_label()),
            vim_pending: if enabled {
                self.vim.pending_display()
            } else {
                String::new()
            },
            vim_command_line: if enabled {
                self.vim.command_line_display()
            } else {
                None
            },
            message: state.status_message().to_owned(),
        }
    }
}

impl EventEmitter<EditorEvent> for EditorView {}

impl Focusable for EditorView {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus_handle.clone()
    }
}

impl EntityInputHandler for EditorView {
    fn text_for_range(
        &mut self,
        range_utf16: Range<usize>,
        actual_range: &mut Option<Range<usize>>,
        _window: &mut Window,
        _cx: &mut Context<Self>,
    ) -> Option<String> {
        let range = self.range_from_utf16(&range_utf16);
        actual_range.replace(self.range_to_utf16(&range));
        self.note.state().content()?.slice(range).ok()
    }

    fn selected_text_range(
        &mut self,
        _ignore_disabled_input: bool,
        _window: &mut Window,
        _cx: &mut Context<Self>,
    ) -> Option<UTF16Selection> {
        let sel = self.note.state().selection();
        let range = self.note.state().selected_range();
        Some(UTF16Selection {
            range: self.range_to_utf16(&range),
            reversed: sel.head < sel.anchor,
        })
    }

    fn marked_text_range(
        &self,
        _window: &mut Window,
        _cx: &mut Context<Self>,
    ) -> Option<Range<usize>> {
        self.marked_range
            .as_ref()
            .map(|range| self.range_to_utf16(range))
    }

    fn unmark_text(&mut self, _window: &mut Window, _cx: &mut Context<Self>) {
        self.marked_range = None;
    }

    fn replace_text_in_range(
        &mut self,
        range_utf16: Option<Range<usize>>,
        new_text: &str,
        _window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.catch_up_with_other_views();
        if let Some(fb) = self.find_bar.as_mut() {
            self.marked_range = None;
            let is_query = fb.active_field() == FindBarField::Query;
            if fb.active_input_mut().insert_str(new_text) {
                self.find_bar_after_input_edit(is_query);
                cx.notify();
            }
            return;
        }
        if let Some(InlinePopover::Date(date_pop)) = self.inline_popover.as_mut()
            && !date_pop.is_inline()
        {
            self.marked_range = None;
            date_pop.push_str(new_text);
            cx.notify();
            return;
        }
        if self.vim.is_enabled() {
            if matches!(
                self.vim.mode(),
                Mode::Normal | Mode::Visual(_) | Mode::OperatorPending
            ) || self.vim.engine().confirm_active()
            {
                self.marked_range = None;
                return;
            }
            if matches!(self.vim.mode(), Mode::Search | Mode::CommandLine) {
                self.marked_range = None;
                if let Some(layout) = self.last_layout.as_ref() {
                    self.vim.step(
                        Input::Text(new_text.to_owned()),
                        &mut self.note.state(),
                        layout,
                        &[],
                    );
                    cx.notify();
                }
                return;
            }
            if matches!(self.vim.mode(), Mode::Insert | Mode::Replace) {
                let is_plain_insert = self.vim.mode() == Mode::Insert
                    && range_utf16.is_none()
                    && self.marked_range.is_none();
                let clear_range = range_utf16
                    .as_ref()
                    .map(|r| self.range_from_utf16(r))
                    .or_else(|| self.marked_range.take());
                self.marked_range = None;
                if is_plain_insert && self.try_handle_auto_pair(new_text) {
                    cx.notify();
                    return;
                }
                if let Some(range) = clear_range
                    && !range.is_empty()
                    && let Some(applied) = self.note.state().replace_range_with_edits(range, "")
                {
                    self.vim.notify_edited(&applied);
                }
                if let Some(layout) = self.last_layout.as_ref() {
                    self.vim.step(
                        Input::Text(new_text.to_owned()),
                        &mut self.note.state(),
                        layout,
                        &[],
                    );
                    if self.vim.mode() == Mode::Insert {
                        self.handle_text_inserted_for_popovers(new_text);
                    }
                    cx.notify();
                }
                return;
            }
        }
        if range_utf16.is_none()
            && self.marked_range.is_none()
            && self.try_handle_auto_pair(new_text)
        {
            cx.notify();
            return;
        }
        let range = range_utf16
            .as_ref()
            .map(|r| self.range_from_utf16(r))
            .or_else(|| self.marked_range.take())
            .unwrap_or_else(|| self.note.state().selected_range());
        self.marked_range = None;
        let applied = self.note.state().replace_range_with_edits(range, new_text);
        if let Some(applied) = applied {
            self.snippets.on_edited(&applied);
            self.snippets
                .on_cursor_moved(self.note.state().selection().head);
            self.vim.notify_edited(&applied);
            self.handle_text_inserted_for_popovers(new_text);
            cx.notify();
        }
    }

    fn replace_and_mark_text_in_range(
        &mut self,
        range_utf16: Option<Range<usize>>,
        new_text: &str,
        new_selected_range_utf16: Option<Range<usize>>,
        _window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.catch_up_with_other_views();
        if self.vim.is_enabled() && !matches!(self.vim.mode(), Mode::Insert | Mode::Replace) {
            return;
        }
        let range = range_utf16
            .as_ref()
            .map(|r| self.range_from_utf16(r))
            .or_else(|| self.marked_range.clone())
            .unwrap_or_else(|| self.note.state().selected_range());
        let start = range.start;
        let applied = self.note.state().replace_range_with_edits(range, new_text);
        if let Some(applied) = applied {
            self.vim.notify_edited(&applied);
            if new_text.is_empty() {
                self.marked_range = None;
            } else {
                self.marked_range = Some(start..start + new_text.len());
            }
            if let Some(sel_utf16) = new_selected_range_utf16 {
                let sel = resolve_ime_selection(start, new_text, sel_utf16);
                if sel.start == sel.end {
                    self.note.state().set_caret(sel.end);
                } else {
                    self.note.state().set_selection(sel.start, sel.end);
                }
            }
            cx.notify();
        }
    }

    fn bounds_for_range(
        &mut self,
        range_utf16: Range<usize>,
        bounds: Bounds<Pixels>,
        _window: &mut Window,
        _cx: &mut Context<Self>,
    ) -> Option<Bounds<Pixels>> {
        let layout = self.last_layout.as_ref()?;
        let range = self.range_from_utf16(&range_utf16);
        let line = layout.visual_line_layout_at(range.start);
        let hang = heading_hang_offset(line);
        let scroll_y = self.note.state().scroll_y();
        let content_offset_x = self.content_left_offset();
        let x0 = layout.x_of(range.start) - hang + content_offset_x;
        let x1 = (layout.x_of(range.end) - hang + content_offset_x).max(x0 + 2.0);
        let top = line.y - scroll_y;
        Some(Bounds::from_corners(
            point(bounds.left() + px(x0), bounds.top() + px(top)),
            point(bounds.left() + px(x1), bounds.top() + px(top + line.height)),
        ))
    }

    fn character_index_for_point(
        &mut self,
        point: Point<Pixels>,
        _window: &mut Window,
        _cx: &mut Context<Self>,
    ) -> Option<usize> {
        let offset = self.offset_for_mouse_position(point);
        Some(self.offset_to_utf16(offset))
    }
}

struct PaintedTextRun {
    origin: Point<Pixels>,
    line_height: Pixels,
    shaped: Arc<ShapedLine>,
}

struct PaintedInlineBox {
    background: PaintQuad,
    label_origin: Point<Pixels>,
    label_height: Pixels,
    label: Arc<ShapedLine>,
}

struct PaintedPath {
    path: gpui::Path<Pixels>,
    color: Hsla,
}

struct PaintedImage {
    bounds: Bounds<Pixels>,
    corner_radii: Corners<Pixels>,
    image: Arc<RenderImage>,
    border: PaintQuad,
}

struct EditorPrepaintState {
    layout: Option<Layout>,
    layout_key: LayoutKey,
    block_decorations: Vec<PaintQuad>,
    cursor_line_quad: Option<PaintQuad>,
    selection_quads: Vec<PaintQuad>,
    text_runs: Vec<PaintedTextRun>,
    inline_boxes: Vec<PaintedInlineBox>,
    painted_images: Vec<PaintedImage>,
    math_quads: Vec<PaintQuad>,
    math_paths: Vec<PaintedPath>,
    math_glyphs: Vec<PaintedTextRun>,
    checkbox_quads: Vec<PaintQuad>,
    checkbox_paths: Vec<PaintedPath>,
    pill_icon_quads: Vec<PaintQuad>,
    pill_icon_paths: Vec<PaintedPath>,
    strike_quads: Vec<PaintQuad>,
    caret_quad: Option<PaintQuad>,
}

pub fn heading_hang_offset(line: &VisualLineLayout) -> f32 {
    if !line.block_style.is_heading
        || line.block_style.blockquote_depth > 0
        || line.block_style.is_setext_underline
    {
        return 0.0;
    }
    if let Some(first) = line.runs.first()
        && first.kind == RunKind::Text(RunStyle::SyntaxRevealed)
    {
        return first.width.min(72.0);
    }
    0.0
}

fn run_baseline_offset(shaped: &ShapedLine, line_height: f32) -> f32 {
    (line_height + pixels_to_f32(shaped.ascent) - pixels_to_f32(shaped.descent)) * 0.5
}

fn build_checkmark_path(box_origin: Point<Pixels>, box_size: f32) -> Option<gpui::Path<Pixels>> {
    let mut builder = PathBuilder::stroke(px(1.8));
    builder.move_to(point(
        box_origin.x + px(box_size * 0.22),
        box_origin.y + px(box_size * 0.52),
    ));
    builder.line_to(point(
        box_origin.x + px(box_size * 0.42),
        box_origin.y + px(box_size * 0.72),
    ));
    builder.line_to(point(
        box_origin.x + px(box_size * 0.78),
        box_origin.y + px(box_size * 0.28),
    ));
    builder.build().ok()
}

fn pill_icon_shapes(
    icon: PillIcon,
    origin: Point<Pixels>,
    color: Hsla,
    quads: &mut Vec<PaintQuad>,
    paths: &mut Vec<PaintedPath>,
) {
    let at = |x: f32, y: f32| point(origin.x + px(x), origin.y + px(y));
    for shape in icon.shapes() {
        match shape {
            IconShape::Outline {
                x,
                y,
                w,
                h,
                radius,
                stroke,
            } => quads.push(quad(
                Bounds::new(at(x, y), size(px(w), px(h))),
                px(radius),
                Hsla::transparent_black(),
                px(stroke),
                color,
                BorderStyle::Solid,
            )),
            IconShape::Bar { x, y, w, h } => {
                quads.push(fill(Bounds::new(at(x, y), size(px(w), px(h))), color));
            }
            IconShape::Polygon(points) => {
                let mut builder = PathBuilder::fill();
                let mut corners = points.iter().map(|&(x, y)| at(x, y));
                if let Some(first) = corners.next() {
                    builder.move_to(first);
                    for corner in corners {
                        builder.line_to(corner);
                    }
                    builder.close();
                }
                if let Ok(path) = builder.build() {
                    paths.push(PaintedPath { path, color });
                }
            }
        }
    }
}

struct EditorCanvasElement {
    editor: Entity<EditorView>,
}

impl IntoElement for EditorCanvasElement {
    type Element = Self;

    fn into_element(self) -> Self::Element {
        self
    }
}

impl Element for EditorCanvasElement {
    type RequestLayoutState = ();
    type PrepaintState = EditorPrepaintState;

    fn id(&self) -> Option<ElementId> {
        None
    }

    fn source_location(&self) -> Option<&'static core::panic::Location<'static>> {
        None
    }

    fn request_layout(
        &mut self,
        _id: Option<&GlobalElementId>,
        _inspector_id: Option<&gpui::InspectorElementId>,
        window: &mut Window,
        cx: &mut App,
    ) -> (LayoutId, Self::RequestLayoutState) {
        let mut style = Style::default();
        style.size.width = relative(1.0).into();
        style.size.height = relative(1.0).into();
        (window.request_layout(style, [], cx), ())
    }

    fn prepaint(
        &mut self,
        _id: Option<&GlobalElementId>,
        _inspector_id: Option<&gpui::InspectorElementId>,
        bounds: Bounds<Pixels>,
        _request_layout: &mut Self::RequestLayoutState,
        window: &mut Window,
        cx: &mut App,
    ) -> Self::PrepaintState {
        let total_width = pixels_to_f32(bounds.size.width).max(120.0);
        let height = pixels_to_f32(bounds.size.height).max(120.0);
        let (
            theme,
            today,
            math_cache,
            shaped_line_cache,
            image_cache,
            note_path,
            vault_root,
            source_mode,
            num_opt,
            rel_opt,
        ) = {
            let view = self.editor.read(cx);
            let (num, rel) = view.line_number_mode();
            (
                view.theme.clone(),
                view.today,
                view.math_cache.clone(),
                view.shaped_line_cache.clone(),
                view.image_cache.clone(),
                view.note.text().file_path().map(Path::to_path_buf),
                view.vault_root.clone(),
                view.source_mode,
                num,
                rel,
            )
        };
        let gutter_active = num_opt || rel_opt;
        let gutter_w = if gutter_active {
            LINE_NUMBER_GUTTER_W
        } else {
            0.0
        };
        let width = (total_width - gutter_w - CODE_BLOCK_PAD_X * 2.0).max(120.0);
        let config = LayoutConfig {
            max_width: Some(width),
            viewport_height: height,
        };
        let shaper = GpuiTextShaper::with_caches(
            window.text_system().clone(),
            theme.clone(),
            today,
            math_cache.clone(),
            shaped_line_cache,
        )
        .with_image_context(
            image_cache.clone(),
            note_path.clone(),
            vault_root.clone(),
            width,
        );
        let image_generation = image_cache.generation();
        let (layout_key, layout) = self.editor.update(cx, |view, _| {
            let (stamp, cursor) = {
                let state = view.note.state();
                (state.edit_stamp(), state.cursor())
            };
            let key = LayoutKey {
                stamp,
                cursor,
                width_bits: width.to_bits(),
                height_bits: height.to_bits(),
                today,
                source_mode,
                gutter_active,
                image_generation,
            };
            let cached = if view.layout_key == Some(key) {
                view.last_layout.take()
            } else {
                None
            };
            let layout = cached
                .or_else(|| {
                    if source_mode {
                        view.note.state().build_source_layout(&shaper, config)
                    } else {
                        let state = view.note.state();
                        state.build_layout_cached(&mut view.block_height_cache, &shaper, config)
                    }
                })
                .map(|mut layout| {
                    view.note.state().follow_caret(&mut layout);
                    layout
                });
            (key, layout)
        });
        let mut borrowed = self.editor.as_mut(cx);
        let view: &mut EditorView = &mut borrowed;
        let now = Instant::now();
        let state = view.note.state();
        let stamp = state.edit_stamp();
        let feedback = view.feedback.as_ref();

        let Some(layout) = layout else {
            return EditorPrepaintState {
                layout: None,
                layout_key,
                block_decorations: Vec::new(),
                cursor_line_quad: None,
                selection_quads: Vec::new(),
                text_runs: Vec::new(),
                inline_boxes: Vec::new(),
                painted_images: Vec::new(),
                math_quads: Vec::new(),
                math_paths: Vec::new(),
                math_glyphs: Vec::new(),
                checkbox_quads: Vec::new(),
                checkbox_paths: Vec::new(),
                pill_icon_quads: Vec::new(),
                pill_icon_paths: Vec::new(),
                strike_quads: Vec::new(),
                caret_quad: None,
            };
        };

        let Some(content) = state.content() else {
            return EditorPrepaintState {
                layout: Some(layout),
                layout_key,
                block_decorations: Vec::new(),
                cursor_line_quad: None,
                selection_quads: Vec::new(),
                text_runs: Vec::new(),
                inline_boxes: Vec::new(),
                painted_images: Vec::new(),
                math_quads: Vec::new(),
                math_paths: Vec::new(),
                math_glyphs: Vec::new(),
                checkbox_quads: Vec::new(),
                checkbox_paths: Vec::new(),
                pill_icon_quads: Vec::new(),
                pill_icon_paths: Vec::new(),
                strike_quads: Vec::new(),
                caret_quad: None,
            };
        };

        let scroll_y = state.scroll_y();
        let sel_ranges = selection_ranges_for_paint(&state);
        let head = state.selection().head;
        let head_line = layout.visual_line_layout_at(head);
        let head_hang = heading_hang_offset(head_line);
        let caret_logical_line = head_line.logical_line;
        let content_left = bounds.left() + px(CODE_BLOCK_PAD_X + gutter_w);
        let content_w = px(width);
        let (search_matches, active_find_match) = if let Some(fb) = view.find_bar.as_ref() {
            (fb.matches().to_vec(), fb.active_match_range())
        } else if view.vim.is_enabled() && view.vim.engine().search_highlight_active() {
            (view.vim.engine().search_matches(&content.text()), None)
        } else {
            (Vec::new(), None)
        };

        let cursor_line_top = head_line.y - scroll_y;
        let cursor_line_quad =
            (cursor_line_top + head_line.height >= 0.0 && cursor_line_top <= height).then(|| {
                fill(
                    Bounds::new(
                        point(bounds.left(), bounds.top() + px(cursor_line_top)),
                        size(bounds.size.width, px(head_line.height)),
                    ),
                    theme.cursor_line,
                )
            });

        let mut block_decorations = Vec::new();
        let mut selection_quads = Vec::new();
        let mut text_runs = Vec::new();
        let mut inline_boxes = Vec::new();
        let mut painted_images = Vec::new();
        let mut math_quads = Vec::new();
        let mut math_paths = Vec::new();
        let mut math_glyphs = Vec::new();
        let mut checkbox_quads = Vec::new();
        let mut checkbox_paths = Vec::new();
        let mut pill_icon_quads = Vec::new();
        let mut pill_icon_paths = Vec::new();
        let mut strike_quads = Vec::new();
        let body_sample = shaper.shape_styled_text("x", RunStyle::BODY);

        let all_lines = layout.lines();
        let first_visible = all_lines.partition_point(|line| line.y + line.height < scroll_y);
        let end_visible = all_lines.partition_point(|line| line.y <= scroll_y + height);

        let mut scan_start = first_visible;
        while scan_start > 0 && all_lines[scan_start - 1].block_style.in_fenced_code {
            scan_start -= 1;
        }
        let mut idx = scan_start;
        while idx < end_visible {
            if !all_lines[idx].block_style.in_fenced_code {
                idx += 1;
                continue;
            }
            let start_idx = idx;
            while idx + 1 < all_lines.len() && all_lines[idx + 1].block_style.in_fenced_code {
                idx += 1;
            }
            let end_idx = idx;
            let first = &all_lines[start_idx];
            let last = &all_lines[end_idx];
            let lang = content
                .line_content_range(first.logical_line)
                .ok()
                .and_then(|first_range| content.slice(first_range).ok())
                .map(|fence_line| {
                    let trimmed = fence_line.trim();
                    trimmed
                        .strip_prefix("```")
                        .or_else(|| trimmed.strip_prefix("~~~"))
                        .map(|rest| {
                            rest.trim_start_matches(['`', '~'])
                                .split_whitespace()
                                .next()
                                .unwrap_or("")
                                .to_owned()
                        })
                        .unwrap_or_default()
                })
                .unwrap_or_default();
            let first_is_hidden_fence =
                !first.runs.is_empty() && first.runs.iter().all(|r| r.kind == RunKind::Hidden);
            let pad_top = if !lang.is_empty() && first_is_hidden_fence {
                18.0_f32
            } else {
                6.0_f32
            };
            let pad_bottom = 6.0_f32;
            let box_top = first.y - scroll_y - pad_top;
            let box_bottom = last.y + last.height - scroll_y + pad_bottom;
            if box_bottom >= 0.0 && box_top <= height {
                let (border_w, border_color) = if theme.is_dark {
                    (px(1.0), theme.border)
                } else {
                    (px(0.0), Hsla::transparent_black())
                };
                let box_left = (content_left - px(CODE_BLOCK_PAD_X)).max(bounds.left());
                let box_right =
                    (content_left + content_w + px(CODE_BLOCK_PAD_X)).min(bounds.right());
                let box_w = (box_right - box_left).max(px(1.0));
                block_decorations.push(quad(
                    Bounds::new(
                        point(box_left, bounds.top() + px(box_top)),
                        size(box_w, px((box_bottom - box_top).max(1.0))),
                    ),
                    px(8.0),
                    theme.code_bg,
                    border_w,
                    border_color,
                    BorderStyle::Solid,
                ));
                if !lang.is_empty() {
                    let shaped_lang = shaper.shape_code_label(&lang);
                    let lang_x = (pixels_to_f32(box_w)
                        - pixels_to_f32(shaped_lang.width)
                        - CODE_BLOCK_PAD_X)
                        .max(0.0);
                    text_runs.push(PaintedTextRun {
                        origin: point(box_left + px(lang_x), bounds.top() + px(box_top + 4.0)),
                        line_height: px(16.0),
                        shaped: shaped_lang,
                    });
                }
            }
            idx += 1;
        }

        for line in &all_lines[first_visible..end_visible] {
            let line_top = line.y - scroll_y;

            let hang = heading_hang_offset(line);

            if gutter_active
                && content
                    .line_range(line.logical_line)
                    .is_ok_and(|lr| lr.start == line.range.start)
                && let Some(label) =
                    line_number_label(line.logical_line, caret_logical_line, num_opt, rel_opt)
            {
                let shaped =
                    shaper.shape_gutter_number(&label, line.logical_line == caret_logical_line);
                let num_x = (gutter_w - 10.0 - pixels_to_f32(shaped.width)).max(0.0);
                text_runs.push(PaintedTextRun {
                    origin: point(bounds.left() + px(num_x), bounds.top() + px(line_top)),
                    line_height: px(line.height),
                    shaped,
                });
            }

            if line.block_style.blockquote_depth > 0 {
                for depth in 0..line.block_style.blockquote_depth {
                    let bar_x = 2.0 + (depth as f32) * 14.0;
                    let bar_color = if depth == 0 {
                        theme.accent_line
                    } else {
                        theme.border_strong
                    };
                    block_decorations.push(fill(
                        Bounds::new(
                            point(content_left + px(bar_x), bounds.top() + px(line_top)),
                            size(px(2.5), px(line.height)),
                        ),
                        bar_color,
                    ));
                }
            }

            if line.block_style.is_thematic_break
                && !line.runs.is_empty()
                && line.runs.iter().all(|r| r.kind == RunKind::Hidden)
            {
                let rule_y = line_top + line.height * 0.5;
                block_decorations.push(fill(
                    Bounds::new(
                        point(content_left, bounds.top() + px(rule_y)),
                        size(content_w, px(1.5)),
                    ),
                    theme.text_muted.alpha(0.45),
                ));
            }

            if line.block_style.is_setext_underline
                && !line.runs.is_empty()
                && line.runs.iter().all(|r| r.kind == RunKind::Hidden)
            {
                block_decorations.push(fill(
                    Bounds::new(
                        point(content_left, bounds.top() + px(line_top + 4.0)),
                        size(content_w, px(1.0)),
                    ),
                    theme.border_strong,
                ));
            }

            for match_range in &search_matches {
                if !match_range.is_empty()
                    && match_range.start < line.range.end
                    && match_range.end > line.range.start
                {
                    let start_off = match_range.start.max(line.range.start);
                    let end_off = match_range.end.min(line.range.end);
                    let x0 = layout.x_of(start_off) - hang;
                    let x1 = if end_off >= line.range.end {
                        (line.width - hang).max(x0 + 6.0)
                    } else {
                        (layout.x_of(end_off) - hang).max(x0 + 2.0)
                    };
                    let is_current = match active_find_match.as_ref() {
                        Some(active) => active == match_range,
                        None => head >= match_range.start && head < match_range.end,
                    };
                    let color = if is_current {
                        theme.accent.alpha(0.45)
                    } else {
                        theme.accent.alpha(0.22)
                    };
                    selection_quads.push(fill(
                        Bounds::new(
                            point(content_left + px(x0), bounds.top() + px(line_top)),
                            size(px((x1 - x0).max(2.0)), px(line.height)),
                        ),
                        color,
                    ));
                }
            }

            for sel_range in &sel_ranges {
                if !sel_range.is_empty()
                    && sel_range.start < line.range.end
                    && sel_range.end > line.range.start
                {
                    let start_off = sel_range.start.max(line.range.start);
                    let end_off = sel_range.end.min(line.range.end);
                    let x0 = layout.x_of(start_off) - hang;
                    let x1 = if end_off >= line.range.end {
                        (line.width - hang).max(x0 + 6.0)
                    } else {
                        (layout.x_of(end_off) - hang).max(x0 + 2.0)
                    };
                    selection_quads.push(fill(
                        Bounds::new(
                            point(content_left + px(x0), bounds.top() + px(line_top)),
                            size(px((x1 - x0).max(2.0)), px(line.height)),
                        ),
                        theme.selection,
                    ));
                }
            }

            let tone = TaskTone::of(&line.block_style);
            let body_strike_y = run_baseline_offset(&body_sample, line.height)
                - pixels_to_f32(body_sample.ascent) * 0.3;
            if let (Some((x0, x1)), Some(color)) = (line.strike, theme.struck_text_color(tone)) {
                strike_quads.push(fill(
                    Bounds::new(
                        point(
                            content_left + px(x0 - hang),
                            bounds.top() + px(line_top + body_strike_y),
                        ),
                        size(px((x1 - x0).max(0.0)), px(1.0)),
                    ),
                    color,
                ));
            }
            let line_runs_start = text_runs.len();
            for run in &line.runs {
                let run_x = run.x - hang;
                match &run.kind {
                    RunKind::Hidden => {}
                    RunKind::Text(style) => {
                        if let Ok(slice) = content.slice(run.range.clone())
                            && !slice.is_empty()
                        {
                            let shaped = if *style == RunStyle::PillToken {
                                shaper.shape_pill_token(&slice, tone)
                            } else if line.block_style.in_fenced_code && *style == RunStyle::Code {
                                shaper.shape_code_line(&slice)
                            } else {
                                shaper.shape_styled_text_with_tone(&slice, *style, tone)
                            };
                            text_runs.push(PaintedTextRun {
                                origin: point(
                                    content_left + px(run_x),
                                    bounds.top() + px(line_top),
                                ),
                                line_height: px(line.height),
                                shaped,
                            });
                        }
                    }
                    RunKind::InlineBox(BoxKind::Checkbox { state }) => {
                        let state =
                            if feedback.is_some_and(|f| f.shows_done(&run.range, stamp, now)) {
                                &TaskState::Done
                            } else {
                                state
                            };
                        let cb_size = 15.0_f32;
                        let cb_x = run_x + ((run.width - cb_size) * 0.42).max(2.0);
                        let cb_y = line_top + ((line.height - cb_size) * 0.5 + 0.5).max(0.0);
                        let cb_origin = point(content_left + px(cb_x), bounds.top() + px(cb_y));
                        let cb_bounds = Bounds::new(cb_origin, size(px(cb_size), px(cb_size)));
                        match state {
                            TaskState::Open => {
                                checkbox_quads.push(quad(
                                    cb_bounds,
                                    px(3.5),
                                    theme.surface,
                                    px(1.5),
                                    theme.border_strong,
                                    BorderStyle::Solid,
                                ));
                            }
                            TaskState::Done => {
                                checkbox_quads.push(quad(
                                    cb_bounds,
                                    px(3.5),
                                    theme.accent,
                                    px(1.5),
                                    theme.accent,
                                    BorderStyle::Solid,
                                ));
                                if let Some(path) = build_checkmark_path(cb_origin, cb_size) {
                                    checkbox_paths.push(PaintedPath {
                                        path,
                                        color: theme.accent_ink,
                                    });
                                }
                            }
                            TaskState::Cancelled => {
                                checkbox_quads.push(quad(
                                    cb_bounds,
                                    px(3.5),
                                    theme.surface,
                                    px(1.5),
                                    theme.pill_border,
                                    BorderStyle::Solid,
                                ));
                                let dash_w = 7.0_f32;
                                let dash_h = 1.8_f32;
                                checkbox_quads.push(fill(
                                    Bounds::new(
                                        point(
                                            cb_origin.x + px((cb_size - dash_w) * 0.5),
                                            cb_origin.y + px((cb_size - dash_h) * 0.5),
                                        ),
                                        size(px(dash_w), px(dash_h)),
                                    ),
                                    theme.text_muted,
                                ));
                            }
                        }
                    }
                    RunKind::InlineBox(BoxKind::TaskPill { text }) => {
                        let pill = shaper.shape_pill(text, tone);
                        let (bg, border) = if !tone.is_struck()
                            && feedback.is_some_and(|f| f.flashes(&run.range, stamp, now))
                        {
                            (theme.accent_soft, theme.accent)
                        } else {
                            (pill.look.fill, pill.look.border)
                        };
                        let border_style = if pill.look.dashed {
                            BorderStyle::Dashed
                        } else {
                            BorderStyle::Solid
                        };
                        let inset_y = 3.5_f32;
                        let geometry = pill_geometry(run_x, run.width);
                        let box_h = (line.height - inset_y * 2.0).max(16.0);
                        let box_top = line_top + inset_y;
                        let box_bounds = Bounds::new(
                            point(
                                content_left + px(geometry.box_x),
                                bounds.top() + px(box_top),
                            ),
                            size(px(geometry.box_w), px(box_h)),
                        );
                        let background =
                            quad(box_bounds, px(5.0), bg, px(1.0), border, border_style);
                        let mut text_x = geometry.label_x;
                        if let Some(icon) = pill.label.icon {
                            let icon_origin = point(
                                (content_left + px(geometry.label_x)).round(),
                                (bounds.top() + px(box_top + (box_h - PILL_ICON_SIZE) * 0.5))
                                    .round(),
                            );
                            pill_icon_shapes(
                                icon,
                                icon_origin,
                                pill.look.text,
                                &mut pill_icon_quads,
                                &mut pill_icon_paths,
                            );
                            text_x += PILL_ICON_SIZE + PILL_ICON_GAP;
                        }
                        inline_boxes.push(PaintedInlineBox {
                            background,
                            label_origin: point(
                                content_left + px(text_x),
                                bounds.top() + px(line_top),
                            ),
                            label_height: px(line.height),
                            label: pill.text,
                        });
                    }
                    RunKind::InlineBox(BoxKind::InlineMath { tex })
                    | RunKind::InlineBox(BoxKind::DisplayMath { tex }) => {
                        let is_display =
                            matches!(run.kind, RunKind::InlineBox(BoxKind::DisplayMath { .. }));
                        let math_color = theme.struck_text_color(tone).unwrap_or(theme.text);
                        let font_size = shaper.math_font_size(is_display);
                        if let Ok(rendered) =
                            math_cache.render(tex, is_display, font_size, math_color)
                        {
                            let (box_x, box_y) = if is_display && line.is_collapsed {
                                (
                                    ((width - rendered.width) * 0.5).max(0.0),
                                    line_top + DISPLAY_MATH_SPACE_ABOVE,
                                )
                            } else if is_display {
                                (
                                    run_x + INLINE_MATH_PAD_X,
                                    line_top + ((line.height - rendered.height) * 0.5).max(0.0),
                                )
                            } else {
                                let target_base = run_baseline_offset(&body_sample, line.height);
                                (
                                    run_x + INLINE_MATH_PAD_X,
                                    line_top + (target_base - rendered.baseline).max(0.0),
                                )
                            };
                            for prim in &rendered.primitives {
                                match prim {
                                    MathPrimitive::GlyphRun {
                                        x,
                                        y,
                                        text,
                                        font_size,
                                        style,
                                    } => {
                                        let shaped = shaper
                                            .shape_math_glyph(text, *font_size, *style, math_color);
                                        let lh = (*font_size * 1.2).max(12.0);
                                        let base = run_baseline_offset(&shaped, lh);
                                        math_glyphs.push(PaintedTextRun {
                                            origin: point(
                                                content_left + px(box_x + *x),
                                                bounds.top() + px(box_y + *y - base),
                                            ),
                                            line_height: px(lh),
                                            shaped,
                                        });
                                    }
                                    MathPrimitive::Rule {
                                        x,
                                        y,
                                        width,
                                        height,
                                    } => {
                                        math_quads.push(fill(
                                            Bounds::new(
                                                point(
                                                    content_left + px(box_x + *x),
                                                    bounds.top() + px(box_y + *y),
                                                ),
                                                size(px(*width), px(*height)),
                                            ),
                                            math_color,
                                        ));
                                    }
                                    MathPrimitive::StrokePath {
                                        points,
                                        stroke_width,
                                    } => {
                                        let mut builder = PathBuilder::stroke(px(*stroke_width));
                                        let mut pts = points.iter().map(|&(px_x, px_y)| {
                                            point(
                                                content_left + px(box_x + px_x),
                                                bounds.top() + px(box_y + px_y),
                                            )
                                        });
                                        if let Some(first) = pts.next() {
                                            builder.move_to(first);
                                            for pt in pts {
                                                builder.line_to(pt);
                                            }
                                            if let Ok(path) = builder.build() {
                                                math_paths.push(PaintedPath {
                                                    path,
                                                    color: math_color,
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    RunKind::InlineBox(BoxKind::Image { target, .. }) => {
                        let lookup = image_cache.lookup_or_queue(
                            note_path.as_deref(),
                            vault_root.as_deref(),
                            target,
                        );
                        match lookup {
                            ImageLookup::Ready {
                                image,
                                width: nat_w,
                                height: nat_h,
                            } => {
                                let avail_h = (line.height - IMAGE_MARGIN_Y * 2.0).max(16.0);
                                let (disp_w, disp_h) = image_display_size(
                                    nat_w,
                                    nat_h,
                                    run.width.min(width),
                                    avail_h.min(IMAGE_MAX_HEIGHT),
                                );
                                let img_bounds = Bounds::new(
                                    point(
                                        content_left + px(run_x),
                                        bounds.top() + px(line_top + IMAGE_MARGIN_Y),
                                    ),
                                    size(px(disp_w), px(disp_h)),
                                );
                                let border = quad(
                                    img_bounds,
                                    px(IMAGE_CORNER_RADIUS),
                                    Hsla::transparent_black(),
                                    px(1.0),
                                    theme.border,
                                    BorderStyle::Solid,
                                );
                                painted_images.push(PaintedImage {
                                    bounds: img_bounds,
                                    corner_radii: Corners::all(px(IMAGE_CORNER_RADIUS)),
                                    image,
                                    border,
                                });
                            }
                            other => {
                                let msg = image_placeholder_label(&other);
                                let label = shaper.shape_code_label(&msg);
                                let card_h = (line.height - IMAGE_MARGIN_Y * 2.0).max(28.0);
                                let card_w = run.width.min(width).max(160.0);
                                let card_bounds = Bounds::new(
                                    point(
                                        content_left + px(run_x),
                                        bounds.top() + px(line_top + IMAGE_MARGIN_Y),
                                    ),
                                    size(px(card_w), px(card_h)),
                                );
                                let background = quad(
                                    card_bounds,
                                    px(IMAGE_CORNER_RADIUS),
                                    theme.surface_2,
                                    px(1.0),
                                    theme.border,
                                    BorderStyle::Solid,
                                );
                                inline_boxes.push(PaintedInlineBox {
                                    background,
                                    label_origin: point(
                                        content_left + px(run_x + 12.0),
                                        bounds.top() + px(line_top + IMAGE_MARGIN_Y),
                                    ),
                                    label_height: px(card_h),
                                    label,
                                });
                            }
                        }
                    }
                    RunKind::InlineBox(box_kind) => {
                        let label = shaper.shape_box_label(box_kind);
                        let is_frontmatter = matches!(box_kind, BoxKind::Frontmatter { .. });
                        let (bg, border, border_w, inset_x, inset_y) = match box_kind {
                            BoxKind::InlineMath { .. } | BoxKind::DisplayMath { .. } => {
                                (theme.accent_soft, theme.accent, px(1.0), 0.0_f32, 2.0_f32)
                            }
                            BoxKind::Frontmatter { .. } => (
                                Hsla::transparent_black(),
                                Hsla::transparent_black(),
                                px(0.0),
                                0.0_f32,
                                2.0_f32,
                            ),
                            BoxKind::Checkbox { .. }
                            | BoxKind::TaskPill { .. }
                            | BoxKind::Image { .. } => {
                                (theme.surface, theme.pill_border, px(1.0), 0.0_f32, 2.0_f32)
                            }
                        };
                        let box_w = (run.width - inset_x * 2.0).max(16.0);
                        let box_h = (line.height - inset_y * 2.0).max(16.0);
                        let box_x = run_x + inset_x;
                        let box_bounds = Bounds::new(
                            point(
                                content_left + px(box_x),
                                bounds.top() + px(line_top + inset_y),
                            ),
                            size(px(box_w), px(box_h)),
                        );
                        let background = quad(
                            box_bounds,
                            px(5.0),
                            bg,
                            border_w,
                            border,
                            BorderStyle::Solid,
                        );
                        let label_x = if is_frontmatter {
                            box_x
                        } else {
                            box_x + ((box_w - pixels_to_f32(label.width)) * 0.5).max(2.0)
                        };
                        inline_boxes.push(PaintedInlineBox {
                            background,
                            label_origin: point(
                                content_left + px(label_x),
                                bounds.top() + px(line_top),
                            ),
                            label_height: px(line.height),
                            label,
                        });
                    }
                }
            }

            if text_runs.len() > line_runs_start + 1 {
                let target_baseline = text_runs[line_runs_start..]
                    .iter()
                    .map(|r| run_baseline_offset(&r.shaped, line.height))
                    .fold(0.0_f32, f32::max);
                for painted in &mut text_runs[line_runs_start..] {
                    let dy = target_baseline - run_baseline_offset(&painted.shaped, line.height);
                    painted.origin.y += px(dy);
                }
            }
        }

        let caret_visible = view.blink.visible(now);
        let caret_quad = (caret_visible
            && cursor_line_top + head_line.height >= 0.0
            && cursor_line_top <= height)
            .then(|| {
                let caret_x = layout.x_of(head) - head_hang;
                let caret_width = match state.caret_shape() {
                    CaretShape::Bar => 2.0_f32,
                    CaretShape::Block | CaretShape::Underline => {
                        let next_off = content
                            .next_grapheme_boundary(head)
                            .ok()
                            .flatten()
                            .unwrap_or(head);
                        let next_x = if next_off > head && next_off <= head_line.range.end {
                            layout.x_of(next_off) - head_hang
                        } else {
                            caret_x + 9.0
                        };
                        (next_x - caret_x).max(8.0)
                    }
                };
                let (caret_top, caret_height, color) = match state.caret_shape() {
                    CaretShape::Bar => (
                        cursor_line_top + 2.0,
                        (head_line.height - 4.0).max(14.0),
                        theme.caret,
                    ),
                    CaretShape::Block => (
                        cursor_line_top + 2.0,
                        (head_line.height - 4.0).max(14.0),
                        theme.caret.alpha(0.35),
                    ),
                    CaretShape::Underline => (
                        cursor_line_top + (head_line.height - 4.0).max(2.0),
                        2.0_f32,
                        theme.caret,
                    ),
                };
                fill(
                    Bounds::new(
                        point(content_left + px(caret_x), bounds.top() + px(caret_top)),
                        size(px(caret_width), px(caret_height)),
                    ),
                    color,
                )
            });

        EditorPrepaintState {
            layout: Some(layout),
            layout_key,
            block_decorations,
            cursor_line_quad,
            selection_quads,
            text_runs,
            inline_boxes,
            painted_images,
            math_quads,
            math_paths,
            math_glyphs,
            checkbox_quads,
            checkbox_paths,
            pill_icon_quads,
            pill_icon_paths,
            strike_quads,
            caret_quad,
        }
    }

    fn paint(
        &mut self,
        _id: Option<&GlobalElementId>,
        _inspector_id: Option<&gpui::InspectorElementId>,
        bounds: Bounds<Pixels>,
        _request_layout: &mut Self::RequestLayoutState,
        prepaint: &mut Self::PrepaintState,
        window: &mut Window,
        cx: &mut App,
    ) {
        let focus_handle = self.editor.read(cx).focus_handle.clone();
        window.handle_input(
            &focus_handle,
            ElementInputHandler::new(bounds, self.editor.clone()),
            cx,
        );

        for decoration in prepaint.block_decorations.drain(..) {
            window.paint_quad(decoration);
        }

        if let Some(cursor_line) = prepaint.cursor_line_quad.take() {
            window.paint_quad(cursor_line);
        }

        for selection in prepaint.selection_quads.drain(..) {
            window.paint_quad(selection);
        }

        for item in prepaint.inline_boxes.drain(..) {
            window.paint_quad(item.background);
            let _ = item
                .label
                .paint(item.label_origin, item.label_height, window, cx);
        }

        for img in prepaint.painted_images.drain(..) {
            let _ = window.paint_image(img.bounds, img.corner_radii, img.image, 0, false);
            window.paint_quad(img.border);
        }

        for mq in prepaint.math_quads.drain(..) {
            window.paint_quad(mq);
        }

        for mp in prepaint.math_paths.drain(..) {
            window.paint_path(mp.path, mp.color);
        }

        for mg in prepaint.math_glyphs.drain(..) {
            let _ = mg.shaped.paint(mg.origin, mg.line_height, window, cx);
        }

        for icon_quad in prepaint.pill_icon_quads.drain(..) {
            window.paint_quad(icon_quad);
        }

        for icon_path in prepaint.pill_icon_paths.drain(..) {
            window.paint_path(icon_path.path, icon_path.color);
        }

        for checkbox_quad in prepaint.checkbox_quads.drain(..) {
            window.paint_quad(checkbox_quad);
        }

        for checkbox_path in prepaint.checkbox_paths.drain(..) {
            window.paint_path(checkbox_path.path, checkbox_path.color);
        }

        for run in prepaint.text_runs.drain(..) {
            let _ = run.shaped.paint(run.origin, run.line_height, window, cx);
        }

        for strike in prepaint.strike_quads.drain(..) {
            window.paint_quad(strike);
        }

        if focus_handle.is_focused(window)
            && let Some(caret) = prepaint.caret_quad.take()
        {
            window.paint_quad(caret);
        }

        let layout = prepaint.layout.take();
        let layout_key = prepaint.layout_key;
        self.editor.update(cx, |view, cx| {
            view.layout_key = layout.is_some().then_some(layout_key);
            view.last_layout = layout;
            view.last_bounds = Some(bounds);
            let pending = view.image_cache.take_pending();
            if !pending.is_empty() {
                view.schedule_image_loads(pending, cx);
            }
        });
    }
}

impl EditorView {
    fn canvas_offset_in_root(&self) -> (f32, f32, f32, f32) {
        match (self.last_bounds.as_ref(), self.last_root_bounds.as_ref()) {
            (Some(bounds), Some(root_bounds)) => (
                pixels_to_f32(bounds.left() - root_bounds.left()),
                pixels_to_f32(bounds.top() - root_bounds.top()),
                pixels_to_f32(root_bounds.size.width),
                pixels_to_f32(root_bounds.size.height),
            ),
            (Some(bounds), None) => (
                EDITOR_PADDING_X - CODE_BLOCK_PAD_X,
                28.0,
                pixels_to_f32(bounds.size.width) + (EDITOR_PADDING_X - CODE_BLOCK_PAD_X) * 2.0,
                pixels_to_f32(bounds.size.height) + 56.0,
            ),
            _ => (EDITOR_PADDING_X - CODE_BLOCK_PAD_X, 28.0, 800.0, 600.0),
        }
    }

    fn render_inline_popover(&self, cx: &mut Context<Self>) -> Option<gpui::AnyElement> {
        let popover = self.inline_popover.as_ref()?;
        let theme = &self.theme;
        let caret = self.note.text().cursor_offset();
        let (canvas_x, canvas_y, root_w, root_h) = self.canvas_offset_in_root();
        let (anchor_x, anchor_y_below, anchor_y_above, viewport_h) = match self.last_layout.as_ref()
        {
            Some(layout) => {
                let line = layout.visual_line_layout_at(caret);
                let scroll_y = self.note.text().scroll_y();
                let x = layout.x_of(caret) - heading_hang_offset(line) + self.content_left_offset();
                let top = line.y - scroll_y;
                let bottom = top + line.height;
                (
                    canvas_x + x.max(0.0),
                    canvas_y + bottom + 6.0,
                    (canvas_y + top - 6.0).max(8.0),
                    root_h,
                )
            }
            None => (canvas_x + 8.0, canvas_y + 36.0, 24.0, root_h),
        };

        match popover {
            InlinePopover::Link(picker) => {
                let items = picker.items();
                let visible_count = items.len().clamp(1, LINK_PICKER_MAX_ROWS);
                let est_h = (visible_count as f32) * LINK_PICKER_ROW_H + 38.0;
                let place_above = anchor_y_below + est_h > viewport_h - 8.0
                    && anchor_y_above > (viewport_h - anchor_y_below);
                let avail_h = if place_above {
                    (anchor_y_above - 8.0).max(160.0)
                } else {
                    (viewport_h - anchor_y_below - 8.0).max(160.0)
                };

                let mut list = div().flex().flex_col().py(px(4.0));
                if items.is_empty() {
                    list = list.child(
                        div()
                            .flex()
                            .items_center()
                            .h(px(LINK_PICKER_ROW_H))
                            .px(px(10.0))
                            .text_size(px(12.5))
                            .text_color(theme.text_muted)
                            .child("No matching notes"),
                    );
                } else {
                    let selected = picker.selected_index();
                    let start = selected
                        .saturating_sub(LINK_PICKER_MAX_ROWS / 2)
                        .min(items.len().saturating_sub(LINK_PICKER_MAX_ROWS));
                    let end = (start + LINK_PICKER_MAX_ROWS).min(items.len());
                    for (idx, item) in items[start..end].iter().enumerate() {
                        let abs_idx = start + idx;
                        let is_selected = abs_idx == selected;
                        let hover_bg = theme.hover;
                        let row = match item {
                            LinkPickerItem::Note(m) => div()
                                .id(("inline-link-row", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(LINK_PICKER_ROW_H))
                                .px(px(10.0))
                                .mx(px(4.0))
                                .rounded(px(5.0))
                                .gap(px(8.0))
                                .cursor_pointer()
                                .when(is_selected, |el| el.bg(theme.accent_soft))
                                .when(!is_selected, |el| el.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .flex()
                                        .flex_row()
                                        .items_center()
                                        .gap(px(6.0))
                                        .min_w_0()
                                        .flex_1()
                                        .child(Icon::FileText.render(
                                            13.0,
                                            if is_selected {
                                                theme.accent
                                            } else {
                                                theme.text_muted
                                            },
                                        ))
                                        .child(
                                            div()
                                                .flex_1()
                                                .min_w_0()
                                                .overflow_hidden()
                                                .whitespace_nowrap()
                                                .text_size(px(13.0))
                                                .child(render_fuzzy_highlighted(
                                                    &m.entry.title,
                                                    &m.indices,
                                                    theme,
                                                )),
                                        ),
                                )
                                .when(!m.entry.folder.is_empty(), |el| {
                                    el.child(
                                        div()
                                            .flex_none()
                                            .text_size(px(11.5))
                                            .text_color(theme.text_muted)
                                            .child(SharedString::from(m.entry.folder.clone())),
                                    )
                                }),
                            LinkPickerItem::Create {
                                raw_title,
                                rel_path,
                            } => div()
                                .id(("inline-link-create", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .justify_between()
                                .h(px(LINK_PICKER_ROW_H))
                                .px(px(10.0))
                                .mx(px(4.0))
                                .rounded(px(5.0))
                                .gap(px(8.0))
                                .cursor_pointer()
                                .when(is_selected, |el| el.bg(theme.accent_soft))
                                .when(!is_selected, |el| el.hover(move |s| s.bg(hover_bg)))
                                .child(
                                    div()
                                        .text_size(px(13.0))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.accent)
                                        .child(SharedString::from(format!(
                                            "Create note \"{raw_title}\""
                                        ))),
                                )
                                .child(
                                    div()
                                        .text_size(px(11.5))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(
                                            rel_path.to_string_lossy().into_owned(),
                                        )),
                                ),
                            LinkPickerItem::Url(url) => div()
                                .id(("inline-link-url", abs_idx))
                                .flex()
                                .flex_row()
                                .items_center()
                                .h(px(LINK_PICKER_ROW_H))
                                .px(px(10.0))
                                .mx(px(4.0))
                                .rounded(px(5.0))
                                .gap(px(6.0))
                                .cursor_pointer()
                                .when(is_selected, |el| el.bg(theme.accent_soft))
                                .when(!is_selected, |el| el.hover(move |s| s.bg(hover_bg)))
                                .child(Icon::Link.render(13.0, theme.accent))
                                .child(
                                    div()
                                        .text_size(px(13.0))
                                        .text_color(theme.accent)
                                        .child(SharedString::from(format!("Link to {url}"))),
                                ),
                        };
                        list = list.child(row.on_click(cx.listener(move |this, _, _, cx| {
                            cx.stop_propagation();
                            if let Some(InlinePopover::Link(p)) = this.inline_popover.as_mut() {
                                p.select(abs_idx);
                            }
                            this.confirm_inline_popover(cx);
                        })));
                    }
                }

                Some(
                    div()
                        .id("inline-link-popover")
                        .absolute()
                        .left(px(
                            anchor_x.clamp(8.0, (root_w - LINK_PICKER_W - 8.0).max(8.0))
                        ))
                        .when(place_above, |el| {
                            el.bottom(px((viewport_h - anchor_y_above).max(8.0)))
                        })
                        .when(!place_above, |el| el.top(px(anchor_y_below)))
                        .w(px(LINK_PICKER_W))
                        .max_h(px(avail_h))
                        .bg(theme.surface)
                        .rounded(px(10.0))
                        .shadow(theme.popover_shadows())
                        .overflow_hidden()
                        .font_family(theme.ui_font_family)
                        .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                        .on_scroll_wheel(cx.listener(Self::on_link_popover_scroll_wheel))
                        .child(list)
                        .child(render_keybind_footer_compact(
                            &[("\u{21A9}", "insert"), ("Esc", "keep text")],
                            None,
                            theme,
                        ))
                        .into_any_element(),
                )
            }
            InlinePopover::Date(date_pop) => {
                let suggestions = date_pop.suggestions();
                let base_h = if date_pop.is_inline() { 340.0 } else { 384.0 };
                let est_h = if suggestions.is_empty() {
                    base_h
                } else {
                    base_h + 52.0
                };
                let place_above = anchor_y_below + est_h > viewport_h - 8.0
                    && anchor_y_above > (viewport_h - anchor_y_below);
                let avail_h = if place_above {
                    (anchor_y_above - 8.0).max(160.0)
                } else {
                    (viewport_h - anchor_y_below - 8.0).max(160.0)
                };
                let effective = date_pop.effective_kind();
                let hover_bg = theme.hover;
                let mut kind_tabs = div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(2.0))
                    .p(px(3.0))
                    .rounded(px(6.0))
                    .bg(theme.surface_2);
                for (tab_idx, kind) in [
                    DatePopoverKind::Scheduled,
                    DatePopoverKind::Due,
                    DatePopoverKind::Repeat,
                ]
                .into_iter()
                .enumerate()
                {
                    let active = kind == effective;
                    let icon = match kind {
                        DatePopoverKind::Scheduled => Icon::Calendar,
                        DatePopoverKind::Due => Icon::Flag,
                        DatePopoverKind::Repeat => Icon::Repeat,
                    };
                    let icon_color = if active { theme.text } else { theme.text_muted };
                    kind_tabs = kind_tabs.child(
                        div()
                            .id(("date-kind-tab", tab_idx))
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(4.0))
                            .px(px(8.0))
                            .py(px(3.0))
                            .rounded(px(5.0))
                            .text_size(px(11.5))
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .when(active, |el| {
                                el.bg(theme.surface)
                                    .border_1()
                                    .border_color(theme.border)
                                    .text_color(theme.text)
                            })
                            .when(!active, |el| {
                                el.text_color(theme.text_muted)
                                    .hover(move |s| s.bg(hover_bg))
                            })
                            .child(icon.render(12.0, icon_color))
                            .child(kind.label())
                            .on_click(cx.listener(move |this, _, _, cx| {
                                cx.stop_propagation();
                                if let Some(InlinePopover::Date(p)) = this.inline_popover.as_mut() {
                                    p.set_kind(kind);
                                }
                                cx.notify();
                            })),
                    );
                }

                let preview = date_pop.preview();
                let preview_block = match preview {
                    DatePopoverPreview::Empty => div()
                        .flex()
                        .flex_col()
                        .gap(px(2.0))
                        .px(px(12.0))
                        .py(px(6.0))
                        .child(
                            div()
                                .text_size(px(12.5))
                                .font_weight(FontWeight::MEDIUM)
                                .text_color(theme.text_secondary)
                                .child("Type a date (tomorrow, +3d, every 2w)"),
                        )
                        .child(
                            div()
                                .text_size(px(11.0))
                                .text_color(theme.text_muted)
                                .child("or pick a day below"),
                        ),
                    DatePopoverPreview::Valid {
                        header,
                        canonical_token,
                    } => div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .justify_between()
                        .px(px(12.0))
                        .py(px(6.0))
                        .child(
                            div()
                                .text_size(px(13.5))
                                .font_weight(FontWeight::SEMIBOLD)
                                .text_color(theme.text)
                                .child(SharedString::from(header)),
                        )
                        .child(
                            div()
                                .font_family(theme.mono_font_family)
                                .text_size(px(11.5))
                                .text_color(theme.accent)
                                .child(SharedString::from(canonical_token)),
                        ),
                    DatePopoverPreview::Invalid { message } => {
                        let mut block = div()
                            .flex()
                            .flex_col()
                            .gap(px(4.0))
                            .px(px(12.0))
                            .py(px(6.0))
                            .child(
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .gap(px(6.0))
                                    .child(
                                        div()
                                            .text_size(px(13.0))
                                            .font_weight(FontWeight::SEMIBOLD)
                                            .text_color(theme.text)
                                            .child("Not a date yet"),
                                    )
                                    .child(
                                        div()
                                            .text_size(px(11.5))
                                            .text_color(theme.text_muted)
                                            .child(SharedString::from(message)),
                                    ),
                            )
                            .child(
                                div()
                                    .text_size(px(11.0))
                                    .text_color(theme.text_muted)
                                    .child("\u{21A9} does nothing until it parses"),
                            );
                        if !suggestions.is_empty() {
                            let mut pills =
                                div().flex().flex_row().flex_wrap().gap(px(5.0)).pt(px(2.0));
                            for (s_idx, (label, date)) in suggestions.iter().enumerate() {
                                let picked_date = *date;
                                pills = pills.child(
                                    div()
                                        .id(("date-suggestion", s_idx))
                                        .px(px(8.0))
                                        .py(px(3.0))
                                        .rounded(px(5.0))
                                        .bg(theme.surface)
                                        .border_1()
                                        .border_color(theme.border_strong)
                                        .text_size(px(11.5))
                                        .font_weight(FontWeight::MEDIUM)
                                        .text_color(theme.text)
                                        .cursor_pointer()
                                        .hover(move |s| s.bg(hover_bg))
                                        .child(SharedString::from(label.clone()))
                                        .on_click(cx.listener(move |this, _, _, cx| {
                                            cx.stop_propagation();
                                            if let Some(InlinePopover::Date(p)) =
                                                this.inline_popover.as_mut()
                                            {
                                                p.select_date(picked_date);
                                            }
                                            this.confirm_inline_popover(cx);
                                        })),
                                );
                            }
                            block = block
                                .child(
                                    div()
                                        .pt(px(4.0))
                                        .text_size(px(11.0))
                                        .text_color(theme.text_muted)
                                        .child("Did you mean"),
                                )
                                .child(pills);
                        }
                        block
                    }
                };

                let today = date_pop.today();
                let selected_date = date_pop.selected_date();
                let month_label = date_pop.calendar_month_label();
                let cells = date_pop.calendar_cells();

                let cal_header = div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .justify_between()
                    .px(px(12.0))
                    .pt(px(8.0))
                    .pb(px(4.0))
                    .child(
                        div()
                            .text_size(px(12.5))
                            .font_weight(FontWeight::SEMIBOLD)
                            .text_color(theme.text)
                            .child(SharedString::from(month_label)),
                    )
                    .child(
                        div()
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(4.0))
                            .child(
                                div()
                                    .id("date-cal-prev")
                                    .px(px(5.0))
                                    .py(px(1.0))
                                    .rounded(px(4.0))
                                    .text_size(px(11.5))
                                    .text_color(theme.text_muted)
                                    .cursor_pointer()
                                    .hover(move |s| s.bg(hover_bg))
                                    .tooltip(a11y_tooltip(
                                        "Previous month (\u{2325}\u{2190})",
                                        theme.clone(),
                                    ))
                                    .child("\u{2039}")
                                    .on_click(cx.listener(|this, _, _, cx| {
                                        cx.stop_propagation();
                                        if let Some(InlinePopover::Date(p)) =
                                            this.inline_popover.as_mut()
                                        {
                                            p.prev_month();
                                        }
                                        cx.notify();
                                    })),
                            )
                            .child(
                                div()
                                    .id("date-cal-next")
                                    .px(px(5.0))
                                    .py(px(1.0))
                                    .rounded(px(4.0))
                                    .text_size(px(11.5))
                                    .text_color(theme.text_muted)
                                    .cursor_pointer()
                                    .hover(move |s| s.bg(hover_bg))
                                    .tooltip(a11y_tooltip(
                                        "Next month (\u{2325}\u{2192})",
                                        theme.clone(),
                                    ))
                                    .child("\u{203A}")
                                    .on_click(cx.listener(|this, _, _, cx| {
                                        cx.stop_propagation();
                                        if let Some(InlinePopover::Date(p)) =
                                            this.inline_popover.as_mut()
                                        {
                                            p.next_month();
                                        }
                                        cx.notify();
                                    })),
                            ),
                    );

                let mut weekday_row = div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .px(px(10.0))
                    .py(px(2.0));
                for wd in ["M", "T", "W", "T", "F", "S", "S"] {
                    weekday_row = weekday_row.child(
                        div()
                            .flex_1()
                            .flex()
                            .items_center()
                            .justify_center()
                            .h(px(20.0))
                            .text_size(px(10.5))
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(theme.text_muted)
                            .child(wd),
                    );
                }

                let mut grid = div()
                    .flex()
                    .flex_col()
                    .px(px(10.0))
                    .pb(px(8.0))
                    .gap(px(2.0));
                for (week_idx, week) in cells.chunks(7).enumerate() {
                    let mut week_row = div().flex().flex_row().items_center();
                    for (day_col, cell) in week.iter().enumerate() {
                        let cell_id = week_idx * 7 + day_col;
                        if let Some(date) = cell {
                            let picked = *date;
                            let is_today = picked == today;
                            let is_selected = selected_date == Some(picked);
                            week_row = week_row.child(
                                div().flex_1().flex().items_center().justify_center().child(
                                    div()
                                        .id(("date-cal-day", cell_id))
                                        .w(px(26.0))
                                        .h(px(26.0))
                                        .flex()
                                        .items_center()
                                        .justify_center()
                                        .rounded_full()
                                        .text_size(px(12.0))
                                        .cursor_pointer()
                                        .when(is_selected, |el| {
                                            el.bg(theme.accent)
                                                .text_color(theme.accent_ink)
                                                .font_weight(FontWeight::SEMIBOLD)
                                        })
                                        .when(!is_selected && is_today, |el| {
                                            el.border_1()
                                                .border_color(theme.accent_line)
                                                .text_color(theme.accent)
                                                .font_weight(FontWeight::MEDIUM)
                                                .hover(move |s| s.bg(hover_bg))
                                        })
                                        .when(!is_selected && !is_today, |el| {
                                            el.text_color(theme.text).hover(move |s| s.bg(hover_bg))
                                        })
                                        .child(SharedString::from(picked.day().to_string()))
                                        .on_click(cx.listener(move |this, _, _, cx| {
                                            cx.stop_propagation();
                                            if let Some(InlinePopover::Date(p)) =
                                                this.inline_popover.as_mut()
                                            {
                                                p.select_date(picked);
                                            }
                                            this.confirm_inline_popover(cx);
                                        })),
                                ),
                            );
                        } else {
                            week_row = week_row.child(div().flex_1().h(px(26.0)));
                        }
                    }
                    grid = grid.child(week_row);
                }

                let footer_hints: &[(&str, &str)] = if date_pop.is_inline() {
                    &[
                        ("\u{21A9}", "add"),
                        ("\u{21E5}", "kind"),
                        ("\u{2325}\u{2190}\u{2192}", "month"),
                        ("Esc", "keep"),
                    ]
                } else {
                    &[
                        ("\u{21A9}", "set"),
                        ("\u{21E5}", "kind"),
                        ("\u{2325}\u{2190}\u{2192}", "month"),
                        ("Esc", "leave"),
                    ]
                };

                Some(
                    div()
                        .id("inline-date-popover")
                        .absolute()
                        .left(px(
                            anchor_x.clamp(8.0, (root_w - DATE_POPOVER_W - 8.0).max(8.0))
                        ))
                        .when(place_above, |el| {
                            el.bottom(px((viewport_h - anchor_y_above).max(8.0)))
                        })
                        .when(!place_above, |el| el.top(px(anchor_y_below)))
                        .w(px(DATE_POPOVER_W))
                        .max_h(px(avail_h))
                        .bg(theme.surface)
                        .rounded(px(10.0))
                        .shadow(theme.popover_shadows())
                        .overflow_hidden()
                        .font_family(theme.ui_font_family)
                        .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                        .child(div().px(px(10.0)).pt(px(10.0)).pb(px(6.0)).child(kind_tabs))
                        .when(!date_pop.is_inline(), |el| {
                            let input = date_pop.input();
                            let input_text = input.text();
                            let caret_color = theme.caret;
                            let caret_bar = move || div().w(px(1.5)).h(px(15.0)).bg(caret_color);
                            let content_el = if input_text.is_empty() {
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .child(caret_bar())
                                    .child(
                                        div()
                                            .pl(px(2.0))
                                            .text_color(theme.text_muted)
                                            .child("tomorrow, +3d, every 2w\u{2026}"),
                                    )
                            } else if input.has_selection() {
                                let sel = input.selection();
                                let before = input_text[..sel.start].to_owned();
                                let selected = input_text[sel.start..sel.end].to_owned();
                                let after = input_text[sel.end..].to_owned();
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .text_color(theme.text)
                                    .when(!before.is_empty(), |row| {
                                        row.child(SharedString::from(before))
                                    })
                                    .child(
                                        div()
                                            .rounded(px(2.0))
                                            .bg(theme.accent_soft)
                                            .text_color(theme.text)
                                            .child(SharedString::from(selected)),
                                    )
                                    .when(!after.is_empty(), |row| {
                                        row.child(SharedString::from(after))
                                    })
                            } else {
                                let before = input.before_cursor().to_owned();
                                let after = input.after_cursor().to_owned();
                                div()
                                    .flex()
                                    .flex_row()
                                    .items_center()
                                    .text_color(theme.text)
                                    .when(!before.is_empty(), |row| {
                                        row.child(SharedString::from(before))
                                    })
                                    .child(caret_bar())
                                    .when(!after.is_empty(), |row| {
                                        row.child(SharedString::from(after))
                                    })
                            };
                            el.child(
                                div().px(px(12.0)).pb(px(6.0)).child(
                                    div()
                                        .px(px(10.0))
                                        .py(px(6.0))
                                        .rounded(px(6.0))
                                        .bg(theme.bg)
                                        .border_1()
                                        .border_color(theme.accent_line)
                                        .font_family(theme.mono_font_family)
                                        .text_size(px(13.0))
                                        .child(content_el),
                                ),
                            )
                        })
                        .child(preview_block)
                        .child(cal_header)
                        .child(weekday_row)
                        .child(grid)
                        .child(render_keybind_footer_compact(footer_hints, None, theme))
                        .into_any_element(),
                )
            }
        }
    }

    fn render_inline_math_chip(&self) -> Option<gpui::AnyElement> {
        let note = self.note.text();
        let content = note.content()?;
        let caret = note.cursor_offset();
        let doc = note.document();
        let mut active_tex: Option<String> = None;
        for block in doc.blocks() {
            let block_span = block.span();
            if caret < block_span.start || caret > block_span.end {
                continue;
            }
            for node in block.nodes() {
                for inline in &node.inlines {
                    if let Inline::Math {
                        span,
                        content: math_content,
                        display: false,
                    } = inline
                        && span.start <= caret
                        && caret <= span.end
                        && let Ok(raw) =
                            content.slice(math_content.span.start..math_content.span.end)
                    {
                        let trimmed = raw.trim();
                        if !trimmed.is_empty() {
                            active_tex = Some(trimmed.to_owned());
                            break;
                        }
                    }
                }
                if active_tex.is_some() {
                    break;
                }
            }
            if active_tex.is_some() {
                break;
            }
        }
        let tex = active_tex?;
        let theme = self.theme.clone();
        let font_size = theme.body_font_size * 1.02;
        let rendered = self
            .math_cache
            .render(&tex, false, font_size, theme.text)
            .ok()?;
        let chip_w = rendered.width.max(18.0);
        let chip_h = rendered.height.max(18.0);
        let outer_w = chip_w + 20.0;
        let outer_h = chip_h + 12.0;
        let (canvas_x, canvas_y, root_w, root_h) = self.canvas_offset_in_root();
        let (chip_x, chip_y) = match self.last_layout.as_ref() {
            Some(layout) => {
                let line = layout.visual_line_layout_at(caret);
                let scroll_y = note.scroll_y();
                let x = layout.x_of(caret) - heading_hang_offset(line) + self.content_left_offset();
                let anchor_x = canvas_x + x.max(0.0);
                let y_below = canvas_y + (line.y - scroll_y) + line.height + 6.0;
                let y_above = canvas_y + (line.y - scroll_y) - outer_h - 6.0;
                let clamped_x = anchor_x.clamp(8.0, (root_w - outer_w - 8.0).max(8.0));
                let clamped_y = if y_below + outer_h > root_h - 8.0 && y_above >= 8.0 {
                    y_above
                } else {
                    y_below.clamp(8.0, (root_h - outer_h - 8.0).max(8.0))
                };
                (clamped_x, clamped_y)
            }
            None => (canvas_x + 8.0, canvas_y + 36.0),
        };
        let rendered_for_paint = rendered.clone();
        let paint_theme = theme.clone();
        let math_cache = self.math_cache.clone();
        let line_cache = self.shaped_line_cache.clone();
        let today = self.today;
        let math_canvas = canvas(
            move |_, _, _| (),
            move |bounds, _, window, cx| {
                let shaper = GpuiTextShaper::with_caches(
                    window.text_system().clone(),
                    paint_theme.clone(),
                    today,
                    math_cache.clone(),
                    line_cache.clone(),
                );
                for prim in &rendered_for_paint.primitives {
                    match prim {
                        MathPrimitive::GlyphRun {
                            x,
                            y,
                            text,
                            font_size,
                            style,
                        } => {
                            let shaped =
                                shaper.shape_math_glyph(text, *font_size, *style, paint_theme.text);
                            let lh = (*font_size * 1.2).max(12.0);
                            let base = run_baseline_offset(&shaped, lh);
                            let _ = shaped.paint(
                                point(bounds.left() + px(*x), bounds.top() + px(*y - base)),
                                px(lh),
                                window,
                                cx,
                            );
                        }
                        MathPrimitive::Rule {
                            x,
                            y,
                            width,
                            height,
                        } => {
                            window.paint_quad(fill(
                                Bounds::new(
                                    point(bounds.left() + px(*x), bounds.top() + px(*y)),
                                    size(px(*width), px(*height)),
                                ),
                                paint_theme.text,
                            ));
                        }
                        MathPrimitive::StrokePath {
                            points,
                            stroke_width,
                        } => {
                            let mut builder = PathBuilder::stroke(px(*stroke_width));
                            let mut pts = points.iter().map(|&(px_x, px_y)| {
                                point(bounds.left() + px(px_x), bounds.top() + px(px_y))
                            });
                            if let Some(first) = pts.next() {
                                builder.move_to(first);
                                for pt in pts {
                                    builder.line_to(pt);
                                }
                                if let Ok(path) = builder.build() {
                                    window.paint_path(path, paint_theme.text);
                                }
                            }
                        }
                    }
                }
            },
        )
        .w(px(chip_w))
        .h(px(chip_h));

        Some(
            div()
                .id("inline-math-chip")
                .absolute()
                .left(px(chip_x))
                .top(px(chip_y))
                .px(px(10.0))
                .py(px(6.0))
                .rounded(px(8.0))
                .bg(theme.surface)
                .shadow(theme.popover_shadows())
                .child(math_canvas)
                .into_any_element(),
        )
    }
    fn render_conflict_banner_and_diff(&self, cx: &mut Context<Self>) -> gpui::AnyElement {
        let theme = &self.theme;
        let diff = self.note.text().conflict_diff();
        let expanded = self.conflict_diff_expanded;
        let toggle_label = if expanded { "Hide diff" } else { "Show diff" };

        let hover_bg = theme.hover;
        let banner = div()
            .id("conflict-banner")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap(px(12.0))
            .w_full()
            .min_h(px(BANNER_H))
            .px(px(16.0))
            .py(px(6.0))
            .bg(theme.warning_soft)
            .border_b_1()
            .border_color(theme.warning_line)
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .flex_1()
                    .text_color(theme.warning)
                    .child(Icon::AlertTriangle.render(14.0, theme.warning))
                    .child(CONFLICT_BANNER_TEXT),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .child(
                        div()
                            .id("conflict-toggle-diff")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .border_1()
                            .border_color(theme.warning_line)
                            .text_color(theme.warning)
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .child(toggle_label)
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.toggle_conflict_diff(cx);
                            })),
                    )
                    .child(
                        div()
                            .id("conflict-take-theirs")
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(6.0))
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .border_1()
                            .border_color(theme.warning_line)
                            .text_color(theme.text)
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .child("Take theirs")
                            .child(render_keycap("\u{2325}\u{2318}T", theme))
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.resolve_conflict_take_theirs(cx);
                            })),
                    )
                    .child(
                        div()
                            .id("conflict-keep-mine")
                            .flex()
                            .flex_row()
                            .items_center()
                            .gap(px(6.0))
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.accent)
                            .text_color(theme.accent_ink)
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
                            .child("Keep mine")
                            .child(render_keycap("\u{2325}\u{2318}K", theme))
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.resolve_conflict_keep_mine(cx);
                            })),
                    ),
            );

        let mut container = div().flex().flex_col().w_full().child(banner);

        if expanded && let Some(diff) = diff {
            let header = div()
                .flex()
                .flex_row()
                .items_center()
                .justify_between()
                .w_full()
                .px(px(16.0))
                .py(px(5.0))
                .bg(theme.surface_2)
                .border_b_1()
                .border_color(theme.border)
                .font_family(theme.ui_font_family)
                .text_size(px(11.5))
                .child(
                    div()
                        .text_color(theme.text_secondary)
                        .child("Disk \u{2192} Your buffer (Keep mine keeps + lines)"),
                )
                .child(
                    div()
                        .flex()
                        .flex_row()
                        .gap(px(8.0))
                        .font_family(theme.mono_font_family)
                        .child(
                            div()
                                .text_color(theme.diff_add_text)
                                .child(SharedString::from(format!("+{}", diff.added))),
                        )
                        .child(
                            div()
                                .text_color(theme.diff_del_text)
                                .child(SharedString::from(format!("\u{2212}{}", diff.deleted))),
                        ),
                );

            let mut rows = div()
                .id("conflict-diff-rows")
                .flex()
                .flex_col()
                .w_full()
                .max_h(px(260.0))
                .overflow_y_scroll()
                .bg(theme.surface)
                .border_b_1()
                .border_color(theme.border)
                .font_family(theme.mono_font_family)
                .text_size(px(12.0));

            for item in diff.items {
                match item {
                    DiffItem::Collapsed { count } => {
                        rows = rows.child(
                            div()
                                .w_full()
                                .px(px(16.0))
                                .py(px(3.0))
                                .bg(theme.surface_2)
                                .text_color(theme.text_muted)
                                .text_size(px(11.0))
                                .child(SharedString::from(format!(
                                    "\u{22EF} {count} unchanged lines"
                                ))),
                        );
                    }
                    DiffItem::Line(line) => {
                        let (row_bg, text_color, mark_bg, prefix) = match line.kind {
                            DiffLineKind::Context => {
                                (theme.surface, theme.text_secondary, theme.surface, " ")
                            }
                            DiffLineKind::Added => (
                                theme.diff_add_bg,
                                theme.diff_add_text,
                                theme.diff_add_mark,
                                "+",
                            ),
                            DiffLineKind::Deleted => (
                                theme.diff_del_bg,
                                theme.diff_del_text,
                                theme.diff_del_mark,
                                "\u{2212}",
                            ),
                        };
                        let old_no = line.disk_line.map(|n| n.to_string()).unwrap_or_default();
                        let new_no = line.buffer_line.map(|n| n.to_string()).unwrap_or_default();
                        let mut text_el = div()
                            .flex()
                            .flex_row()
                            .flex_wrap()
                            .flex_1()
                            .text_color(text_color);
                        for seg in line.segments {
                            if seg.emphasized {
                                text_el = text_el.child(
                                    div()
                                        .bg(mark_bg)
                                        .rounded(px(2.0))
                                        .child(SharedString::from(seg.text)),
                                );
                            } else {
                                text_el = text_el.child(SharedString::from(seg.text));
                            }
                        }
                        rows = rows.child(
                            div()
                                .flex()
                                .flex_row()
                                .items_center()
                                .gap(px(8.0))
                                .w_full()
                                .px(px(12.0))
                                .py(px(2.0))
                                .bg(row_bg)
                                .child(
                                    div()
                                        .w(px(32.0))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(old_no)),
                                )
                                .child(
                                    div()
                                        .w(px(32.0))
                                        .text_color(theme.text_muted)
                                        .child(SharedString::from(new_no)),
                                )
                                .child(div().w(px(12.0)).text_color(text_color).child(prefix))
                                .child(text_el),
                        );
                    }
                }
            }

            container = container.child(header).child(rows);
        }

        container.into_any_element()
    }

    fn render_deleted_banner(&self, cx: &mut Context<Self>) -> gpui::AnyElement {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        div()
            .id("deleted-on-disk-banner")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap(px(12.0))
            .w_full()
            .min_h(px(BANNER_H))
            .px(px(16.0))
            .py(px(6.0))
            .bg(theme.warning_soft)
            .border_b_1()
            .border_color(theme.warning_line)
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .text_color(theme.warning)
                    .child(Icon::AlertTriangle.render(14.0, theme.warning))
                    .child(DELETED_BANNER_TEXT),
            )
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .child(
                        div()
                            .id("deleted-save-recreate")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.accent)
                            .text_color(theme.accent_ink)
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
                            .child("Save to recreate")
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.save_to_recreate(cx);
                            })),
                    )
                    .child(
                        div()
                            .id("deleted-close-tab")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .border_1()
                            .border_color(theme.warning_line)
                            .text_color(theme.text)
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .hover(move |s| s.bg(hover_bg))
                            .child("Close")
                            .on_click(cx.listener(|_, _, _, cx| {
                                cx.stop_propagation();
                                cx.emit(EditorEvent::CloseRequested { force: true });
                            })),
                    ),
            )
            .into_any_element()
    }

    fn render_non_utf8_banner(
        &self,
        view: &NonUtf8View,
        cx: &mut Context<Self>,
    ) -> gpui::AnyElement {
        let theme = &self.theme;
        let hover_bg = theme.hover;
        let path = self.note.text().file_path().map(Path::to_path_buf);
        div()
            .id("non-utf8-banner")
            .flex()
            .flex_row()
            .items_center()
            .justify_between()
            .gap(px(12.0))
            .w_full()
            .min_h(px(BANNER_H))
            .px(px(16.0))
            .py(px(6.0))
            .bg(theme.surface_2)
            .border_b_1()
            .border_color(theme.border)
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .child(
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .gap(px(8.0))
                    .flex_1()
                    .text_color(theme.text_secondary)
                    .child(Icon::Lock.render(14.0, theme.text_secondary))
                    .child(SharedString::from(view.banner_text())),
            )
            .when_some(path, |el, target| {
                el.child(
                    div()
                        .id("non-utf8-reveal")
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
                        .child("Reveal in Finder")
                        .on_click(cx.listener(move |_, _, _, cx| {
                            cx.stop_propagation();
                            let _ = reveal_in_finder(&target);
                        })),
                )
            })
            .into_any_element()
    }

    fn render_non_utf8_viewer(&self, view: &NonUtf8View) -> gpui::AnyElement {
        let theme = &self.theme;
        let mut container = div()
            .id("non-utf8-viewer")
            .flex()
            .flex_col()
            .items_center()
            .flex_1()
            .w_full()
            .overflow_y_scroll()
            .px(px(EDITOR_PADDING_X))
            .py(px(28.0))
            .gap(px(4.0))
            .font_family(theme.mono_font_family)
            .text_size(px(13.5));

        for line in &view.lines {
            let mut row = div()
                .flex()
                .flex_row()
                .flex_wrap()
                .items_center()
                .gap(px(2.0))
                .w_full()
                .max_w(px(theme.max_measure))
                .child(
                    div()
                        .w(px(36.0))
                        .text_size(px(11.5))
                        .text_color(theme.text_muted)
                        .child(SharedString::from(line.line_number.to_string())),
                );
            for span in &line.spans {
                match span {
                    NonUtf8Span::Text(text) => {
                        row = row.child(
                            div()
                                .text_color(theme.text)
                                .child(SharedString::from(text.clone())),
                        );
                    }
                    NonUtf8Span::BadByte { byte, .. } => {
                        row = row.child(
                            div()
                                .px(px(4.0))
                                .py(px(1.0))
                                .rounded(px(BYTE_MARKER_RADIUS))
                                .bg(theme.warning_soft)
                                .border_1()
                                .border_color(theme.warning_line)
                                .font_family(theme.mono_font_family)
                                .text_size(px(10.5))
                                .text_color(theme.warning)
                                .child(SharedString::from(NonUtf8Span::hex_label(*byte))),
                        );
                    }
                }
            }
            container = container.child(row);
        }

        container.into_any_element()
    }

    fn render_find_bar(
        &self,
        is_read_only: bool,
        cx: &mut Context<Self>,
    ) -> Option<gpui::AnyElement> {
        let fb = self.find_bar.as_ref()?;
        let theme = &self.theme;
        let query_active = fb.active_field() == FindBarField::Query;
        let replace_active = fb.active_field() == FindBarField::Replacement;
        let replace_open = fb.is_replace_open();
        let case_sensitive = fb.is_case_sensitive();
        let count_label = fb.match_count_label();
        let no_matches = !fb.query().is_empty() && fb.matches().is_empty();
        let has_matches = !fb.matches().is_empty();

        let render_input = |input: &LineInput, placeholder: &'static str, active: bool| {
            let text = input.text();
            if text.is_empty() {
                div()
                    .flex()
                    .flex_row()
                    .items_center()
                    .child(
                        div()
                            .w(px(if active { 1.5 } else { 0.0 }))
                            .h(px(14.0))
                            .bg(theme.accent),
                    )
                    .child(div().text_color(theme.text_muted).child(placeholder))
            } else if active {
                let sel = input.selection();
                if !sel.is_empty() {
                    let before = text[..sel.start].to_owned();
                    let selected = text[sel.clone()].to_owned();
                    let after = text[sel.end..].to_owned();
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .child(before)
                        .child(div().bg(theme.selection).rounded(px(2.0)).child(selected))
                        .child(after)
                } else {
                    let before = input.before_cursor().to_owned();
                    let after = input.after_cursor().to_owned();
                    div()
                        .flex()
                        .flex_row()
                        .items_center()
                        .child(before)
                        .child(div().w(px(1.5)).h(px(14.0)).bg(theme.accent))
                        .child(after)
                }
            } else {
                div().child(text.to_owned())
            }
        };

        let find_row = div()
            .flex()
            .flex_row()
            .items_center()
            .gap(px(6.0))
            .child(
                div()
                    .id("find-bar-toggle-replace")
                    .w(px(20.0))
                    .h(px(26.0))
                    .rounded(px(5.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text_secondary)
                    .hover(|s| s.bg(theme.hover))
                    .tooltip(a11y_tooltip(
                        "Toggle Replace (\u{2325}\u{2318}F)",
                        theme.clone(),
                    ))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            if let Some(fb) = this.find_bar.as_mut() {
                                fb.toggle_replace_open();
                                cx.notify();
                            }
                        }),
                    )
                    .child(if replace_open { "\u{2304}" } else { "\u{203A}" }),
            )
            .child(
                div()
                    .id("find-bar-query-input")
                    .flex_1()
                    .min_w(px(160.0))
                    .h(px(26.0))
                    .px(px(8.0))
                    .rounded(px(5.0))
                    .bg(theme.bg)
                    .border_1()
                    .border_color(if query_active {
                        theme.accent
                    } else {
                        theme.border
                    })
                    .flex()
                    .items_center()
                    .overflow_hidden()
                    .whitespace_nowrap()
                    .text_size(px(12.5))
                    .text_color(theme.text)
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            if let Some(fb) = this.find_bar.as_mut() {
                                fb.set_active_field(FindBarField::Query);
                                cx.notify();
                            }
                        }),
                    )
                    .child(render_input(fb.query_input(), "Find", query_active)),
            )
            .when(!count_label.is_empty(), |row| {
                row.child(
                    div()
                        .id("find-bar-match-count")
                        .min_w(px(62.0))
                        .text_size(px(11.5))
                        .text_color(if no_matches {
                            theme.danger
                        } else {
                            theme.text_muted
                        })
                        .whitespace_nowrap()
                        .child(count_label),
                )
            })
            .child(
                div()
                    .id("find-bar-case-toggle")
                    .h(px(26.0))
                    .px(px(6.0))
                    .rounded(px(5.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .cursor(CursorStyle::PointingHand)
                    .text_size(px(11.5))
                    .font_weight(FontWeight::MEDIUM)
                    .bg(if case_sensitive {
                        theme.accent_soft
                    } else {
                        Hsla::transparent_black()
                    })
                    .border_1()
                    .border_color(if case_sensitive {
                        theme.accent_line
                    } else {
                        Hsla::transparent_black()
                    })
                    .text_color(if case_sensitive {
                        theme.accent
                    } else {
                        theme.text_secondary
                    })
                    .hover(|s| s.bg(theme.hover))
                    .tooltip(a11y_tooltip("Match Case", theme.clone()))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            if let Some(fb) = this.find_bar.as_mut() {
                                fb.toggle_case_sensitive();
                            }
                            let prefer = this.note.state().selection().head;
                            this.sync_find_bar_matches(prefer, true);
                            cx.notify();
                        }),
                    )
                    .child("Aa"),
            )
            .child(
                div()
                    .id("find-bar-prev")
                    .w(px(24.0))
                    .h(px(26.0))
                    .rounded(px(5.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(if has_matches {
                        theme.text_secondary
                    } else {
                        theme.faint
                    })
                    .hover(|s| s.bg(theme.hover))
                    .tooltip(a11y_tooltip(
                        "Previous Match (\u{21E7}\u{2318}G)",
                        theme.clone(),
                    ))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.find_prev(cx);
                        }),
                    )
                    .child("\u{2191}"),
            )
            .child(
                div()
                    .id("find-bar-next")
                    .w(px(24.0))
                    .h(px(26.0))
                    .rounded(px(5.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(if has_matches {
                        theme.text_secondary
                    } else {
                        theme.faint
                    })
                    .hover(|s| s.bg(theme.hover))
                    .tooltip(a11y_tooltip("Next Match (\u{2318}G)", theme.clone()))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.find_next(cx);
                        }),
                    )
                    .child("\u{2193}"),
            )
            .child(
                div()
                    .id("find-bar-close")
                    .w(px(24.0))
                    .h(px(26.0))
                    .rounded(px(5.0))
                    .flex()
                    .items_center()
                    .justify_center()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text_secondary)
                    .hover(|s| s.bg(theme.hover))
                    .tooltip(a11y_tooltip("Close Find (Esc)", theme.clone()))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, window, cx| {
                            cx.stop_propagation();
                            this.find_bar = None;
                            window.focus(&this.focus_handle);
                            cx.notify();
                        }),
                    )
                    .child("\u{00D7}"),
            );

        let mut panel = div()
            .id("editor-find-bar")
            .occlude()
            .absolute()
            .top(px(10.0))
            .right(px(16.0))
            .w(px(390.0))
            .p(px(8.0))
            .flex()
            .flex_col()
            .gap(px(6.0))
            .rounded(px(8.0))
            .bg(theme.surface)
            .border_1()
            .border_color(theme.border_strong)
            .shadow(theme.popover_shadows())
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|_, _, _, cx| {
                    cx.stop_propagation();
                }),
            )
            .child(find_row);

        if replace_open {
            let can_replace = has_matches && !is_read_only;
            let replace_row = div()
                .flex()
                .flex_row()
                .items_center()
                .gap(px(6.0))
                .pl(px(26.0))
                .child(
                    div()
                        .id("find-bar-replace-input")
                        .flex_1()
                        .min_w(px(160.0))
                        .h(px(26.0))
                        .px(px(8.0))
                        .rounded(px(5.0))
                        .bg(theme.bg)
                        .border_1()
                        .border_color(if replace_active {
                            theme.accent
                        } else {
                            theme.border
                        })
                        .flex()
                        .items_center()
                        .overflow_hidden()
                        .whitespace_nowrap()
                        .text_size(px(12.5))
                        .text_color(theme.text)
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                if let Some(fb) = this.find_bar.as_mut() {
                                    fb.set_active_field(FindBarField::Replacement);
                                    cx.notify();
                                }
                            }),
                        )
                        .child(render_input(
                            fb.replacement_input(),
                            "Replace",
                            replace_active,
                        )),
                )
                .child(
                    div()
                        .id("find-bar-replace-one")
                        .h(px(26.0))
                        .px(px(8.0))
                        .rounded(px(5.0))
                        .border_1()
                        .border_color(theme.border)
                        .flex()
                        .items_center()
                        .justify_center()
                        .cursor(if can_replace {
                            CursorStyle::PointingHand
                        } else {
                            CursorStyle::Arrow
                        })
                        .text_size(px(11.5))
                        .text_color(if can_replace { theme.text } else { theme.faint })
                        .when(can_replace, |el| el.hover(|s| s.bg(theme.hover)))
                        .tooltip(a11y_tooltip("Replace Match", theme.clone()))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.replace_current_match(cx);
                            }),
                        )
                        .child("Replace"),
                )
                .child(
                    div()
                        .id("find-bar-replace-all")
                        .h(px(26.0))
                        .px(px(8.0))
                        .rounded(px(5.0))
                        .border_1()
                        .border_color(theme.border)
                        .flex()
                        .items_center()
                        .justify_center()
                        .cursor(if can_replace {
                            CursorStyle::PointingHand
                        } else {
                            CursorStyle::Arrow
                        })
                        .text_size(px(11.5))
                        .text_color(if can_replace { theme.text } else { theme.faint })
                        .when(can_replace, |el| el.hover(|s| s.bg(theme.hover)))
                        .tooltip(a11y_tooltip("Replace All", theme.clone()))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.replace_all_matches(cx);
                            }),
                        )
                        .child("Replace All"),
                );
            panel = panel.child(replace_row);
        }

        Some(panel.into_any_element())
    }

    fn render_context_menu(
        &self,
        has_selection: bool,
        is_read_only: bool,
        cx: &mut Context<Self>,
    ) -> Option<gpui::AnyElement> {
        let menu = self.context_menu.as_ref()?.clone();
        let theme = &self.theme;
        let (_, _, root_w, root_h) = self.canvas_offset_in_root();
        let is_internal_link = menu
            .link
            .as_ref()
            .is_some_and(|l| matches!(l.destination, LinkDestination::Note(_)));

        let link_rows = match &menu.link {
            Some(_) if is_internal_link => 3,
            Some(_) => 2,
            None => 0,
        };
        let menu_w = 220.0;
        let menu_h = ((link_rows + 8) as f32) * 28.0 + if link_rows > 0 { 22.0 } else { 12.0 };
        let clamped_x = menu.x.clamp(8.0, (root_w - menu_w - 8.0).max(8.0));
        let clamped_y = menu.y.clamp(8.0, (root_h - menu_h - 8.0).max(8.0));

        let sep = || div().w_full().h(px(1.0)).my(px(4.0)).bg(theme.border);

        let mut items = div()
            .id("editor-context-menu")
            .occlude()
            .absolute()
            .left(px(clamped_x))
            .top(px(clamped_y))
            .w(px(menu_w))
            .py(px(4.0))
            .rounded(px(8.0))
            .bg(theme.surface)
            .border_1()
            .border_color(theme.border_strong)
            .shadow(theme.popover_shadows())
            .font_family(theme.ui_font_family)
            .text_size(px(12.5))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|_, _, _, cx| {
                    cx.stop_propagation();
                }),
            )
            .on_mouse_down(
                MouseButton::Right,
                cx.listener(|_, _, _, cx| {
                    cx.stop_propagation();
                }),
            );

        if let Some(link) = menu.link.clone() {
            let dest_open = link.destination.clone();
            items = items.child(
                div()
                    .id("ctx-open-link")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, _, _, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            cx.emit(EditorEvent::LinkClicked {
                                destination: dest_open.clone(),
                                split: false,
                            });
                            cx.notify();
                        }),
                    )
                    .child("Open Link"),
            );
            if is_internal_link {
                let dest_split = link.destination.clone();
                items = items.child(
                    div()
                        .id("ctx-open-link-split")
                        .h(px(28.0))
                        .px(px(12.0))
                        .flex()
                        .items_center()
                        .justify_between()
                        .cursor(CursorStyle::PointingHand)
                        .text_color(theme.text)
                        .hover(|s| s.bg(theme.hover))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(move |this, _, _, cx| {
                                cx.stop_propagation();
                                this.context_menu = None;
                                cx.emit(EditorEvent::LinkClicked {
                                    destination: dest_split.clone(),
                                    split: true,
                                });
                                cx.notify();
                            }),
                        )
                        .child("Open in Split"),
                );
            }
            let target_str = link.destination.display_target().to_owned();
            items = items.child(
                div()
                    .id("ctx-copy-link-target")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, _, _, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            cx.write_to_clipboard(ClipboardItem::new_string(target_str.clone()));
                            cx.notify();
                        }),
                    )
                    .child("Copy Link Target"),
            );
            items = items.child(sep());
        }

        let cut_enabled = has_selection && !is_read_only;
        let copy_enabled = has_selection;
        let paste_enabled = !is_read_only;

        items = items
            .child(
                div()
                    .id("ctx-cut")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(if cut_enabled {
                        CursorStyle::PointingHand
                    } else {
                        CursorStyle::Arrow
                    })
                    .text_color(if cut_enabled { theme.text } else { theme.faint })
                    .when(cut_enabled, |el| el.hover(|s| s.bg(theme.hover)))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            if cut_enabled {
                                this.on_cut(&Cut, window, cx);
                            } else {
                                cx.notify();
                            }
                        }),
                    )
                    .child("Cut")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}X"),
                    ),
            )
            .child(
                div()
                    .id("ctx-copy")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(if copy_enabled {
                        CursorStyle::PointingHand
                    } else {
                        CursorStyle::Arrow
                    })
                    .text_color(if copy_enabled {
                        theme.text
                    } else {
                        theme.faint
                    })
                    .when(copy_enabled, |el| el.hover(|s| s.bg(theme.hover)))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            if copy_enabled {
                                this.on_copy(&Copy, window, cx);
                            }
                            cx.notify();
                        }),
                    )
                    .child("Copy")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}C"),
                    ),
            )
            .child(
                div()
                    .id("ctx-paste")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(if paste_enabled {
                        CursorStyle::PointingHand
                    } else {
                        CursorStyle::Arrow
                    })
                    .text_color(if paste_enabled {
                        theme.text
                    } else {
                        theme.faint
                    })
                    .when(paste_enabled, |el| el.hover(|s| s.bg(theme.hover)))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            if paste_enabled {
                                this.on_paste(&Paste, window, cx);
                            } else {
                                cx.notify();
                            }
                        }),
                    )
                    .child("Paste")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}V"),
                    ),
            )
            .child(
                div()
                    .id("ctx-select-all")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, window, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            this.on_select_all(&SelectAll, window, cx);
                        }),
                    )
                    .child("Select All")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}A"),
                    ),
            )
            .child(sep())
            .child(
                div()
                    .id("ctx-bold")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            this.run_command("format.bold", cx);
                        }),
                    )
                    .child("Bold")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}B"),
                    ),
            )
            .child(
                div()
                    .id("ctx-italic")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            this.run_command("format.italic", cx);
                        }),
                    )
                    .child("Italic")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}I"),
                    ),
            )
            .child(
                div()
                    .id("ctx-insert-link")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            cx.emit(EditorEvent::Action(CommandAction::OpenLinkPicker));
                            cx.notify();
                        }),
                    )
                    .child("Insert Link")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}K"),
                    ),
            )
            .child(
                div()
                    .id("ctx-toggle-task")
                    .h(px(28.0))
                    .px(px(12.0))
                    .flex()
                    .items_center()
                    .justify_between()
                    .cursor(CursorStyle::PointingHand)
                    .text_color(theme.text)
                    .hover(|s| s.bg(theme.hover))
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(|this, _, _, cx| {
                            cx.stop_propagation();
                            this.context_menu = None;
                            this.run_command("task.toggle_line", cx);
                        }),
                    )
                    .child("Toggle Task")
                    .child(
                        div()
                            .text_color(theme.text_muted)
                            .text_size(px(11.5))
                            .child("\u{2318}L"),
                    ),
            );

        Some(
            div()
                .id("editor-context-menu-backdrop")
                .occlude()
                .absolute()
                .inset_0()
                .on_mouse_down(
                    MouseButton::Left,
                    cx.listener(|this, _, _, cx| {
                        cx.stop_propagation();
                        this.context_menu = None;
                        cx.notify();
                    }),
                )
                .on_mouse_down(
                    MouseButton::Right,
                    cx.listener(|this, _, _, cx| {
                        cx.stop_propagation();
                        this.context_menu = None;
                        cx.notify();
                    }),
                )
                .child(items)
                .into_any_element(),
        )
    }

    fn render_download_placeholder(
        &self,
        state: &DownloadState,
        cx: &mut Context<Self>,
    ) -> gpui::AnyElement {
        let theme = &self.theme;
        let mut center = div()
            .id("download-placeholder")
            .flex()
            .flex_col()
            .flex_1()
            .items_center()
            .justify_center()
            .gap(px(12.0))
            .w_full()
            .font_family(theme.ui_font_family);
        match state {
            DownloadState::Downloading { .. } => {
                center = center
                    .child(
                        div()
                            .flex()
                            .items_center()
                            .justify_center()
                            .w(px(36.0))
                            .h(px(36.0))
                            .rounded_full()
                            .border_2()
                            .border_color(theme.accent_line)
                            .bg(theme.accent_soft)
                            .child(Icon::Cloud.render(18.0, theme.accent)),
                    )
                    .child(
                        div()
                            .text_size(px(14.0))
                            .text_color(theme.text_muted)
                            .child(DOWNLOADING_TEXT),
                    )
                    .child(
                        div()
                            .w(px(140.0))
                            .h(px(3.0))
                            .rounded(px(2.0))
                            .bg(theme.border)
                            .overflow_hidden()
                            .child(div().h_full().w(px(56.0)).bg(theme.accent)),
                    );
            }
            DownloadState::Failed { .. } => {
                center = center
                    .child(
                        div()
                            .text_size(px(14.0))
                            .text_color(theme.text_secondary)
                            .child(DOWNLOAD_FAILED_TEXT),
                    )
                    .child(
                        div()
                            .id("download-retry")
                            .flex()
                            .items_center()
                            .h(px(24.0))
                            .px(px(10.0))
                            .rounded(px(5.0))
                            .bg(theme.accent)
                            .text_color(theme.accent_ink)
                            .text_size(px(12.5))
                            .font_weight(FontWeight::MEDIUM)
                            .cursor_pointer()
                            .hover(|s| s.opacity(0.9))
                            .child("Retry")
                            .on_click(cx.listener(|this, _, _, cx| {
                                cx.stop_propagation();
                                this.apply_external_reload(cx);
                            })),
                    );
            }
        }
        center.into_any_element()
    }
}

impl Render for EditorView {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        self.sync_animation_state(window, cx);
        let (
            has_conflict,
            is_deleted,
            non_utf8_view,
            download_state,
            generic_read_only,
            is_read_only,
            has_selection,
        ) = {
            let state = self.note.state();
            (
                state.conflict().is_some(),
                state.is_deleted_on_disk(),
                state.non_utf8_view().cloned(),
                state.download_state().cloned(),
                state.is_read_only() && !state.is_non_utf8(),
                state.is_read_only(),
                !state.selected_range().is_empty(),
            )
        };

        let mut root = div()
            .relative()
            .flex()
            .flex_col()
            .size_full()
            .bg(self.theme.bg)
            .text_color(self.theme.text)
            .key_context("AnthologyEditor")
            .track_focus(&self.focus_handle(cx))
            .on_action(cx.listener(Self::on_backspace))
            .on_action(cx.listener(Self::on_delete))
            .on_action(cx.listener(Self::on_delete_word_backward))
            .on_action(cx.listener(Self::on_delete_word_forward))
            .on_action(cx.listener(Self::on_delete_to_line_start))
            .on_action(cx.listener(Self::on_delete_to_line_end))
            .on_action(cx.listener(Self::on_enter))
            .on_action(cx.listener(Self::on_tab))
            .on_action(cx.listener(Self::on_shift_tab))
            .on_action(cx.listener(Self::on_escape))
            .on_action(cx.listener(Self::on_left))
            .on_action(cx.listener(Self::on_right))
            .on_action(cx.listener(Self::on_up))
            .on_action(cx.listener(Self::on_down))
            .on_action(cx.listener(Self::on_select_left))
            .on_action(cx.listener(Self::on_select_right))
            .on_action(cx.listener(Self::on_select_up))
            .on_action(cx.listener(Self::on_select_down))
            .on_action(cx.listener(Self::on_word_left))
            .on_action(cx.listener(Self::on_word_right))
            .on_action(cx.listener(Self::on_select_word_left))
            .on_action(cx.listener(Self::on_select_word_right))
            .on_action(cx.listener(Self::on_line_start))
            .on_action(cx.listener(Self::on_line_end))
            .on_action(cx.listener(Self::on_select_line_start))
            .on_action(cx.listener(Self::on_select_line_end))
            .on_action(cx.listener(Self::on_document_start))
            .on_action(cx.listener(Self::on_document_end))
            .on_action(cx.listener(Self::on_select_document_start))
            .on_action(cx.listener(Self::on_select_document_end))
            .on_action(cx.listener(Self::on_select_all))
            .on_action(cx.listener(Self::on_undo))
            .on_action(cx.listener(Self::on_redo))
            .on_action(cx.listener(Self::on_save))
            .on_action(cx.listener(Self::on_reload))
            .on_action(cx.listener(Self::on_copy))
            .on_action(cx.listener(Self::on_cut))
            .on_action(cx.listener(Self::on_paste))
            .on_action(cx.listener(Self::on_toggle_bold))
            .on_action(cx.listener(Self::on_toggle_italic))
            .on_action(cx.listener(Self::on_toggle_code))
            .on_action(cx.listener(Self::on_toggle_strikethrough))
            .on_action(cx.listener(Self::on_open_find))
            .on_action(cx.listener(Self::on_open_find_replace))
            .on_action(cx.listener(Self::on_find_next))
            .on_action(cx.listener(Self::on_find_prev))
            .on_action(cx.listener(Self::on_toggle_caret_shape))
            .on_action(cx.listener(Self::on_toggle_source_mode))
            .on_action(cx.listener(Self::on_toggle_task))
            .on_action(cx.listener(Self::on_toggle_task_line))
            .on_action(cx.listener(Self::on_toggle_bullet_line))
            .on_action(cx.listener(Self::on_cancel_task))
            .on_action(cx.listener(Self::on_conflict_take_theirs))
            .on_action(cx.listener(Self::on_conflict_keep_mine))
            .on_key_down(cx.listener(Self::on_key_down))
            .on_modifiers_changed(cx.listener(Self::on_modifiers_changed))
            .on_drop(cx.listener(Self::on_drop_external_paths))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, _, _, cx| {
                    if this.inline_popover.take().is_some() {
                        cx.notify();
                    }
                }),
            )
            .child({
                let editor = cx.entity();
                canvas(
                    move |bounds, _, cx| {
                        editor.update(cx, |view, _| {
                            view.last_root_bounds = Some(bounds);
                        });
                    },
                    |_, _, _, _| {},
                )
                .absolute()
                .inset_0()
            });

        if has_conflict {
            root = root.child(self.render_conflict_banner_and_diff(cx));
        } else if is_deleted {
            root = root.child(self.render_deleted_banner(cx));
        } else if let Some(view) = non_utf8_view.as_ref() {
            root = root.child(self.render_non_utf8_banner(view, cx));
        } else if generic_read_only {
            let banner = self.note.state().status_message().to_owned();
            if !banner.is_empty() {
                root = root.child(
                    div()
                        .w_full()
                        .px(px(16.0))
                        .py(px(8.0))
                        .bg(self.theme.surface_2)
                        .border_b_1()
                        .border_color(self.theme.border)
                        .font_family(self.theme.ui_font_family)
                        .text_color(self.theme.text_secondary)
                        .text_size(px(13.0))
                        .child(banner),
                );
            }
        }

        if let Some(dl) = download_state.as_ref() {
            root = root.child(self.render_download_placeholder(dl, cx));
        } else if let Some(view) = non_utf8_view.as_ref() {
            root = root.child(self.render_non_utf8_viewer(view));
        } else {
            let mut canvas_area = div().relative().flex().flex_1().min_h_0().w_full().child(
                div()
                    .id("editor-canvas-viewport")
                    .flex_1()
                    .w_full()
                    .h_full()
                    .overflow_hidden()
                    .flex()
                    .justify_center()
                    .px(px(EDITOR_PADDING_X - CODE_BLOCK_PAD_X))
                    .py(px(28.0))
                    .cursor(self.hovered_cursor)
                    .on_hover(cx.listener(|this, hovered: &bool, _, cx| {
                        if !*hovered {
                            this.clear_hover_state(false, cx);
                        }
                    }))
                    .on_mouse_down(MouseButton::Left, cx.listener(Self::on_mouse_down))
                    .on_mouse_down(MouseButton::Right, cx.listener(Self::on_right_mouse_down))
                    .on_mouse_move(cx.listener(Self::on_mouse_move))
                    .on_mouse_up(MouseButton::Left, cx.listener(Self::on_mouse_up))
                    .on_mouse_up_out(MouseButton::Left, cx.listener(Self::on_mouse_up))
                    .on_scroll_wheel(cx.listener(Self::on_scroll_wheel))
                    .child(
                        div()
                            .w_full()
                            .max_w(px(self.theme.max_measure + CODE_BLOCK_PAD_X * 2.0))
                            .h_full()
                            .child(EditorCanvasElement {
                                editor: cx.entity(),
                            }),
                    ),
            );
            if let Some((geom, _)) = self.current_scrollbar_geometry() {
                let active = self.scrollbar_dragging || self.scrollbar_hovered;
                let thumb_w = if active { 8.0 } else { 6.0 };
                let thumb_color = if active {
                    self.theme.text_muted.alpha(0.55)
                } else {
                    self.theme.text_muted.alpha(0.32)
                };
                canvas_area = canvas_area.child(
                    div()
                        .id("editor-overlay-scrollbar")
                        .absolute()
                        .top(px(28.0))
                        .bottom(px(28.0))
                        .right_0()
                        .w(px(14.0))
                        .cursor(CursorStyle::Arrow)
                        .on_hover(cx.listener(|this, hovered: &bool, _, cx| {
                            if this.scrollbar_hovered != *hovered {
                                this.scrollbar_hovered = *hovered;
                                cx.notify();
                            }
                        }))
                        .on_mouse_down(
                            MouseButton::Left,
                            cx.listener(Self::on_scrollbar_mouse_down),
                        )
                        .on_mouse_move(cx.listener(Self::on_mouse_move))
                        .on_mouse_up(MouseButton::Left, cx.listener(Self::on_mouse_up))
                        .on_mouse_up_out(MouseButton::Left, cx.listener(Self::on_mouse_up))
                        .child(
                            div()
                                .absolute()
                                .right(px(3.0))
                                .top(px(geom.thumb_top))
                                .w(px(thumb_w))
                                .h(px(geom.thumb_height))
                                .rounded(px(thumb_w * 0.5))
                                .bg(thumb_color),
                        ),
                );
            }
            root = root.child(canvas_area);
        }

        if self.vim.is_enabled()
            && let Some(layout) = self.last_layout.as_ref()
        {
            let continuations = self.vim.continuations(&self.note.state(), layout, &[]);
            if !continuations.is_empty() {
                let mut strip = div()
                    .flex()
                    .flex_row()
                    .flex_wrap()
                    .gap(px(12.0))
                    .w_full()
                    .px(px(16.0))
                    .py(px(5.0))
                    .bg(self.theme.surface)
                    .border_t_1()
                    .border_color(self.theme.border)
                    .font_family(self.theme.ui_font_family)
                    .text_size(px(12.0));
                for cont in continuations {
                    strip = strip.child(
                        div()
                            .flex()
                            .flex_row()
                            .gap(px(4.0))
                            .child(
                                div()
                                    .text_color(self.theme.accent)
                                    .child(cont.key.to_string()),
                            )
                            .child(div().text_color(self.theme.text_muted).child(cont.label)),
                    );
                }
                root = root.child(strip);
            }
        }

        if let Some(link) = self.hovered_link.as_ref() {
            root = root.child(
                div()
                    .id("editor-link-hover-hint")
                    .absolute()
                    .left(px(12.0))
                    .bottom(px(10.0))
                    .max_w(px(480.0))
                    .px(px(8.0))
                    .py(px(4.0))
                    .rounded(px(6.0))
                    .bg(self.theme.surface)
                    .border_1()
                    .border_color(self.theme.border_strong)
                    .shadow_md()
                    .font_family(self.theme.ui_font_family)
                    .text_size(px(11.5))
                    .text_color(self.theme.text_secondary)
                    .overflow_hidden()
                    .whitespace_nowrap()
                    .child(SharedString::from(link.destination.hover_hint())),
            );
        }

        if let Some(popover) = self.render_inline_popover(cx) {
            root = root.child(popover);
        } else if let Some(err_msg) = self.active_error_tooltip() {
            let caret = self.note.text().cursor_offset();
            let (canvas_x, canvas_y, root_w, _) = self.canvas_offset_in_root();
            let (tip_x, tip_y) = match self.last_layout.as_ref() {
                Some(layout) => {
                    let line = layout.visual_line_layout_at(caret);
                    let scroll_y = self.note.text().scroll_y();
                    let x =
                        layout.x_of(caret) - heading_hang_offset(line) + self.content_left_offset();
                    (
                        canvas_x + x.max(0.0),
                        canvas_y + (line.y - scroll_y) + line.height + 4.0,
                    )
                }
                None => (canvas_x + 8.0, canvas_y + 28.0),
            };
            root = root.child(
                div()
                    .id("editor-error-tooltip")
                    .absolute()
                    .left(px(tip_x.clamp(8.0, (root_w - 368.0).max(8.0))))
                    .top(px(tip_y.max(8.0)))
                    .max_w(px(360.0))
                    .px(px(8.0))
                    .py(px(4.0))
                    .rounded(px(6.0))
                    .bg(self.theme.danger_soft)
                    .border_1()
                    .border_color(self.theme.danger)
                    .shadow_md()
                    .font_family(self.theme.ui_font_family)
                    .text_size(px(11.5))
                    .text_color(self.theme.danger)
                    .child(SharedString::from(err_msg)),
            );
        } else if let Some(math_chip) = self.render_inline_math_chip() {
            root = root.child(math_chip);
        }

        if let Some(find_bar) = self.render_find_bar(is_read_only, cx) {
            root = root.child(find_bar);
        }

        if let Some(context_menu) = self.render_context_menu(has_selection, is_read_only, cx) {
            root = root.child(context_menu);
        }

        root
    }
}

fn paste_url_over_selection(selected: &str, clipboard: &str) -> Option<String> {
    if selected.is_empty() || selected.contains('\n') || selected.contains('\r') {
        return None;
    }
    let trimmed = clipboard.trim();
    if !(trimmed.starts_with("http://") || trimmed.starts_with("https://"))
        || trimmed.chars().any(char::is_whitespace)
    {
        return None;
    }
    let sel_trimmed = selected.trim();
    if sel_trimmed.starts_with("http://") || sel_trimmed.starts_with("https://") {
        return None;
    }
    Some(format_url_link(trimmed, Some(selected)))
}

fn auto_close_pair(ch: u8) -> Option<u8> {
    match ch {
        b'(' => Some(b')'),
        b'[' => Some(b']'),
        b'{' => Some(b'}'),
        b'"' => Some(b'"'),
        b'`' => Some(b'`'),
        b'$' => Some(b'$'),
        _ => None,
    }
}

fn is_closing_delim(ch: u8) -> bool {
    matches!(ch, b')' | b']' | b'}' | b'"' | b'`' | b'$')
}

fn is_escaped_at(text: &str, offset: usize) -> bool {
    let bytes = text.as_bytes();
    let mut i = offset.min(bytes.len());
    let mut backslashes = 0usize;
    while i > 0 && bytes[i - 1] == b'\\' {
        backslashes += 1;
        i -= 1;
    }
    backslashes % 2 == 1
}

fn next_char_allows_autoclose(text: &str, offset: usize) -> bool {
    let Some(next) = text.get(offset..).and_then(|s| s.chars().next()) else {
        return true;
    };
    next.is_whitespace()
        || matches!(
            next,
            ')' | ']' | '}' | ',' | '.' | ';' | ':' | '"' | '`' | '$'
        )
}

fn is_in_code_or_verbatim(document: &Document, offset: usize) -> bool {
    for block in document.blocks() {
        let span = block.span();
        if offset < span.start || offset > span.end {
            continue;
        }
        for node in block.nodes() {
            if matches!(
                node.kind,
                BlockKind::FencedCode { .. }
                    | BlockKind::IndentedCode { .. }
                    | BlockKind::Frontmatter(_)
                    | BlockKind::Html
            ) && offset >= node.span.start
                && offset <= node.span.end
            {
                return true;
            }
            for inline in &node.inlines {
                if let Inline::Code { span, .. } = inline
                    && offset > span.start
                    && offset < span.end
                {
                    return true;
                }
            }
        }
    }
    false
}
