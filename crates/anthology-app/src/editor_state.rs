use std::fmt;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::integrity::{
    CONFLICT_BANNER_TEXT, ConflictDiff, DELETED_BANNER_TEXT, DownloadState, NonUtf8View,
};
use crate::pill::token_class;
use crate::workspace::TabState;
use anthology_layout::{
    BlockHeightCache, BoxKind, CaretShape, CursorState, Layout, LayoutConfig, RunKind, TextShaper,
};
use anthology_parse::{BlockKind, Document, Edit as ParseEdit, parse, reparse};
use anthology_text::{
    AppliedEdit, Bias, Content, Edit, Loaded, ReadOnlyText, Selection, SelectionKind, TextBuffer,
    map_offset,
};
use anthology_vault::disk_guard::{
    self, DiskHash, GuardedRead, ReadError, SaveConflict, SaveError, SaveOutcome,
};

pub const MOUSE_DRAG_THRESHOLD_PX: f32 = 5.0;

#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub struct MouseDragTracker {
    anchor_pos: Option<(f32, f32)>,
    drag_active: bool,
}

impl MouseDragTracker {
    pub fn begin(&mut self, x: f32, y: f32) {
        self.anchor_pos = Some((x, y));
        self.drag_active = false;
    }

    pub fn update(&mut self, x: f32, y: f32) -> bool {
        let Some((ax, ay)) = self.anchor_pos else {
            return false;
        };
        if !self.drag_active {
            let dx = x - ax;
            let dy = y - ay;
            if (dx * dx + dy * dy).sqrt() >= MOUSE_DRAG_THRESHOLD_PX {
                self.drag_active = true;
            }
        }
        self.drag_active
    }

    pub fn end(&mut self) {
        self.anchor_pos = None;
        self.drag_active = false;
    }

    pub fn is_dragging(&self) -> bool {
        self.drag_active
    }
}

#[derive(Debug)]
pub enum BufferState {
    Editable(TextBuffer),
    ReadOnly(ReadOnlyText),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DocumentSource {
    Scratch,
    Draft {
        target_dir: PathBuf,
        display_name: String,
    },
    File {
        path: PathBuf,
        disk_hash: Option<DiskHash>,
    },
}

#[derive(Debug)]
pub enum EditorSaveError {
    ReadOnly,
    NoFilePath,
    Conflict(Box<SaveConflict>),
    Save(SaveError),
}

impl fmt::Display for EditorSaveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReadOnly => write!(f, "buffer is read-only (non-UTF-8 file)"),
            Self::NoFilePath => write!(f, "no file path associated with scratch buffer"),
            Self::Conflict(conflict) => write!(
                f,
                "conflict: {} changed on disk (expected {}, actual {})",
                conflict.path.display(),
                conflict.expected,
                conflict.actual
            ),
            Self::Save(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for EditorSaveError {}

static NEXT_GENERATION: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EditStamp {
    generation: u64,
    revision: u64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct ViewPosition {
    cursor: CursorState,
    goal_x: Option<f32>,
    scroll_y: f32,
    followed: Option<CursorState>,
    edit_at_caret: bool,
}

impl ViewPosition {
    pub fn cursor(&self) -> CursorState {
        self.cursor
    }

    pub fn scroll_y(&self) -> f32 {
        self.scroll_y
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BufferChange {
    Edited(Vec<AppliedEdit>),
    Replaced,
}

#[derive(Debug)]
pub struct EditorState {
    generation: u64,
    changes: Vec<BufferChange>,
    buffer: BufferState,
    document: Document,
    cursor: CursorState,
    goal_x: Option<f32>,
    scroll_y: f32,
    followed: Option<CursorState>,
    edit_at_caret: bool,
    source: DocumentSource,
    status_message: String,
    conflict: Option<Box<SaveConflict>>,
    deleted_on_disk: bool,
    non_utf8_view: Option<NonUtf8View>,
    download_state: Option<DownloadState>,
    read_only_override: bool,
    cached_word_count: Option<(EditStamp, usize)>,
    canonical_path: Option<PathBuf>,
}

impl EditorState {
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Self::from_loaded(TextBuffer::load(bytes), DocumentSource::Scratch)
    }

    pub fn from_text(text: impl Into<String>) -> Self {
        Self::from_bytes(text.into().into_bytes())
    }

    pub fn open_file(path: &Path) -> Result<Self, ReadError> {
        Ok(Self::from_read(path, disk_guard::read_guarded(path)?))
    }

    pub fn open_uncreated(path: PathBuf) -> Self {
        let source = DocumentSource::File {
            path,
            disk_hash: None,
        };
        Self::from_loaded(TextBuffer::load(Vec::new()), source)
    }

    pub fn new_uncreated_file(path: PathBuf) -> Self {
        Self::open_uncreated(path)
    }

    pub fn new_draft(target_dir: PathBuf, display_name: String) -> Self {
        let source = DocumentSource::Draft {
            target_dir,
            display_name,
        };
        Self::from_loaded(TextBuffer::load(Vec::new()), source)
    }

    pub fn from_read(path: &Path, read: GuardedRead) -> Self {
        let source = DocumentSource::File {
            path: path.to_path_buf(),
            disk_hash: Some(read.disk_hash),
        };
        Self::from_loaded(TextBuffer::load(read.bytes), source)
    }

    fn from_loaded(loaded: Loaded, source: DocumentSource) -> Self {
        let canonical_path = match &source {
            DocumentSource::Scratch | DocumentSource::Draft { .. } => None,
            DocumentSource::File { path, .. } => {
                Some(std::fs::canonicalize(path).unwrap_or_else(|_| path.clone()))
            }
        };
        match loaded {
            Loaded::Editable(buffer) => {
                let document = parse(&buffer.text());
                let initial_caret = initial_caret_offset(&buffer, &document);
                let status_message = match &source {
                    DocumentSource::Scratch => "Scratch buffer".to_owned(),
                    DocumentSource::Draft { .. } | DocumentSource::File { .. } => String::new(),
                };
                Self {
                    generation: NEXT_GENERATION.fetch_add(1, Ordering::Relaxed),
                    changes: Vec::new(),
                    buffer: BufferState::Editable(buffer),
                    document,
                    cursor: CursorState::bar(initial_caret),
                    goal_x: None,
                    scroll_y: 0.0,
                    followed: None,
                    edit_at_caret: false,
                    source,
                    status_message,
                    conflict: None,
                    deleted_on_disk: false,
                    non_utf8_view: None,
                    download_state: None,
                    read_only_override: false,
                    cached_word_count: None,
                    canonical_path,
                }
            }
            Loaded::ReadOnly(read_only) => {
                let view = NonUtf8View::from_bytes(read_only.bytes());
                let status_message = view.status_bar_text();
                Self {
                    generation: NEXT_GENERATION.fetch_add(1, Ordering::Relaxed),
                    changes: Vec::new(),
                    buffer: BufferState::ReadOnly(read_only),
                    document: parse(""),
                    cursor: CursorState::bar(0),
                    goal_x: None,
                    scroll_y: 0.0,
                    followed: None,
                    edit_at_caret: false,
                    source,
                    status_message,
                    conflict: None,
                    deleted_on_disk: false,
                    non_utf8_view: Some(view),
                    download_state: None,
                    read_only_override: false,
                    cached_word_count: None,
                    canonical_path,
                }
            }
        }
    }

    pub fn is_read_only(&self) -> bool {
        self.read_only_override || matches!(self.buffer, BufferState::ReadOnly(_))
    }

    pub fn set_read_only(&mut self, read_only: bool) {
        self.read_only_override = read_only;
    }

    pub fn set_status_message(&mut self, message: impl Into<String>) {
        self.status_message = message.into();
    }

    pub fn read_only_text(&self) -> Option<&ReadOnlyText> {
        match &self.buffer {
            BufferState::ReadOnly(ro) => Some(ro),
            BufferState::Editable(_) => None,
        }
    }

    pub fn content(&self) -> Option<&Content> {
        match &self.buffer {
            BufferState::Editable(buf) => Some(buf),
            BufferState::ReadOnly(_) => None,
        }
    }

    pub fn buffer(&self) -> Option<&TextBuffer> {
        match &self.buffer {
            BufferState::Editable(buf) => Some(buf),
            BufferState::ReadOnly(_) => None,
        }
    }

    pub fn edit_stamp(&self) -> Option<EditStamp> {
        self.buffer().map(|buffer| EditStamp {
            generation: self.generation,
            revision: buffer.revision(),
        })
    }

    pub fn document(&self) -> &Document {
        &self.document
    }

    pub fn cursor(&self) -> CursorState {
        self.cursor
    }

    pub fn selection(&self) -> Selection {
        self.cursor.selection
    }

    pub fn caret_shape(&self) -> CaretShape {
        self.cursor.shape
    }

    pub fn set_caret_shape(&mut self, shape: CaretShape) {
        self.cursor.shape = shape;
    }

    pub fn toggle_caret_shape(&mut self) {
        self.cursor.shape = match self.cursor.shape {
            CaretShape::Bar => CaretShape::Block,
            CaretShape::Block | CaretShape::Underline => CaretShape::Bar,
        };
    }

    pub fn goal_x(&self) -> Option<f32> {
        self.goal_x
    }

    pub fn scroll_y(&self) -> f32 {
        self.scroll_y
    }

    pub fn set_scroll_y(&mut self, y: f32) {
        self.scroll_y = if y.is_finite() && y > 0.0 { y } else { 0.0 };
    }

    pub fn scroll_by(&mut self, delta_y: f32, max_scroll_y: f32) {
        if !delta_y.is_finite() {
            return;
        }
        let max_y = if max_scroll_y.is_finite() && max_scroll_y > 0.0 {
            max_scroll_y
        } else {
            0.0
        };
        self.scroll_y = (self.scroll_y + delta_y).clamp(0.0, max_y);
    }

    pub fn source(&self) -> &DocumentSource {
        &self.source
    }

    pub fn file_path(&self) -> Option<&Path> {
        match &self.source {
            DocumentSource::Scratch | DocumentSource::Draft { .. } => None,
            DocumentSource::File { path, .. } => Some(path.as_path()),
        }
    }

    pub fn is_draft(&self) -> bool {
        matches!(self.source, DocumentSource::Draft { .. })
    }

    pub fn draft_target_dir(&self) -> Option<&Path> {
        match &self.source {
            DocumentSource::Draft { target_dir, .. } => Some(target_dir.as_path()),
            _ => None,
        }
    }

    pub fn draft_display_name(&self) -> Option<&str> {
        match &self.source {
            DocumentSource::Draft { display_name, .. } => Some(display_name.as_str()),
            _ => None,
        }
    }

    pub fn draft_preview_filename(&self) -> Option<String> {
        let target_dir = self.draft_target_dir()?;
        let path = resolve_draft_save_path(target_dir, &self.text());
        path.file_name()
            .map(|name| name.to_string_lossy().into_owned())
    }

    pub fn canonical_path(&self) -> Option<&Path> {
        self.canonical_path.as_deref()
    }

    pub fn disk_hash(&self) -> Option<DiskHash> {
        match &self.source {
            DocumentSource::Scratch | DocumentSource::Draft { .. } => None,
            DocumentSource::File { disk_hash, .. } => *disk_hash,
        }
    }

    pub fn is_dirty(&self) -> bool {
        if matches!(self.source, DocumentSource::Draft { .. }) {
            return !self.text().trim().is_empty();
        }
        match &self.buffer {
            BufferState::Editable(buf) => buf.is_dirty(),
            BufferState::ReadOnly(_) => false,
        }
    }

    pub fn can_undo(&self) -> bool {
        match &self.buffer {
            BufferState::Editable(buf) => buf.can_undo(),
            BufferState::ReadOnly(_) => false,
        }
    }

    pub fn can_redo(&self) -> bool {
        match &self.buffer {
            BufferState::Editable(buf) => buf.can_redo(),
            BufferState::ReadOnly(_) => false,
        }
    }

    pub fn status_message(&self) -> &str {
        &self.status_message
    }

    pub fn conflict(&self) -> Option<&SaveConflict> {
        self.conflict.as_deref()
    }

    pub fn is_deleted_on_disk(&self) -> bool {
        self.deleted_on_disk
    }

    pub fn mark_deleted_on_disk(&mut self) {
        self.deleted_on_disk = true;
        self.conflict = None;
        self.status_message = DELETED_BANNER_TEXT.to_owned();
    }

    pub fn is_non_utf8(&self) -> bool {
        matches!(self.buffer, BufferState::ReadOnly(_))
    }

    pub fn non_utf8_view(&self) -> Option<&NonUtf8View> {
        self.non_utf8_view.as_ref()
    }

    pub fn download_state(&self) -> Option<&DownloadState> {
        self.download_state.as_ref()
    }

    pub fn set_download_state(&mut self, state: Option<DownloadState>) {
        self.download_state = state;
    }

    pub fn should_autosave(&self) -> bool {
        !self.is_read_only()
            && self.conflict.is_none()
            && !self.deleted_on_disk
            && self.download_state.is_none()
            && self.is_dirty()
            && matches!(
                self.source,
                DocumentSource::File {
                    disk_hash: Some(_),
                    ..
                }
            )
    }

    pub fn trigger_external_conflict(&mut self, disk_bytes: Vec<u8>) {
        let Some(path) = self.file_path().map(Path::to_path_buf) else {
            return;
        };
        let actual = DiskHash::of_bytes(&disk_bytes);
        let expected = self.disk_hash().unwrap_or(actual);
        self.deleted_on_disk = false;
        self.conflict = Some(Box::new(SaveConflict {
            path,
            expected,
            actual,
            disk_bytes,
        }));
        self.status_message = CONFLICT_BANNER_TEXT.to_owned();
    }

    pub fn conflict_diff(&self) -> Option<ConflictDiff> {
        let conflict = self.conflict.as_deref()?;
        let disk_raw = conflict
            .disk_bytes
            .strip_prefix(&[0xEF, 0xBB, 0xBF])
            .unwrap_or(&conflict.disk_bytes);
        let disk_text = String::from_utf8_lossy(disk_raw);
        let buffer_text = self.text();
        Some(ConflictDiff::compute(&disk_text, &buffer_text))
    }

    pub fn resolve_conflict_take_theirs(&mut self) -> Result<Option<Vec<AppliedEdit>>, ReadError> {
        self.reload_from_disk_with_edits()
    }

    pub fn resolve_conflict_keep_mine(&mut self) -> Result<SaveOutcome, EditorSaveError> {
        if self.is_read_only() {
            self.status_message = "Cannot save read-only file".to_owned();
            return Err(EditorSaveError::ReadOnly);
        }
        let banner_hash = match &self.conflict {
            Some(conflict) => conflict.actual,
            None => return self.save(),
        };
        let bytes = match &self.buffer {
            BufferState::Editable(buf) => buf.to_bytes(),
            BufferState::ReadOnly(_) => return Err(EditorSaveError::ReadOnly),
        };
        let path = match &self.source {
            DocumentSource::File { path, .. } => path.clone(),
            DocumentSource::Scratch | DocumentSource::Draft { .. } => {
                return Err(EditorSaveError::NoFilePath);
            }
        };
        match disk_guard::save_guarded(&path, banner_hash, &bytes) {
            Ok(outcome) => {
                if let BufferState::Editable(buf) = &mut self.buffer {
                    buf.mark_saved();
                }
                self.source = DocumentSource::File {
                    path: path.clone(),
                    disk_hash: Some(outcome.disk_hash),
                };
                self.canonical_path =
                    Some(std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone()));
                self.conflict = None;
                self.deleted_on_disk = false;
                self.status_message = format!("Saved {}", path.display());
                Ok(outcome)
            }
            Err(SaveError::Conflict(new_conflict)) => {
                self.status_message = format!(
                    "Save blocked: {} modified on disk again",
                    new_conflict.path.display()
                );
                self.conflict = Some(new_conflict.clone());
                Err(EditorSaveError::Conflict(new_conflict))
            }
            Err(SaveError::NotFound { path }) => {
                self.mark_deleted_on_disk();
                Err(EditorSaveError::Save(SaveError::NotFound { path }))
            }
            Err(err) => {
                self.status_message = format!("Save failed: {err}");
                Err(EditorSaveError::Save(err))
            }
        }
    }

    pub fn save_to_recreate(&mut self) -> Result<SaveOutcome, EditorSaveError> {
        if self.is_read_only() {
            self.status_message = "Cannot save read-only file".to_owned();
            return Err(EditorSaveError::ReadOnly);
        }
        let bytes = match &self.buffer {
            BufferState::Editable(buf) => buf.to_bytes(),
            BufferState::ReadOnly(_) => return Err(EditorSaveError::ReadOnly),
        };
        let path = match &self.source {
            DocumentSource::File { path, .. } => path.clone(),
            DocumentSource::Scratch | DocumentSource::Draft { .. } => {
                return Err(EditorSaveError::NoFilePath);
            }
        };
        match disk_guard::save_new(&path, &bytes) {
            Ok(outcome) => {
                if let BufferState::Editable(buf) = &mut self.buffer {
                    buf.mark_saved();
                }
                self.source = DocumentSource::File {
                    path: path.clone(),
                    disk_hash: Some(outcome.disk_hash),
                };
                self.deleted_on_disk = false;
                self.conflict = None;
                self.status_message = format!("Recreated {}", path.display());
                Ok(outcome)
            }
            Err(SaveError::AlreadyExists { path: existing }) => {
                if let Ok(read) = disk_guard::read_guarded(&existing) {
                    self.trigger_external_conflict(read.bytes);
                    if let Some(conflict) = self.conflict.clone() {
                        return Err(EditorSaveError::Conflict(conflict));
                    }
                }
                Err(EditorSaveError::Save(SaveError::AlreadyExists {
                    path: existing,
                }))
            }
            Err(err) => {
                self.status_message = format!("Recreate failed: {err}");
                Err(EditorSaveError::Save(err))
            }
        }
    }

    pub fn close_state(&self) -> TabState {
        if self.conflict.is_some() || self.deleted_on_disk {
            TabState::Conflicted
        } else if self.is_dirty() {
            TabState::Unsaved
        } else {
            TabState::Clean
        }
    }

    pub fn selected_range(&self) -> Range<usize> {
        let low = self.cursor.selection.anchor.min(self.cursor.selection.head);
        let high = self.cursor.selection.anchor.max(self.cursor.selection.head);
        low..high
    }

    pub fn selected_text(&self) -> Option<String> {
        let content = self.content()?;
        let range = self.selected_range();
        if range.is_empty() {
            return None;
        }
        content.slice(range).ok()
    }

    pub fn text(&self) -> String {
        self.content().map(Content::text).unwrap_or_default()
    }

    pub fn word_count(&mut self) -> usize {
        let Some(stamp) = self.edit_stamp() else {
            return 0;
        };
        if let Some((cached_stamp, count)) = self.cached_word_count
            && cached_stamp == stamp
        {
            return count;
        }
        let count = self.content().map_or(0, Content::word_count);
        self.cached_word_count = Some((stamp, count));
        count
    }

    pub fn build_layout<S: TextShaper>(&self, shaper: &S, config: LayoutConfig) -> Option<Layout> {
        let content = self.content()?;
        let mut layout = Layout::build(
            content,
            &self.document,
            self.cursor,
            shaper,
            config,
            token_class,
        );
        self.apply_scroll(&mut layout);
        Some(layout)
    }

    pub fn build_layout_cached<S: TextShaper>(
        &self,
        cache: &mut BlockHeightCache,
        shaper: &S,
        config: LayoutConfig,
    ) -> Option<Layout> {
        let content = self.content()?;
        let mut layout = cache.sync_layout(
            content,
            &self.document,
            self.cursor,
            shaper,
            config,
            token_class,
        );
        self.apply_scroll(&mut layout);
        Some(layout)
    }

    pub fn build_source_layout<S: TextShaper>(
        &self,
        shaper: &S,
        config: LayoutConfig,
    ) -> Option<Layout> {
        let content = self.content()?;
        let mut layout = Layout::build_source(content, &self.document, self.cursor, shaper, config);
        self.apply_scroll(&mut layout);
        Some(layout)
    }

    pub fn caret_line_column(&self) -> Option<(usize, usize)> {
        let content = self.content()?;
        let head = self.cursor.selection.head;
        let (line, _) = content.line_column(head).ok()?;
        let column = content.grapheme_column(head).ok()?;
        Some((line + 1, column + 1))
    }

    pub fn apply_scroll(&self, layout: &mut Layout) {
        layout.scroll_to_y(self.scroll_y);
    }

    pub fn follow_caret(&mut self, layout: &mut Layout) {
        if self.edit_at_caret || self.followed != Some(self.cursor) {
            self.followed = Some(self.cursor);
            self.edit_at_caret = false;
            let line = layout.visual_line_layout_at(self.cursor.selection.head);
            let top = line.y;
            let bottom = line.y + line.height;
            let height = layout.viewport_height();
            if top < self.scroll_y {
                self.set_scroll_y(top);
            } else if bottom > self.scroll_y + height {
                self.set_scroll_y((bottom - height).min(top));
            }
        }
        self.apply_scroll(layout);
    }

    pub fn hit_test_point(&self, layout: &Layout, x: f32, y: f32) -> usize {
        match self.content() {
            Some(content) => {
                let raw = layout.click_offset_at_point(content, &self.document, x, y);
                snap_grapheme_back(content, raw)
            }
            None => 0,
        }
    }

    pub fn checkbox_range_at_point(&self, layout: &Layout, x: f32, y: f32) -> Option<Range<usize>> {
        let (_, run) = layout.run_at_point(x, y)?;
        match run.kind {
            RunKind::InlineBox(BoxKind::Checkbox { .. }) => Some(run.range.clone()),
            _ => None,
        }
    }

    pub fn date_pill_at_point(
        &self,
        layout: &Layout,
        x: f32,
        y: f32,
    ) -> Option<(Range<usize>, String)> {
        let (_, run) = layout.run_at_point(x, y)?;
        match &run.kind {
            RunKind::InlineBox(BoxKind::TaskPill { text })
                if crate::date_popover::is_editable_date_pill(text) =>
            {
                Some((run.range.clone(), text.clone()))
            }
            _ => None,
        }
    }

    pub fn is_clickable_at_point(&self, layout: &Layout, x: f32, y: f32) -> bool {
        self.checkbox_range_at_point(layout, x, y).is_some()
            || self.date_pill_at_point(layout, x, y).is_some()
    }

    pub fn link_at_point(
        &self,
        layout: &Layout,
        x: f32,
        y: f32,
    ) -> Option<crate::links_ui::ResolvedLinkAt> {
        let content = self.content()?;
        let (line, run) = layout.run_at_point(x, y)?;
        if !matches!(run.kind, RunKind::Text(_)) {
            return None;
        }
        let offset = line
            .stops
            .iter()
            .rev()
            .find(|stop| run.range.contains(&stop.offset) && stop.x <= x)
            .map_or(run.range.start, |stop| stop.offset);
        let text = content.text();
        crate::links_ui::find_any_link_at(&text, &self.document, offset)
    }

    pub fn rebind_file_path(&mut self, new_path: PathBuf) {
        self.canonical_path =
            Some(std::fs::canonicalize(&new_path).unwrap_or_else(|_| new_path.clone()));
        if let DocumentSource::File { path, .. } = &mut self.source {
            *path = new_path;
        }
    }

    pub fn set_caret(&mut self, offset: usize) {
        let Some(content) = self.content() else {
            return;
        };
        let snapped = snap_grapheme_back(content, offset);
        self.cursor.selection = Selection::caret(snapped);
        self.goal_x = None;
    }

    pub fn set_selection(&mut self, anchor: usize, head: usize) {
        let Some(content) = self.content() else {
            return;
        };
        self.cursor.selection = Selection {
            anchor: snap_grapheme_back(content, anchor),
            head: snap_grapheme_back(content, head),
            kind: SelectionKind::Exclusive,
        };
        self.goal_x = None;
    }

    pub fn set_vim_selection(&mut self, selection: Selection) {
        let Some(content) = self.content() else {
            return;
        };
        self.cursor.selection = Selection {
            anchor: snap_grapheme_back(content, selection.anchor),
            head: snap_grapheme_back(content, selection.head),
            kind: selection.kind,
        };
        self.goal_x = None;
    }

    pub fn scroll_to_visual_line(&mut self, layout: &Layout, line_start: usize) {
        if let Some(vl) = layout.lines().iter().find(|l| l.range.start == line_start) {
            self.set_scroll_y(vl.y);
        }
    }

    pub fn extend_selection_to(&mut self, offset: usize) {
        let Some(content) = self.content() else {
            return;
        };
        let snapped = snap_grapheme_back(content, offset);
        self.cursor.selection = Selection {
            anchor: snap_grapheme_back(content, self.cursor.selection.anchor),
            head: snapped,
            kind: SelectionKind::Exclusive,
        };
        self.goal_x = None;
    }

    pub fn select_all(&mut self) {
        let Some(content) = self.content() else {
            return;
        };
        self.cursor.selection = Selection {
            anchor: 0,
            head: content.len_bytes(),
            kind: SelectionKind::Exclusive,
        };
        self.goal_x = None;
    }

    pub fn move_left(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let range = self.selected_range();
        if !extend && !range.is_empty() {
            self.set_caret(range.start);
            return;
        }
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let prev = content
            .prev_grapheme_boundary(head)
            .ok()
            .flatten()
            .unwrap_or(0);
        if extend {
            self.extend_selection_to(prev);
        } else {
            self.set_caret(prev);
        }
    }

    pub fn move_right(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let range = self.selected_range();
        if !extend && !range.is_empty() {
            self.set_caret(range.end);
            return;
        }
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let next = content
            .next_grapheme_boundary(head)
            .ok()
            .flatten()
            .unwrap_or(content.len_bytes());
        if extend {
            self.extend_selection_to(next);
        } else {
            self.set_caret(next);
        }
    }

    pub fn move_line_start(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let target = content
            .line_column(head)
            .ok()
            .and_then(|(line, _)| content.line_range(line).ok())
            .map_or(0, |r| r.start);
        if extend {
            self.extend_selection_to(target);
        } else {
            self.set_caret(target);
        }
    }

    pub fn move_line_end(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let target = content
            .line_column(head)
            .ok()
            .and_then(|(line, _)| content.line_content_range(line).ok())
            .map_or(content.len_bytes(), |r| r.end);
        if extend {
            self.extend_selection_to(target);
        } else {
            self.set_caret(target);
        }
    }

    pub fn move_word_left(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let text = content.text();
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let target = prev_word_boundary(&text, head);
        if extend {
            self.extend_selection_to(target);
        } else {
            self.set_caret(target);
        }
    }

    pub fn move_word_right(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let text = content.text();
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let target = next_word_boundary(&text, head);
        if extend {
            self.extend_selection_to(target);
        } else {
            self.set_caret(target);
        }
    }

    pub fn move_document_start(&mut self, extend: bool) {
        if self.content().is_none() {
            return;
        }
        if extend {
            self.extend_selection_to(0);
        } else {
            self.set_caret(0);
        }
    }

    pub fn move_document_end(&mut self, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let end = content.len_bytes();
        if extend {
            self.extend_selection_to(end);
        } else {
            self.set_caret(end);
        }
    }

    pub fn delete_word_backward_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        let range = self.selected_range();
        let delete_range = if !range.is_empty() {
            range
        } else {
            let content = self.content()?;
            let text = content.text();
            let head = snap_grapheme_back(content, self.cursor.selection.head);
            if head == 0 {
                return None;
            }
            let prev = prev_word_boundary(&text, head);
            if prev == head {
                return None;
            }
            prev..head
        };
        self.replace_range_with_edits(delete_range, "")
    }

    pub fn delete_word_forward_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        let range = self.selected_range();
        let delete_range = if !range.is_empty() {
            range
        } else {
            let content = self.content()?;
            let text = content.text();
            let head = snap_grapheme_back(content, self.cursor.selection.head);
            if head >= text.len() {
                return None;
            }
            let next = next_word_boundary(&text, head);
            if next == head {
                return None;
            }
            head..next
        };
        self.replace_range_with_edits(delete_range, "")
    }

    pub fn delete_to_line_start_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        let range = self.selected_range();
        let delete_range = if !range.is_empty() {
            range
        } else {
            let content = self.content()?;
            let head = snap_grapheme_back(content, self.cursor.selection.head);
            let (line, _) = content.line_column(head).ok()?;
            let line_start = content.line_range(line).ok()?.start;
            if head <= line_start {
                return None;
            }
            line_start..head
        };
        self.replace_range_with_edits(delete_range, "")
    }

    pub fn delete_to_line_end_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        let range = self.selected_range();
        let delete_range = if !range.is_empty() {
            range
        } else {
            let content = self.content()?;
            let head = snap_grapheme_back(content, self.cursor.selection.head);
            let (line, _) = content.line_column(head).ok()?;
            let line_end = content.line_content_range(line).ok()?.end;
            if head >= line_end {
                return None;
            }
            head..line_end
        };
        self.replace_range_with_edits(delete_range, "")
    }

    pub fn toggle_inline_format(&mut self, marker: &str) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() || marker.is_empty() {
            return None;
        }
        let content = self.content()?;
        let text = content.text();
        let sel = self.selected_range();
        let m = marker.len();

        if !sel.is_empty() {
            let selected = text.get(sel.clone())?.to_owned();
            if has_surrounding_marker(&text, sel.start, sel.end, marker) {
                let replace_start = sel.start - m;
                let replace_end = sel.end + m;
                let applied =
                    self.replace_range_with_edits(replace_start..replace_end, &selected)?;
                self.set_selection(replace_start, replace_start + selected.len());
                return Some(applied);
            }
            if has_inner_marker(&selected, marker) {
                let inner = selected[m..selected.len() - m].to_owned();
                let applied = self.replace_range_with_edits(sel.clone(), &inner)?;
                self.set_selection(sel.start, sel.start + inner.len());
                return Some(applied);
            }
            let wrapped = format!("{marker}{selected}{marker}");
            let applied = self.replace_range_with_edits(sel.clone(), &wrapped)?;
            self.set_selection(sel.start + m, sel.start + m + selected.len());
            return Some(applied);
        }

        let pos = sel.start;
        if has_surrounding_marker(&text, pos, pos, marker) {
            let applied = self.replace_range_with_edits((pos - m)..(pos + m), "")?;
            self.set_caret(pos - m);
            return Some(applied);
        }

        if let Some((w_start, w_end)) = word_range_at(&text, pos) {
            let word = text[w_start..w_end].to_owned();
            if has_surrounding_marker(&text, w_start, w_end, marker) {
                let applied = self.replace_range_with_edits((w_start - m)..(w_end + m), &word)?;
                self.set_caret(pos.saturating_sub(m));
                return Some(applied);
            }
            let wrapped = format!("{marker}{word}{marker}");
            let applied = self.replace_range_with_edits(w_start..w_end, &wrapped)?;
            self.set_caret(pos + m);
            return Some(applied);
        }

        let empty_pair = format!("{marker}{marker}");
        let applied = self.replace_range_with_edits(pos..pos, &empty_pair)?;
        self.set_caret(pos + m);
        Some(applied)
    }

    pub fn move_up_in_layout(&mut self, layout: &Layout, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let goal = self.goal_x.unwrap_or_else(|| layout.x_of(head));
        let line = layout.visual_line_at(head);
        let target = match layout.visual_line_above(line) {
            Some(above) => snap_grapheme_back(content, layout.offset_at_x(above, goal)),
            None => 0,
        };
        if extend {
            self.cursor.selection = Selection {
                anchor: snap_grapheme_back(content, self.cursor.selection.anchor),
                head: target,
                kind: SelectionKind::Exclusive,
            };
        } else {
            self.cursor.selection = Selection::caret(target);
        }
        self.goal_x = Some(goal);
    }

    pub fn move_down_in_layout(&mut self, layout: &Layout, extend: bool) {
        let Some(content) = self.content() else {
            return;
        };
        let head = snap_grapheme_back(content, self.cursor.selection.head);
        let goal = self.goal_x.unwrap_or_else(|| layout.x_of(head));
        let line = layout.visual_line_at(head);
        let target = match layout.visual_line_below(line) {
            Some(below) => snap_grapheme_back(content, layout.offset_at_x(below, goal)),
            None => content.len_bytes(),
        };
        if extend {
            self.cursor.selection = Selection {
                anchor: snap_grapheme_back(content, self.cursor.selection.anchor),
                head: target,
                kind: SelectionKind::Exclusive,
            };
        } else {
            self.cursor.selection = Selection::caret(target);
        }
        self.goal_x = Some(goal);
    }

    pub fn insert_text(&mut self, text: &str) -> bool {
        let range = self.selected_range();
        self.replace_range(range, text)
    }

    pub fn replace_range(&mut self, range: Range<usize>, text: &str) -> bool {
        self.replace_range_with_edits(range, text).is_some()
    }

    pub fn replace_range_with_edits(
        &mut self,
        range: Range<usize>,
        text: &str,
    ) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let BufferState::Editable(buf) = &mut self.buffer else {
            return None;
        };
        let start = snap_char_back(buf, range.start);
        let end = snap_char_back(buf, range.end).max(start);
        let applied = buf.replace_ranges(&[Edit::new(start..end, text)]).ok()?;
        let new_caret = map_offset(&applied, end, Bias::After);
        self.after_edit(&applied, new_caret);
        Some(applied)
    }

    pub fn replace_all_as_transaction(&mut self, text: &str) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let len = self.content()?.len_bytes();
        let applied = self.replace_range_with_edits(0..len, text)?;
        self.set_caret(0);
        Some(applied)
    }

    pub fn replace_ranges_with_edits(&mut self, edits: &[Edit]) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let BufferState::Editable(buf) = &mut self.buffer else {
            return None;
        };
        let applied = buf.replace_ranges(edits).ok()?;
        let new_caret = map_offset(&applied, self.cursor.selection.head, Bias::After);
        self.after_edit(&applied, new_caret);
        Some(applied)
    }

    pub fn replace_ranges_preserving_selection(
        &mut self,
        edits: &[Edit],
    ) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let BufferState::Editable(buf) = &mut self.buffer else {
            return None;
        };
        let applied = buf.replace_ranges(edits).ok()?;
        self.after_edit_preserving_selection(&applied);
        Some(applied)
    }

    pub fn open_undo_session(&mut self) -> bool {
        if self.is_read_only() {
            return false;
        }
        let BufferState::Editable(buf) = &mut self.buffer else {
            return false;
        };
        buf.open_session().is_ok()
    }

    pub fn close_undo_session(&mut self) -> bool {
        let BufferState::Editable(buf) = &mut self.buffer else {
            return false;
        };
        buf.close_session().is_ok()
    }

    pub fn is_undo_session_open(&self) -> bool {
        match &self.buffer {
            BufferState::Editable(buf) => buf.is_session_open(),
            BufferState::ReadOnly(_) => false,
        }
    }

    pub fn insert_newline(&mut self) -> bool {
        self.insert_newline_with_edits().is_some()
    }

    pub fn insert_newline_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let range = self.selected_range();
        let BufferState::Editable(buf) = &mut self.buffer else {
            return None;
        };
        let applied = if range.is_empty() {
            let at = snap_grapheme_back(buf, range.start);
            buf.insert_newline(at).ok()?
        } else {
            let line_break = buf.line_ending().as_str().to_owned();
            buf.replace_ranges(&[Edit::new(range.clone(), line_break)])
                .ok()?
        };
        let new_caret = map_offset(&applied, range.end, Bias::After);
        self.after_edit(&applied, new_caret);
        Some(applied)
    }

    pub fn backspace(&mut self) -> bool {
        self.backspace_with_edits().is_some()
    }

    pub fn backspace_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        let range = self.selected_range();
        let delete_range = if !range.is_empty() {
            range
        } else {
            let content = self.content()?;
            let head = snap_grapheme_back(content, self.cursor.selection.head);
            let prev = content.prev_grapheme_boundary(head).ok().flatten()?;
            prev..head
        };
        self.replace_range_with_edits(delete_range, "")
    }

    pub fn delete_forward(&mut self) -> bool {
        self.delete_forward_with_edits().is_some()
    }

    pub fn delete_forward_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        let range = self.selected_range();
        let delete_range = if !range.is_empty() {
            range
        } else {
            let content = self.content()?;
            let head = snap_grapheme_back(content, self.cursor.selection.head);
            let next = content.next_grapheme_boundary(head).ok().flatten()?;
            head..next
        };
        self.replace_range_with_edits(delete_range, "")
    }

    pub fn undo(&mut self) -> bool {
        self.undo_with_edits().is_some()
    }

    pub fn undo_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let BufferState::Editable(buf) = &mut self.buffer else {
            return None;
        };
        let applied = buf.undo()?;
        let caret = earliest_changed_start(&applied, self.cursor.selection.head);
        self.after_edit(&applied, caret);
        Some(applied)
    }

    pub fn redo(&mut self) -> bool {
        self.redo_with_edits().is_some()
    }

    pub fn redo_with_edits(&mut self) -> Option<Vec<AppliedEdit>> {
        if self.is_read_only() {
            return None;
        }
        let BufferState::Editable(buf) = &mut self.buffer else {
            return None;
        };
        let applied = buf.redo()?;
        let caret = earliest_changed_start(&applied, self.cursor.selection.head);
        self.after_edit(&applied, caret);
        Some(applied)
    }

    pub fn save(&mut self) -> Result<SaveOutcome, EditorSaveError> {
        if self.is_read_only() {
            self.status_message = "Cannot save read-only file".to_owned();
            return Err(EditorSaveError::ReadOnly);
        }
        if let Some(conflict) = &self.conflict {
            self.status_message = format!(
                "Save blocked: {} modified on disk (Cmd-R to reload)",
                conflict.path.display()
            );
            return Err(EditorSaveError::Conflict(conflict.clone()));
        }
        if self.deleted_on_disk {
            let path = self.file_path().map(Path::to_path_buf).unwrap_or_default();
            self.status_message = DELETED_BANNER_TEXT.to_owned();
            return Err(EditorSaveError::Save(SaveError::NotFound { path }));
        }
        let bytes = match &self.buffer {
            BufferState::Editable(buf) => buf.to_bytes(),
            BufferState::ReadOnly(_) => {
                self.status_message = "Cannot save read-only file".to_owned();
                return Err(EditorSaveError::ReadOnly);
            }
        };

        let (path, expected_hash) = match &self.source {
            DocumentSource::Scratch => {
                self.status_message = "Scratch buffer has no file path".to_owned();
                return Err(EditorSaveError::NoFilePath);
            }
            DocumentSource::Draft { target_dir, .. } => {
                let target_dir = target_dir.clone();
                if let Err(err) = std::fs::create_dir_all(&target_dir) {
                    let save_err = SaveError::Io {
                        path: target_dir,
                        source: err,
                    };
                    self.status_message = format!("Save failed: {save_err}");
                    return Err(EditorSaveError::Save(save_err));
                }
                let text = self.text();
                let stem = derive_draft_stem(&text);
                let mut attempt = next_draft_attempt(&target_dir, &stem);
                loop {
                    let file_name = draft_filename_for_attempt(&stem, attempt);
                    let candidate = target_dir.join(file_name);
                    match disk_guard::save_new(&candidate, &bytes) {
                        Ok(outcome) => {
                            if let BufferState::Editable(buf) = &mut self.buffer {
                                buf.mark_saved();
                            }
                            self.source = DocumentSource::File {
                                path: candidate.clone(),
                                disk_hash: Some(outcome.disk_hash),
                            };
                            self.canonical_path = Some(
                                std::fs::canonicalize(&candidate)
                                    .unwrap_or_else(|_| candidate.clone()),
                            );
                            self.conflict = None;
                            self.deleted_on_disk = false;
                            self.status_message = format!("Saved {}", candidate.display());
                            return Ok(outcome);
                        }
                        Err(SaveError::AlreadyExists { .. }) => {
                            attempt += 1;
                        }
                        Err(err) => {
                            self.status_message = format!("Save failed: {err}");
                            return Err(EditorSaveError::Save(err));
                        }
                    }
                }
            }
            DocumentSource::File { path, disk_hash } => (path.clone(), *disk_hash),
        };

        let result = match expected_hash {
            Some(expected) => disk_guard::save_guarded(&path, expected, &bytes),
            None => disk_guard::save_new(&path, &bytes),
        };

        match result {
            Ok(outcome) => {
                if let BufferState::Editable(buf) = &mut self.buffer {
                    buf.mark_saved();
                }
                self.source = DocumentSource::File {
                    path: path.clone(),
                    disk_hash: Some(outcome.disk_hash),
                };
                self.canonical_path =
                    Some(std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone()));
                self.conflict = None;
                self.deleted_on_disk = false;
                self.status_message = format!("Saved {}", path.display());
                Ok(outcome)
            }
            Err(SaveError::Conflict(conflict)) => {
                self.status_message = format!(
                    "Save blocked: {} modified on disk (Cmd-R to reload)",
                    conflict.path.display()
                );
                self.conflict = Some(conflict.clone());
                Err(EditorSaveError::Conflict(conflict))
            }
            Err(SaveError::NotFound { path }) => {
                self.mark_deleted_on_disk();
                Err(EditorSaveError::Save(SaveError::NotFound { path }))
            }
            Err(err) => {
                self.status_message = format!("Save failed: {err}");
                Err(EditorSaveError::Save(err))
            }
        }
    }

    pub fn save_as(&mut self, path: PathBuf) -> Result<SaveOutcome, EditorSaveError> {
        let bytes = match &self.buffer {
            BufferState::Editable(buf) => buf.to_bytes(),
            BufferState::ReadOnly(_) => {
                self.status_message = "Cannot save read-only file".to_owned();
                return Err(EditorSaveError::ReadOnly);
            }
        };
        match disk_guard::save_new(&path, &bytes) {
            Ok(outcome) => {
                if let BufferState::Editable(buf) = &mut self.buffer {
                    buf.mark_saved();
                }
                self.source = DocumentSource::File {
                    path: path.clone(),
                    disk_hash: Some(outcome.disk_hash),
                };
                self.canonical_path =
                    Some(std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone()));
                self.conflict = None;
                self.status_message = format!("Saved {}", path.display());
                Ok(outcome)
            }
            Err(err) => {
                self.status_message = format!("Save failed: {err}");
                Err(EditorSaveError::Save(err))
            }
        }
    }

    pub fn reload_from_disk(&mut self) -> Result<bool, ReadError> {
        self.reload_from_disk_with_edits()
            .map(|applied| applied.is_some())
    }

    pub fn reload_from_disk_with_edits(&mut self) -> Result<Option<Vec<AppliedEdit>>, ReadError> {
        let Some(path) = self.file_path().map(Path::to_path_buf) else {
            return Ok(None);
        };
        let read = match disk_guard::read_guarded(&path) {
            Ok(read) => read,
            Err(err) => {
                self.status_message = format!("Reload failed: {err}");
                return Err(err);
            }
        };
        match &mut self.buffer {
            BufferState::Editable(buf) => match buf.reload(&read.bytes) {
                Ok(applied) => {
                    buf.mark_saved();
                    self.source = DocumentSource::File {
                        path: path.clone(),
                        disk_hash: Some(read.disk_hash),
                    };
                    self.conflict = None;
                    self.deleted_on_disk = false;
                    self.download_state = None;
                    let mapped = map_offset(&applied, self.cursor.selection.head, Bias::Before);
                    self.after_edit(&applied, mapped);
                    self.status_message = format!("Reloaded {}", path.display());
                    Ok(Some(applied))
                }
                Err(_) => {
                    let source = DocumentSource::File {
                        path,
                        disk_hash: Some(read.disk_hash),
                    };
                    self.replace_with(Self::from_loaded(TextBuffer::load(read.bytes), source));
                    Ok(Some(Vec::new()))
                }
            },
            BufferState::ReadOnly(_) => {
                let source = DocumentSource::File {
                    path,
                    disk_hash: Some(read.disk_hash),
                };
                self.replace_with(Self::from_loaded(TextBuffer::load(read.bytes), source));
                Ok(Some(Vec::new()))
            }
        }
    }

    fn replace_with(&mut self, fresh: Self) {
        let mut changes = std::mem::take(&mut self.changes);
        changes.push(BufferChange::Replaced);
        *self = fresh;
        self.changes = changes;
    }

    pub fn take_changes(&mut self) -> Vec<BufferChange> {
        std::mem::take(&mut self.changes)
    }

    pub fn position(&self) -> ViewPosition {
        ViewPosition {
            cursor: self.cursor,
            goal_x: self.goal_x,
            scroll_y: self.scroll_y,
            followed: self.followed,
            edit_at_caret: self.edit_at_caret,
        }
    }

    pub fn swap_position(&mut self, other: &mut ViewPosition) {
        let mut current = self.position();
        std::mem::swap(&mut current, other);
        self.cursor = current.cursor;
        self.goal_x = current.goal_x;
        self.scroll_y = current.scroll_y;
        self.followed = current.followed;
        self.edit_at_caret = current.edit_at_caret;
    }

    pub fn carry_position(&self, position: ViewPosition, changes: &[BufferChange]) -> ViewPosition {
        if changes.is_empty() {
            return position;
        }
        let shape = position.cursor.shape;
        let Some(content) = self.content() else {
            return ViewPosition {
                cursor: CursorState {
                    selection: Selection::caret(0),
                    shape,
                },
                goal_x: None,
                scroll_y: 0.0,
                followed: None,
                edit_at_caret: false,
            };
        };
        if changes.contains(&BufferChange::Replaced) {
            return ViewPosition {
                cursor: CursorState {
                    selection: Selection::caret(initial_caret_offset(content, &self.document)),
                    shape,
                },
                goal_x: None,
                scroll_y: 0.0,
                followed: None,
                edit_at_caret: false,
            };
        }
        let mut anchor = position.cursor.selection.anchor;
        let mut head = position.cursor.selection.head;
        for change in changes {
            if let BufferChange::Edited(applied) = change {
                anchor = map_offset(applied, anchor, Bias::Before);
                head = map_offset(applied, head, Bias::Before);
            }
        }
        let cursor = CursorState {
            selection: Selection {
                anchor: snap_grapheme_back(content, anchor),
                head: snap_grapheme_back(content, head),
                kind: position.cursor.selection.kind,
            },
            shape,
        };
        ViewPosition {
            cursor,
            goal_x: None,
            scroll_y: position.scroll_y,
            followed: (position.followed == Some(position.cursor)).then_some(cursor),
            edit_at_caret: false,
        }
    }

    fn after_edit(&mut self, applied: &[AppliedEdit], caret: usize) {
        let before = self.cursor;
        self.reparse_after_edit(applied);
        let BufferState::Editable(buf) = &self.buffer else {
            return;
        };
        let snapped = snap_grapheme_back(buf, caret);
        self.cursor.selection = Selection::caret(snapped);
        self.goal_x = None;
        self.track_follow(applied, before);
    }

    fn track_follow(&mut self, applied: &[AppliedEdit], before: CursorState) {
        let BufferState::Editable(buf) = &self.buffer else {
            return;
        };
        let map =
            |offset: usize| snap_grapheme_back(buf, map_offset(applied, offset, Bias::Before));
        let carried = CursorState {
            selection: Selection {
                anchor: map(before.selection.anchor),
                head: map(before.selection.head),
                kind: before.selection.kind,
            },
            shape: before.shape,
        };
        if self.followed == Some(before) && carried == self.cursor {
            self.followed = Some(self.cursor);
        }
        if edits_touch_line_of(buf, applied, self.cursor.selection.head) {
            self.edit_at_caret = true;
        }
    }

    fn after_edit_preserving_selection(&mut self, applied: &[AppliedEdit]) {
        let before = self.cursor;
        self.reparse_after_edit(applied);
        let BufferState::Editable(buf) = &self.buffer else {
            return;
        };
        let anchor = snap_grapheme_back(
            buf,
            map_offset(applied, self.cursor.selection.anchor, Bias::Before),
        );
        let head = snap_grapheme_back(
            buf,
            map_offset(applied, self.cursor.selection.head, Bias::Before),
        );
        self.cursor.selection = Selection {
            anchor,
            head,
            kind: self.cursor.selection.kind,
        };
        self.goal_x = None;
        self.track_follow(applied, before);
    }

    fn reparse_after_edit(&mut self, applied: &[AppliedEdit]) {
        let BufferState::Editable(buf) = &self.buffer else {
            return;
        };
        self.changes.push(BufferChange::Edited(applied.to_vec()));
        let text = buf.text();
        self.document = if applied.len() == 1 {
            let edit = &applied[0];
            reparse(
                &self.document,
                &text,
                ParseEdit {
                    start: edit.replaced.start,
                    old_end: edit.replaced.end,
                    new_end: edit.inserted.end,
                },
            )
            .map_or_else(|_| parse(&text), |reparsed| reparsed.document)
        } else {
            parse(&text)
        };
    }
}

fn initial_caret_offset(content: &Content, document: &Document) -> usize {
    if let Some(first) = document.blocks().first()
        && matches!(first.kind(), BlockKind::Frontmatter(_))
    {
        return snap_grapheme_back(content, first.span().end);
    }
    0
}

fn edits_touch_line_of(content: &Content, applied: &[AppliedEdit], offset: usize) -> bool {
    let line_of = |at: usize| content.line_column(at).map(|(line, _)| line).ok();
    let Some(caret_line) = line_of(offset) else {
        return false;
    };
    applied.iter().enumerate().any(|(idx, edit)| {
        let later = &applied[idx + 1..];
        let start = line_of(map_offset(later, edit.inserted.start, Bias::Before));
        let end = line_of(map_offset(later, edit.inserted.end, Bias::After));
        matches!((start, end), (Some(s), Some(e)) if s <= caret_line && caret_line <= e)
    })
}

fn earliest_changed_start(applied: &[AppliedEdit], fallback: usize) -> usize {
    if applied.is_empty() {
        return fallback;
    }
    applied
        .iter()
        .enumerate()
        .map(|(idx, edit)| map_offset(&applied[idx + 1..], edit.inserted.start, Bias::Before))
        .min()
        .unwrap_or(fallback)
}

fn snap_char_back(content: &Content, offset: usize) -> usize {
    let mut off = offset.min(content.len_bytes());
    while off > 0 && !content.is_char_boundary(off) {
        off -= 1;
    }
    off
}

pub fn snap_grapheme_back(content: &Content, offset: usize) -> usize {
    let off = snap_char_back(content, offset);
    if content.is_grapheme_boundary(off) {
        off
    } else {
        content
            .prev_grapheme_boundary(off)
            .ok()
            .flatten()
            .unwrap_or(0)
    }
}

fn is_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

fn snap_str_char_back(text: &str, offset: usize) -> usize {
    let mut off = offset.min(text.len());
    while off > 0 && !text.is_char_boundary(off) {
        off -= 1;
    }
    off
}

fn prev_word_boundary(text: &str, offset: usize) -> usize {
    let start = snap_str_char_back(text, offset);
    let slice = &text[..start];
    let mut iter = slice.char_indices().rev().peekable();
    while let Some(&(_, ch)) = iter.peek() {
        if ch.is_whitespace() {
            iter.next();
        } else {
            break;
        }
    }
    let Some(&(last_idx, last_ch)) = iter.peek() else {
        return 0;
    };
    let word_kind = is_word_char(last_ch);
    let mut boundary = last_idx;
    for (idx, ch) in iter {
        if is_word_char(ch) == word_kind && !ch.is_whitespace() {
            boundary = idx;
        } else {
            break;
        }
    }
    boundary
}

fn next_word_boundary(text: &str, offset: usize) -> usize {
    let start = snap_str_char_back(text, offset);
    let slice = &text[start..];
    let mut iter = slice.char_indices().peekable();
    while let Some(&(_, ch)) = iter.peek() {
        if ch.is_whitespace() {
            iter.next();
        } else {
            break;
        }
    }
    let Some(&(_, first_ch)) = iter.peek() else {
        return text.len();
    };
    let word_kind = is_word_char(first_ch);
    for (idx, ch) in iter {
        if is_word_char(ch) != word_kind || ch.is_whitespace() {
            return start + idx;
        }
    }
    text.len()
}

fn has_surrounding_marker(text: &str, start: usize, end: usize, marker: &str) -> bool {
    let m = marker.len();
    if start < m || end + m > text.len() {
        return false;
    }
    if text.get(start - m..start) != Some(marker) || text.get(end..end + m) != Some(marker) {
        return false;
    }
    if marker == "*" {
        let double_before = start >= 2 && text.get(start - 2..start) == Some("**");
        let double_after = end + 2 <= text.len() && text.get(end..end + 2) == Some("**");
        if double_before && double_after {
            let triple_before = start >= 3 && text.get(start - 3..start) == Some("***");
            let triple_after = end + 3 <= text.len() && text.get(end..end + 3) == Some("***");
            return triple_before && triple_after;
        }
    }
    true
}

fn has_inner_marker(selected: &str, marker: &str) -> bool {
    let m = marker.len();
    if selected.len() < 2 * m || !selected.starts_with(marker) || !selected.ends_with(marker) {
        return false;
    }
    if marker == "*"
        && selected.starts_with("**")
        && selected.ends_with("**")
        && !(selected.starts_with("***") && selected.ends_with("***"))
    {
        return false;
    }
    true
}

fn word_range_at(text: &str, pos: usize) -> Option<(usize, usize)> {
    let pos = snap_str_char_back(text, pos);
    let before_is_word = text[..pos].chars().next_back().is_some_and(is_word_char);
    let after_is_word = text[pos..].chars().next().is_some_and(is_word_char);
    if !before_is_word && !after_is_word {
        return None;
    }
    let mut start = pos;
    for (idx, ch) in text[..pos].char_indices().rev() {
        if is_word_char(ch) {
            start = idx;
        } else {
            break;
        }
    }
    let mut end = pos;
    for (rel, ch) in text[pos..].char_indices() {
        if is_word_char(ch) {
            end = pos + rel + ch.len_utf8();
        } else {
            break;
        }
    }
    (start < end).then_some((start, end))
}

const DRAFT_MAX_STEM_CHARS: usize = 60;

fn skip_leading_frontmatter(text: &str) -> &str {
    let mut lines = text.split_inclusive('\n');
    let Some(first) = lines.next() else {
        return text;
    };
    if first.trim_end_matches(['\r', '\n']) != "---" {
        return text;
    }
    let mut consumed = first.len();
    for line in lines {
        consumed += line.len();
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed == "---" || trimmed == "..." {
            return &text[consumed..];
        }
    }
    text
}

fn extract_atx_heading(line: &str) -> Option<&str> {
    let trimmed_start = line.trim_start_matches(' ');
    if line.len() - trimmed_start.len() > 3 {
        return None;
    }
    let hashes = trimmed_start.bytes().take_while(|&b| b == b'#').count();
    if hashes == 0 || hashes > 6 {
        return None;
    }
    let rest = &trimmed_start[hashes..];
    if !rest.is_empty() && !rest.starts_with([' ', '\t']) {
        return None;
    }
    let rest = rest.trim();
    let without_closing = rest.trim_end_matches('#');
    let content = if without_closing.len() < rest.len()
        && (without_closing.is_empty() || without_closing.ends_with([' ', '\t']))
    {
        without_closing.trim()
    } else {
        rest
    };
    (!content.is_empty()).then_some(content)
}

fn sanitize_draft_stem(raw: &str) -> String {
    let filtered: String = raw
        .chars()
        .filter(|&c| {
            !matches!(c, '/' | '\\' | ':' | '*' | '?' | '"' | '<' | '>' | '|') && !c.is_control()
        })
        .collect();
    let collapsed = filtered.split_whitespace().collect::<Vec<_>>().join(" ");
    let trimmed = collapsed.trim_matches(['.', ' ']);
    let trimmed_bytes = trimmed.as_bytes();
    let without_ext = if trimmed_bytes
        .len()
        .checked_sub(3)
        .and_then(|start| trimmed_bytes.get(start..))
        .is_some_and(|tail| tail.eq_ignore_ascii_case(b".md"))
    {
        trimmed[..trimmed.len() - 3].trim_end_matches(['.', ' '])
    } else {
        trimmed
    };
    let capped: String = without_ext.chars().take(DRAFT_MAX_STEM_CHARS).collect();
    let final_stem = capped.trim_matches(['.', ' ']);
    if final_stem.is_empty() {
        "Untitled".to_owned()
    } else {
        final_stem.to_owned()
    }
}

pub fn derive_draft_stem(text: &str) -> String {
    if text.trim().is_empty() {
        return "Untitled".to_owned();
    }
    let body = skip_leading_frontmatter(text);
    for line in body.lines() {
        if let Some(heading) = extract_atx_heading(line) {
            return sanitize_draft_stem(heading);
        }
    }
    for line in body.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            return sanitize_draft_stem(trimmed);
        }
    }
    "Untitled".to_owned()
}

fn draft_filename_for_attempt(stem: &str, attempt: usize) -> String {
    if attempt <= 1 {
        format!("{stem}.md")
    } else {
        format!("{stem} {attempt}.md")
    }
}

fn next_draft_attempt(target_dir: &Path, stem: &str) -> usize {
    let mut existing = std::collections::HashSet::new();
    if let Ok(entries) = std::fs::read_dir(target_dir) {
        for entry in entries.flatten() {
            existing.insert(entry.file_name().to_string_lossy().to_lowercase());
        }
    }
    let mut attempt = 1usize;
    loop {
        let candidate = draft_filename_for_attempt(stem, attempt);
        if !existing.contains(&candidate.to_lowercase()) {
            return attempt;
        }
        attempt += 1;
    }
}

pub fn resolve_draft_save_path(target_dir: &Path, text: &str) -> PathBuf {
    let stem = derive_draft_stem(text);
    let attempt = next_draft_attempt(target_dir, &stem);
    target_dir.join(draft_filename_for_attempt(&stem, attempt))
}
