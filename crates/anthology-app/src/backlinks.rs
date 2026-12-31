use std::fmt;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use anthology_vault::vault_index::VaultIndex;

use crate::vault::VaultSource;

const SNIPPET_CONTEXT_CHARS: usize = 36;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BacklinkEntry {
    pub source_path: PathBuf,
    pub source_display: String,
    pub source_title: String,
    pub source_folder: String,
    pub label: String,
    pub line: usize,
    pub byte_offset: usize,
    pub snippet: String,
    pub highlight: Range<usize>,
}

fn note_title_and_folder(rel_path: &Path) -> (String, String) {
    let title = match rel_path.file_name() {
        Some(name) => {
            let name = name.to_string_lossy();
            name.strip_suffix(".md").unwrap_or(&name).to_owned()
        }
        None => rel_path.to_string_lossy().into_owned(),
    };
    let folder = rel_path
        .parent()
        .map(|parent| parent.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    (title, folder)
}

fn line_info_for_offset(body: &str, offset: usize) -> (usize, Range<usize>) {
    let mut line_start = 0usize;
    for (line_no, raw_line) in (1usize..).zip(body.split_inclusive('\n')) {
        let line_end = line_start + raw_line.len();
        if offset < line_end || line_end == body.len() {
            let trimmed_len = raw_line.trim_end_matches(['\r', '\n']).len();
            return (line_no, line_start..line_start + trimmed_len);
        }
        line_start = line_end;
    }
    (1, 0..body.len())
}

fn char_to_byte(text: &str, char_index: usize) -> usize {
    text.char_indices()
        .nth(char_index)
        .map_or(text.len(), |(byte_idx, _)| byte_idx)
}

fn build_snippet(line: &str, range: Range<usize>) -> (String, Range<usize>) {
    let start = range.start.min(line.len());
    let end = range.end.min(line.len()).max(start);
    let start_char = line[..start].chars().count();
    let end_char = line[..end].chars().count();
    let total_chars = line.chars().count();

    let window_start = start_char.saturating_sub(SNIPPET_CONTEXT_CHARS);
    let window_end = (end_char + SNIPPET_CONTEXT_CHARS).min(total_chars);

    let start_byte = char_to_byte(line, window_start);
    let end_byte = char_to_byte(line, window_end);
    let slice = &line[start_byte..end_byte];

    let mut snippet = String::new();
    let mut shift = 0usize;
    if window_start > 0 {
        snippet.push('\u{2026}');
        shift = '\u{2026}'.len_utf8();
    }
    snippet.push_str(slice);
    if window_end < total_chars {
        snippet.push('\u{2026}');
    }

    let hl_start = shift + start.saturating_sub(start_byte);
    let hl_end = shift + end.saturating_sub(start_byte);
    (snippet, hl_start..hl_end)
}

#[derive(Clone)]
pub struct VaultBacklinksIndex {
    index: Arc<Mutex<VaultIndex>>,
}

impl fmt::Debug for VaultBacklinksIndex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VaultBacklinksIndex").finish()
    }
}

impl VaultBacklinksIndex {
    pub fn from_shared(index: Arc<Mutex<VaultIndex>>) -> Self {
        Self { index }
    }

    pub fn empty() -> Self {
        let index = VaultIndex::open_in_memory().expect("in-memory vault index");
        Self::from_shared(Arc::new(Mutex::new(index)))
    }

    pub fn build_for_vault(vault: &dyn VaultSource) -> Self {
        Self::build_for_vault_root(vault.root())
    }

    pub fn build_for_vault_root(root: &Path) -> Self {
        let Ok(mut index) = VaultIndex::open_in_memory() else {
            return Self::empty();
        };
        if index.sync_vault_root(root).is_err() {
            return Self::empty();
        }
        Self::from_shared(Arc::new(Mutex::new(index)))
    }

    pub fn upsert_file_text(&mut self, rel_path: &Path, body: &str) {
        if let Ok(mut guard) = self.index.lock() {
            let _ = guard.upsert_file_text(rel_path, body);
        }
    }

    pub fn upsert_file_from_disk(&mut self, rel_path: &Path, full_path: &Path) {
        if let Ok(mut guard) = self.index.lock() {
            let _ = guard.upsert_file_from_disk(rel_path, full_path);
        }
    }

    pub fn remove_file(&mut self, rel_path: &Path) {
        if let Ok(mut guard) = self.index.lock() {
            let _ = guard.remove_file(rel_path);
        }
    }

    pub fn backlinks_for(&self, target_rel_path: &Path) -> Vec<BacklinkEntry> {
        let Ok(guard) = self.index.lock() else {
            return Vec::new();
        };
        let Ok(rows) = guard.backlinks_with_body(target_rel_path) else {
            return Vec::new();
        };
        drop(guard);

        let mut entries = Vec::with_capacity(rows.len());
        for (backlink, body) in rows {
            let source_buf = PathBuf::from(&backlink.source_path);
            let (source_title, source_folder) = note_title_and_folder(&source_buf);
            let (line, line_range) = line_info_for_offset(&body, backlink.byte_start);
            let line_text = &body[line_range.clone()];
            let rel_start = backlink.byte_start.saturating_sub(line_range.start);
            let rel_end = backlink
                .byte_end
                .saturating_sub(line_range.start)
                .min(line_text.len());
            let (snippet, highlight) = build_snippet(line_text, rel_start..rel_end);
            entries.push(BacklinkEntry {
                source_path: source_buf,
                source_display: backlink.source_path,
                source_title,
                source_folder,
                label: backlink.label,
                line,
                byte_offset: backlink.byte_start,
                snippet,
                highlight,
            });
        }
        entries
    }
}

#[derive(Debug, Clone, Default)]
pub struct BacklinksPanelState {
    target_path: Option<PathBuf>,
    entries: Vec<BacklinkEntry>,
    selected: usize,
}

impl BacklinksPanelState {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn target_path(&self) -> Option<&Path> {
        self.target_path.as_deref()
    }

    pub fn entries(&self) -> &[BacklinkEntry] {
        &self.entries
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_entry(&self) -> Option<&BacklinkEntry> {
        self.entries.get(self.selected)
    }

    pub fn refresh(&mut self, target_rel_path: Option<&Path>, index: Option<&VaultBacklinksIndex>) {
        self.target_path = target_rel_path.map(Path::to_path_buf);
        self.entries = match (target_rel_path, index) {
            (Some(target), Some(index)) => index.backlinks_for(target),
            _ => Vec::new(),
        };
        if self.entries.is_empty() {
            self.selected = 0;
        } else if self.selected >= self.entries.len() {
            self.selected = self.entries.len() - 1;
        }
    }

    pub fn move_up(&mut self) {
        if self.entries.is_empty() {
            self.selected = 0;
            return;
        }
        self.selected = self.selected.saturating_sub(1);
    }

    pub fn move_down(&mut self) {
        if self.entries.is_empty() {
            self.selected = 0;
            return;
        }
        if self.selected + 1 < self.entries.len() {
            self.selected += 1;
        }
    }

    pub fn select_first(&mut self) {
        self.selected = 0;
    }

    pub fn select_last(&mut self) {
        self.selected = self.entries.len().saturating_sub(1);
    }

    pub fn select(&mut self, index: usize) -> bool {
        if index < self.entries.len() {
            self.selected = index;
            true
        } else {
            false
        }
    }
}
