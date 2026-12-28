use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;
use std::path::{Path, PathBuf};

use anthology_parse::{Inline, parse};
use anthology_vault::disk_guard::read_guarded;
use anthology_vault::links::{FilePath, FileSet, Volume};

use crate::fuzzy_finder::collect_vault_notes;
use crate::vault::{DiskVault, VaultSource};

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

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedNoteLink {
    target_raw: Vec<u8>,
    label: String,
    line: usize,
    byte_offset: usize,
    snippet: String,
    highlight: Range<usize>,
}

fn normalized_file_path(rel_path: &Path) -> Option<FilePath> {
    let raw = rel_path.to_string_lossy().replace('\\', "/");
    let trimmed = raw.trim_start_matches("./");
    FilePath::new(trimmed).ok()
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

fn parse_note_links(body: &str) -> Vec<ParsedNoteLink> {
    let document = parse(body);
    let mut links = Vec::new();
    for block in document.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Link {
                    span,
                    label,
                    target,
                    ..
                } = inline
                    && let Some(raw_target) = target.slice(body)
                {
                    let label_text = label.slice(body).unwrap_or("").to_owned();
                    let (line, line_range) = line_info_for_offset(body, span.start);
                    let line_text = &body[line_range.clone()];
                    let rel_start = span.start.saturating_sub(line_range.start);
                    let rel_end = span
                        .end
                        .saturating_sub(line_range.start)
                        .min(line_text.len());
                    let (snippet, highlight) = build_snippet(line_text, rel_start..rel_end);
                    links.push(ParsedNoteLink {
                        target_raw: raw_target.as_bytes().to_vec(),
                        label: label_text,
                        line,
                        byte_offset: span.start,
                        snippet,
                        highlight,
                    });
                }
            }
        }
    }
    links
}

fn read_note_text(full_path: &Path) -> Option<String> {
    let read = read_guarded(full_path).ok()?;
    let raw = read
        .bytes
        .strip_prefix(&[0xEF, 0xBB, 0xBF])
        .unwrap_or(read.bytes.as_slice());
    std::str::from_utf8(raw).ok().map(str::to_owned)
}

#[derive(Debug, Clone)]
pub struct VaultBacklinksIndex {
    volume: Volume,
    files: BTreeMap<FilePath, Vec<ParsedNoteLink>>,
    file_set: FileSet,
    inbound: HashMap<FilePath, BTreeSet<FilePath>>,
}

impl VaultBacklinksIndex {
    pub fn empty() -> Self {
        let volume = Volume {
            case_sensitive: false,
        };
        Self {
            volume,
            files: BTreeMap::new(),
            file_set: FileSet::new(volume, std::iter::empty()),
            inbound: HashMap::new(),
        }
    }

    pub fn build_for_vault(vault: &dyn VaultSource) -> Self {
        let mut index = Self::empty();
        for entry in collect_vault_notes(vault) {
            let full_path = vault.root().join(&entry.path);
            if let Some(body) = read_note_text(&full_path)
                && let Some(path) = normalized_file_path(&entry.path)
            {
                index.files.insert(path, parse_note_links(&body));
            }
        }
        index.rebuild_file_set();
        index
    }

    pub fn build_for_vault_root(root: &Path) -> Self {
        match DiskVault::open(root) {
            Ok(vault) => Self::build_for_vault(&vault),
            Err(_) => Self::empty(),
        }
    }

    pub fn upsert_file_text(&mut self, rel_path: &Path, body: &str) {
        let Some(path) = normalized_file_path(rel_path) else {
            return;
        };
        let links = parse_note_links(body);
        if let Some(existing) = self.canonical_key(&path) {
            self.remove_source_from_inbound(&existing);
            self.files.insert(existing.clone(), links);
            self.add_source_to_inbound(&existing);
        } else {
            self.files.insert(path, links);
            self.rebuild_file_set();
        }
    }

    pub fn upsert_file_from_disk(&mut self, rel_path: &Path, full_path: &Path) {
        if let Some(body) = read_note_text(full_path) {
            self.upsert_file_text(rel_path, &body);
        } else {
            self.remove_file(rel_path);
        }
    }

    pub fn remove_file(&mut self, rel_path: &Path) {
        if let Some(path) = normalized_file_path(rel_path)
            && let Some(existing) = self.canonical_key(&path)
            && self.files.remove(&existing).is_some()
        {
            self.rebuild_file_set();
        }
    }

    pub fn backlinks_for(&self, target_rel_path: &Path) -> Vec<BacklinkEntry> {
        let Some(raw_target) = normalized_file_path(target_rel_path) else {
            return Vec::new();
        };
        let Some(target) = self.canonical_key(&raw_target) else {
            return Vec::new();
        };
        let Some(sources) = self.inbound.get(&target) else {
            return Vec::new();
        };
        let mut entries = Vec::new();
        for source_path in sources {
            let Some(links) = self.files.get(source_path) else {
                continue;
            };
            let source_buf = PathBuf::from(source_path.as_str());
            let (source_title, source_folder) = note_title_and_folder(&source_buf);
            for link in links {
                if self
                    .file_set
                    .resolve(source_path, &link.target_raw)
                    .as_ref()
                    == Some(&target)
                {
                    entries.push(BacklinkEntry {
                        source_path: source_buf.clone(),
                        source_display: source_path.as_str().to_owned(),
                        source_title: source_title.clone(),
                        source_folder: source_folder.clone(),
                        label: link.label.clone(),
                        line: link.line,
                        byte_offset: link.byte_offset,
                        snippet: link.snippet.clone(),
                        highlight: link.highlight.clone(),
                    });
                }
            }
        }
        entries
    }

    fn canonical_key(&self, path: &FilePath) -> Option<FilePath> {
        if self.files.contains_key(path) {
            return Some(path.clone());
        }
        let wanted = self.volume.key(path.as_str());
        self.files
            .keys()
            .find(|existing| self.volume.key(existing.as_str()) == wanted)
            .cloned()
    }

    fn remove_source_from_inbound(&mut self, source_path: &FilePath) {
        let Some(old_links) = self.files.get(source_path) else {
            return;
        };
        for link in old_links {
            if let Some(target) = self.file_set.resolve(source_path, &link.target_raw)
                && let Some(sources) = self.inbound.get_mut(&target)
            {
                sources.remove(source_path);
                if sources.is_empty() {
                    self.inbound.remove(&target);
                }
            }
        }
    }

    fn add_source_to_inbound(&mut self, source_path: &FilePath) {
        let Some(links) = self.files.get(source_path) else {
            return;
        };
        for link in links {
            if let Some(target) = self.file_set.resolve(source_path, &link.target_raw) {
                self.inbound
                    .entry(target)
                    .or_default()
                    .insert(source_path.clone());
            }
        }
    }

    fn rebuild_file_set(&mut self) {
        self.file_set = FileSet::new(self.volume, self.files.keys().cloned());
        self.inbound.clear();
        for (source_path, links) in &self.files {
            for link in links {
                if let Some(target) = self.file_set.resolve(source_path, &link.target_raw) {
                    self.inbound
                        .entry(target)
                        .or_default()
                        .insert(source_path.clone());
                }
            }
        }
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
