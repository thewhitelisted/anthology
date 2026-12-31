use std::collections::HashSet;
use std::fmt;
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use anthology_parse::{BlockKind, Document, Inline};
use anthology_text::{Loaded, TextBuffer};
use anthology_vault::exclusive_move::{MoveError, move_without_overwriting};
use anthology_vault::links::{
    Change, FilePath, FileSet, IndexState, Move, Note, Volume, link_spans, rewrite_vault,
    target_for,
};
use anthology_vault::watcher::{is_hidden, is_vault_relative};

use crate::fuzzy_finder::{
    FileEntry, FileMatch, collect_vault_notes, is_markdown_path, rank_files,
};
use crate::vault::VaultSource;

pub const MAX_FILENAME_BYTES: usize = 255;
pub const LINK_PICKER_W: f32 = 360.0;
pub const LINK_PICKER_ROW_H: f32 = 30.0;
pub const LINK_PICKER_MAX_ROWS: usize = 6;

fn trim_dots_and_spaces(s: &str) -> &str {
    s.trim_matches(['.', ' '])
}

fn trim_end_dots_and_spaces(s: &str) -> &str {
    s.trim_end_matches(['.', ' '])
}

fn truncate_grapheme_safe(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes.min(s.len());
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    let Loaded::Editable(buf) = TextBuffer::load(s.as_bytes().to_vec()) else {
        return &s[..end];
    };
    if buf.is_grapheme_boundary(end) {
        return &s[..end];
    }
    let snapped = buf.prev_grapheme_boundary(end).ok().flatten().unwrap_or(0);
    &s[..snapped]
}

pub fn sanitize_note_stem(raw: &str, suffix_bytes: usize) -> String {
    let cleaned: String = raw
        .chars()
        .filter(|&c| c != '/' && c != ':' && !c.is_control())
        .collect();
    let trimmed = trim_dots_and_spaces(&cleaned);
    let trimmed_bytes = trimmed.as_bytes();
    let without_ext = if trimmed_bytes
        .len()
        .checked_sub(3)
        .and_then(|start| trimmed_bytes.get(start..))
        .is_some_and(|tail| tail.eq_ignore_ascii_case(b".md"))
    {
        trim_end_dots_and_spaces(&trimmed[..trimmed.len() - 3])
    } else {
        trimmed
    };
    let budget = MAX_FILENAME_BYTES.saturating_sub(3 + suffix_bytes);
    let truncated = truncate_grapheme_safe(without_ext, budget);
    let final_stem = trim_end_dots_and_spaces(truncated);
    if final_stem.is_empty() {
        "Untitled".to_owned()
    } else {
        final_stem.to_owned()
    }
}

fn existing_folder_keys(folder_abs: &Path, volume: Volume) -> HashSet<String> {
    let mut keys = HashSet::new();
    let Ok(entries) = fs::read_dir(folder_abs) else {
        return keys;
    };
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        keys.insert(volume.key(&name));
    }
    keys
}

pub fn preview_new_note_rel_path(folder_abs: &Path, folder_rel: &Path, raw_title: &str) -> PathBuf {
    let volume = Volume {
        case_sensitive: false,
    };
    let existing = existing_folder_keys(folder_abs, volume);
    let mut attempt: usize = 1;
    loop {
        let suffix = if attempt == 1 {
            String::new()
        } else {
            format!(" {attempt}")
        };
        let stem = sanitize_note_stem(raw_title, suffix.len());
        let file_name = format!("{stem}{suffix}.md");
        if !existing.contains(&volume.key(&file_name)) {
            return if folder_rel.as_os_str().is_empty() {
                PathBuf::from(file_name)
            } else {
                folder_rel.join(file_name)
            };
        }
        attempt += 1;
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CreatedNote {
    pub rel_path: PathBuf,
    pub abs_path: PathBuf,
    pub title: String,
}

pub fn create_note_in_folder(
    vault_root: &Path,
    folder_rel: &Path,
    raw_title: &str,
) -> io::Result<CreatedNote> {
    if !folder_rel.as_os_str().is_empty()
        && (!is_vault_relative(folder_rel) || is_hidden(folder_rel))
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "folder must be a visible vault-relative path",
        ));
    }
    let folder_abs = if folder_rel.as_os_str().is_empty() {
        vault_root.to_path_buf()
    } else {
        vault_root.join(folder_rel)
    };
    fs::create_dir_all(&folder_abs)?;

    let volume = Volume {
        case_sensitive: false,
    };
    let existing = existing_folder_keys(&folder_abs, volume);
    let heading = raw_title.trim();
    let heading = if heading.is_empty() {
        "Untitled"
    } else {
        heading
    };
    let body = format!("# {heading}\n\n");

    let mut attempt: usize = 1;
    loop {
        let suffix = if attempt == 1 {
            String::new()
        } else {
            format!(" {attempt}")
        };
        let stem = sanitize_note_stem(raw_title, suffix.len());
        let file_name = format!("{stem}{suffix}.md");
        if existing.contains(&volume.key(&file_name)) {
            attempt += 1;
            continue;
        }
        let abs_path = folder_abs.join(&file_name);
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&abs_path)
        {
            Ok(mut file) => {
                file.write_all(body.as_bytes())?;
                let rel_path = if folder_rel.as_os_str().is_empty() {
                    PathBuf::from(&file_name)
                } else {
                    folder_rel.join(&file_name)
                };
                let title = format!("{stem}{suffix}");
                return Ok(CreatedNote {
                    rel_path,
                    abs_path,
                    title,
                });
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                attempt += 1;
            }
            Err(err) => return Err(err),
        }
    }
}

pub fn escape_link_label(label: &str) -> String {
    let mut out = String::with_capacity(label.len());
    for ch in label.chars() {
        if matches!(ch, '\\' | '[' | ']') {
            out.push('\\');
        }
        out.push(ch);
    }
    out
}

pub fn detect_url(input: &str) -> Option<String> {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return None;
    }
    let bytes = trimmed.as_bytes();
    if bytes
        .get(..4)
        .is_some_and(|head| head.eq_ignore_ascii_case(b"www."))
    {
        return Some(format!("https://{trimmed}"));
    }
    if bytes.first().is_some_and(u8::is_ascii_alphabetic) {
        let colon = bytes
            .iter()
            .position(|b| !(b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.')));
        if let Some(pos) = colon
            && bytes.get(pos) == Some(&b':')
            && pos + 1 < bytes.len()
        {
            let rest = &trimmed[pos + 1..];
            let is_known_opaque = trimmed[..pos].eq_ignore_ascii_case("mailto")
                || trimmed[..pos].eq_ignore_ascii_case("tel");
            if rest.starts_with("//") || (is_known_opaque && !rest.starts_with(char::is_whitespace))
            {
                return Some(trimmed.to_owned());
            }
        }
    }
    None
}

pub fn format_url_link(url: &str, label: Option<&str>) -> String {
    let label_text = label.filter(|s| !s.is_empty()).unwrap_or(url);
    let escaped = escape_link_label(label_text);
    if url.contains(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | '<' | '>')) {
        format!("[{escaped}](<{url}>)")
    } else {
        format!("[{escaped}]({url})")
    }
}

pub fn format_note_link(current_note_rel: Option<&Path>, target_rel: &Path, label: &str) -> String {
    let target_str = target_rel.to_string_lossy().replace('\\', "/");
    let rel_target = match (
        current_note_rel.and_then(|p| FilePath::new(&p.to_string_lossy().replace('\\', "/")).ok()),
        FilePath::new(&target_str).ok(),
    ) {
        (Some(from_fp), Some(to_fp)) => target_for(&from_fp, &to_fp),
        (None, Some(to_fp)) => {
            let root_dummy = FilePath::new("__root__.md").expect("valid dummy path");
            target_for(&root_dummy, &to_fp)
        }
        _ => target_str,
    };
    format!("[{}](<{rel_target}>)", escape_link_label(label))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExistingLink {
    pub outer: Range<usize>,
    pub label: String,
    pub target: String,
}

pub fn find_link_at_caret(text: &str, doc: &Document, caret: usize) -> Option<ExistingLink> {
    for block in doc.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Link {
                    span,
                    image: false,
                    label,
                    target,
                    ..
                } = inline
                    && span.start <= caret
                    && caret <= span.end
                {
                    let label_str = text.get(label.start..label.end)?.to_owned();
                    let target_str = text.get(target.start..target.end)?.to_owned();
                    return Some(ExistingLink {
                        outer: span.start..span.end,
                        label: label_str,
                        target: target_str,
                    });
                }
            }
        }
    }
    None
}

pub fn is_external_url(target: &str) -> bool {
    let trimmed = target.trim();
    trimmed.starts_with("http://")
        || trimmed.starts_with("https://")
        || trimmed.starts_with("mailto:")
}

pub fn find_external_url_at_caret(text: &str, doc: &Document, caret: usize) -> Option<String> {
    for block in doc.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                match inline {
                    Inline::Link {
                        span,
                        image: false,
                        target,
                        ..
                    } if span.start <= caret && caret <= span.end => {
                        let raw = text.get(target.start..target.end)?.trim();
                        if is_external_url(raw) {
                            return Some(raw.to_owned());
                        }
                    }
                    Inline::Autolink { span, target }
                        if span.start <= caret && caret <= span.end =>
                    {
                        let raw = text.get(target.start..target.end)?.trim();
                        if is_external_url(raw) {
                            return Some(raw.to_owned());
                        }
                    }
                    Inline::EmailAutolink { span, address }
                        if span.start <= caret && caret <= span.end =>
                    {
                        let raw = text.get(address.start..address.end)?.trim();
                        if !raw.is_empty() {
                            return Some(format!("mailto:{raw}"));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkDestination {
    External(String),
    Note(String),
}

impl LinkDestination {
    pub fn display_target(&self) -> &str {
        match self {
            Self::External(url) => url.as_str(),
            Self::Note(target) => target.as_str(),
        }
    }

    pub fn hover_hint(&self) -> String {
        match self {
            Self::External(url) => format!("{url}  \u{00B7}  \u{2318} click to open"),
            Self::Note(target) => {
                format!(
                    "{target}  \u{00B7}  \u{2318} click to open \u{00B7} \u{2318}\u{21E7} split"
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLinkAt {
    pub span: Range<usize>,
    pub destination: LinkDestination,
}

pub fn find_any_link_at(text: &str, doc: &Document, offset: usize) -> Option<ResolvedLinkAt> {
    if offset >= text.len() {
        return None;
    }
    for block in doc.blocks() {
        let block_span = block.span();
        if offset < block_span.start || offset >= block_span.end {
            continue;
        }
        if matches!(
            block.kind(),
            BlockKind::FencedCode { .. }
                | BlockKind::DisplayMath { .. }
                | BlockKind::Frontmatter(_)
                | BlockKind::Html
        ) {
            return None;
        }
        for node in block.nodes() {
            for inline in &node.inlines {
                match inline {
                    Inline::Code { span, .. } if span.start <= offset && offset < span.end => {
                        return None;
                    }
                    Inline::Link {
                        span,
                        image: false,
                        target,
                        ..
                    } if span.start <= offset && offset < span.end => {
                        let raw = text.get(target.start..target.end)?.trim();
                        if raw.is_empty() {
                            return None;
                        }
                        let destination = if is_external_url(raw) {
                            LinkDestination::External(raw.to_owned())
                        } else {
                            LinkDestination::Note(raw.to_owned())
                        };
                        return Some(ResolvedLinkAt {
                            span: span.start..span.end,
                            destination,
                        });
                    }
                    Inline::Autolink { span, target }
                        if span.start <= offset && offset < span.end =>
                    {
                        let raw = text.get(target.start..target.end)?.trim();
                        if is_external_url(raw) {
                            return Some(ResolvedLinkAt {
                                span: span.start..span.end,
                                destination: LinkDestination::External(raw.to_owned()),
                            });
                        }
                    }
                    Inline::EmailAutolink { span, address }
                        if span.start <= offset && offset < span.end =>
                    {
                        let raw = text.get(address.start..address.end)?.trim();
                        if !raw.is_empty() {
                            return Some(ResolvedLinkAt {
                                span: span.start..span.end,
                                destination: LinkDestination::External(format!("mailto:{raw}")),
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    find_wikilink_at(text, offset)
}

fn find_wikilink_at(text: &str, offset: usize) -> Option<ResolvedLinkAt> {
    if offset >= text.len() {
        return None;
    }
    let line_start = text[..offset].rfind('\n').map_or(0, |i| i + 1);
    let line_end = text[offset..].find('\n').map_or(text.len(), |i| offset + i);
    let line = &text[line_start..line_end];
    let rel = offset - line_start;
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i + 3 < bytes.len() {
        if bytes[i] == b'[' && bytes[i + 1] == b'[' {
            let content_start = i + 2;
            let mut j = content_start;
            while j + 1 < bytes.len() {
                if bytes[j] == b']' && bytes[j + 1] == b']' {
                    let close_end = j + 2;
                    if rel >= i && rel < close_end {
                        let inner = line[content_start..j].trim();
                        let target = inner.split('|').next().unwrap_or("").trim();
                        if !target.is_empty() && !target.contains('[') && !target.contains(']') {
                            let destination = if is_external_url(target) {
                                LinkDestination::External(target.to_owned())
                            } else {
                                LinkDestination::Note(target.to_owned())
                            };
                            return Some(ResolvedLinkAt {
                                span: (line_start + i)..(line_start + close_end),
                                destination,
                            });
                        }
                    }
                    i = close_end;
                    break;
                }
                if bytes[j] == b'[' {
                    i = j;
                    break;
                }
                j += 1;
            }
            if j + 1 >= bytes.len() {
                break;
            }
        } else {
            i += 1;
        }
    }
    None
}

pub fn resolve_ex_edit_path(
    vault_root: &Path,
    current_note: Option<&Path>,
    raw: &str,
) -> Result<PathBuf, String> {
    let trimmed = raw.trim().replace('\\', "/");
    if trimmed.is_empty() {
        return Err("path cannot be empty".to_owned());
    }
    if trimmed.starts_with('/') {
        return Err("path must be vault-relative".to_owned());
    }
    let canon_root = fs::canonicalize(vault_root).unwrap_or_else(|_| vault_root.to_path_buf());
    let base_rel = if trimmed.starts_with("./") || trimmed.starts_with("../") {
        current_note
            .and_then(|note| {
                let canon_note = fs::canonicalize(note).unwrap_or_else(|_| note.to_path_buf());
                canon_note
                    .strip_prefix(&canon_root)
                    .ok()
                    .and_then(Path::parent)
                    .map(Path::to_path_buf)
            })
            .unwrap_or_default()
    } else {
        PathBuf::new()
    };

    let mut stack: Vec<String> = base_rel
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => Some(s.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    for seg in trimmed.split('/') {
        match seg {
            "" | "." => continue,
            ".." => {
                if stack.pop().is_none() {
                    return Err("path escapes vault".to_owned());
                }
            }
            part => {
                if part.starts_with('.') {
                    return Err("hidden or internal paths are not allowed".to_owned());
                }
                stack.push(part.to_owned());
            }
        }
    }
    if stack.is_empty() {
        return Err("path cannot be empty".to_owned());
    }
    let rel: PathBuf = stack.iter().collect();
    if !is_markdown_path(&rel) {
        return Err("only .md notes are supported".to_owned());
    }
    let full = canon_root.join(&rel);
    if let Ok(meta) = fs::symlink_metadata(&full)
        && meta.file_type().is_symlink()
    {
        let target = fs::canonicalize(&full).map_err(|_| "path escapes vault".to_owned())?;
        if !target.starts_with(&canon_root) {
            return Err("path escapes vault".to_owned());
        }
    }
    let mut ancestor = full.as_path();
    while !ancestor.exists() {
        let Some(parent) = ancestor.parent() else {
            return Err("path escapes vault".to_owned());
        };
        ancestor = parent;
    }
    let canon_ancestor = fs::canonicalize(ancestor).map_err(|err| err.to_string())?;
    if !canon_ancestor.starts_with(&canon_root) {
        return Err("path escapes vault".to_owned());
    }
    let Some(parent) = full.parent() else {
        return Err("parent directory does not exist".to_owned());
    };
    if !parent.is_dir() {
        return Err(format!(
            "parent directory does not exist: {}",
            rel.parent()
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_default()
        ));
    }
    Ok(rel)
}

pub fn detect_wikilink_trigger(text: &str, doc: &Document, caret: usize) -> Option<usize> {
    if caret < 2 || caret > text.len() || !text.is_char_boundary(caret) {
        return None;
    }
    for block in doc.blocks() {
        let span = block.span();
        if caret < span.start || caret > span.end {
            continue;
        }
        if matches!(
            block.kind(),
            BlockKind::FencedCode { .. }
                | BlockKind::DisplayMath { .. }
                | BlockKind::Frontmatter(_)
                | BlockKind::Html
        ) {
            return None;
        }
        for node in block.nodes() {
            for inline in &node.inlines {
                match inline {
                    Inline::Code { span, .. } | Inline::Math { span, .. }
                        if span.start < caret && caret < span.end =>
                    {
                        return None;
                    }
                    Inline::Link { target, .. } if target.start <= caret && caret <= target.end => {
                        return None;
                    }
                    _ => {}
                }
            }
        }
    }
    let line_start = text[..caret].rfind('\n').map_or(0, |pos| pos + 1);
    let before = &text[line_start..caret];
    let rel_pos = before.rfind("[[")?;
    let after_trigger = &before[rel_pos + 2..];
    if after_trigger.contains("]]") || after_trigger.contains('\n') {
        return None;
    }
    Some(line_start + rel_pos)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkPickerContext {
    InsertAtCaret { offset: usize },
    WrapSelection { range: Range<usize>, label: String },
    EditLink { outer: Range<usize>, label: String },
    InlineTrigger { trigger_start: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkPickerItem {
    Url(String),
    Note(FileMatch),
    Create {
        raw_title: String,
        rel_path: PathBuf,
    },
}

#[derive(Debug, Clone)]
pub struct LinkPickerState {
    context: LinkPickerContext,
    query: String,
    files: Vec<FileEntry>,
    items: Vec<LinkPickerItem>,
    selected: usize,
    vault_root: PathBuf,
    target_folder_rel: PathBuf,
}

impl LinkPickerState {
    pub fn new(
        context: LinkPickerContext,
        vault_root: PathBuf,
        target_folder_rel: PathBuf,
        files: Vec<FileEntry>,
        initial_query: impl Into<String>,
    ) -> Self {
        let mut state = Self {
            context,
            query: initial_query.into(),
            files,
            items: Vec::new(),
            selected: 0,
            vault_root,
            target_folder_rel,
        };
        state.refresh();
        state
    }

    pub fn from_vault(
        context: LinkPickerContext,
        vault: &dyn VaultSource,
        target_folder_rel: PathBuf,
        initial_query: impl Into<String>,
    ) -> Self {
        let files = collect_vault_notes(vault);
        Self::new(
            context,
            vault.root().to_path_buf(),
            target_folder_rel,
            files,
            initial_query,
        )
    }

    pub fn context(&self) -> &LinkPickerContext {
        &self.context
    }

    pub fn is_inline(&self) -> bool {
        matches!(self.context, LinkPickerContext::InlineTrigger { .. })
    }

    pub fn query(&self) -> &str {
        &self.query
    }

    pub fn items(&self) -> &[LinkPickerItem] {
        &self.items
    }

    pub fn total_files(&self) -> usize {
        self.files.len()
    }

    pub fn note_match_count(&self) -> usize {
        self.items
            .iter()
            .filter(|item| matches!(item, LinkPickerItem::Note(_)))
            .count()
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_item(&self) -> Option<&LinkPickerItem> {
        self.items.get(self.selected)
    }

    pub fn target_folder_rel(&self) -> &Path {
        &self.target_folder_rel
    }

    pub fn header(&self) -> String {
        match &self.context {
            LinkPickerContext::WrapSelection { label, .. } => format!("Link \"{label}\""),
            LinkPickerContext::EditLink { label, .. } => format!("Edit link \"{label}\""),
            LinkPickerContext::InsertAtCaret { .. } => "Insert link".to_owned(),
            LinkPickerContext::InlineTrigger { .. } => {
                if self.query.trim().is_empty() {
                    "Recent".to_owned()
                } else {
                    "Link to note".to_owned()
                }
            }
        }
    }

    pub fn set_query(&mut self, query: impl Into<String>) {
        self.query = query.into();
        self.refresh();
    }

    pub fn push_str(&mut self, text: &str) {
        self.query.push_str(text);
        self.refresh();
    }

    pub fn pop_char(&mut self) -> bool {
        if self.query.pop().is_some() {
            self.refresh();
            true
        } else {
            false
        }
    }

    pub fn move_up(&mut self) {
        let len = self.items.len();
        if len == 0 {
            self.selected = 0;
            return;
        }
        if self.selected == 0 {
            self.selected = len - 1;
        } else {
            self.selected -= 1;
        }
    }

    pub fn move_down(&mut self) {
        let len = self.items.len();
        if len == 0 {
            self.selected = 0;
            return;
        }
        self.selected = (self.selected + 1) % len;
    }

    pub fn select(&mut self, index: usize) -> bool {
        if index < self.items.len() {
            self.selected = index;
            true
        } else {
            false
        }
    }

    fn refresh(&mut self) {
        self.items.clear();
        let trimmed = self.query.trim();
        let detected_url = if !self.is_inline() {
            detect_url(trimmed)
        } else {
            None
        };
        if let Some(url) = &detected_url {
            self.items.push(LinkPickerItem::Url(url.clone()));
        }
        let matches = rank_files(&self.files, trimmed);
        let has_exact = !trimmed.is_empty()
            && matches.iter().any(|m| {
                m.entry.title.eq_ignore_ascii_case(trimmed)
                    || m.entry.display.eq_ignore_ascii_case(trimmed)
            });
        for m in matches {
            self.items.push(LinkPickerItem::Note(m));
        }
        if !trimmed.is_empty() && detected_url.is_none() && !has_exact {
            let folder_abs = if self.target_folder_rel.as_os_str().is_empty() {
                self.vault_root.clone()
            } else {
                self.vault_root.join(&self.target_folder_rel)
            };
            let rel_path = preview_new_note_rel_path(&folder_abs, &self.target_folder_rel, trimmed);
            self.items.push(LinkPickerItem::Create {
                raw_title: trimmed.to_owned(),
                rel_path,
            });
        }
        self.selected = 0;
    }
}

#[derive(Debug, Clone)]
pub struct RenameModalState {
    pub old_rel: PathBuf,
    pub query: String,
    pub error: Option<String>,
}

impl RenameModalState {
    pub fn new(old_rel: PathBuf) -> Self {
        let initial = old_rel.to_string_lossy().replace('\\', "/");
        Self {
            old_rel,
            query: initial,
            error: None,
        }
    }

    pub fn set_query(&mut self, query: impl Into<String>) {
        self.query = query.into();
        self.error = None;
    }

    pub fn push_str(&mut self, text: &str) {
        self.query.push_str(text);
        self.error = None;
    }

    pub fn pop_char(&mut self) -> bool {
        if self.query.pop().is_some() {
            self.error = None;
            true
        } else {
            false
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenameFileEdit {
    pub rel_path: PathBuf,
    pub before: String,
    pub after: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RenameOutcome {
    pub old_rel: PathBuf,
    pub new_rel: PathBuf,
    pub old_abs: PathBuf,
    pub new_abs: PathBuf,
    pub links_updated: usize,
    pub files_updated: usize,
    pub rewritten_rel_paths: Vec<PathBuf>,
    pub rewritten_files: Vec<RenameFileEdit>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UndoRenameOutcome {
    pub restored_rel: PathBuf,
    pub restored_abs: PathBuf,
    pub files_reverted: usize,
    pub files_skipped: usize,
    pub reverted_rel_paths: Vec<PathBuf>,
}

#[derive(Debug)]
pub enum RenameUndoError {
    DestinationExists(PathBuf),
    SourceMissing(PathBuf),
    Move(MoveError),
    Io(io::Error),
}

impl fmt::Display for RenameUndoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DestinationExists(path) => {
                write!(
                    f,
                    "cannot undo rename: {} already exists",
                    path.to_string_lossy()
                )
            }
            Self::SourceMissing(path) => {
                write!(
                    f,
                    "cannot undo rename: {} no longer exists",
                    path.to_string_lossy()
                )
            }
            Self::Move(err) => write!(f, "{err}"),
            Self::Io(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for RenameUndoError {}

impl RenameOutcome {
    pub fn toast_message(&self) -> String {
        format!(
            "Updated {} links in {} files",
            self.links_updated, self.files_updated
        )
    }
}

#[derive(Debug)]
pub enum RenameError {
    EmptyName,
    InvalidPath(String),
    Unchanged,
    SaveFailed(String),
    Move(MoveError),
    Io(io::Error),
}

impl fmt::Display for RenameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyName => write!(f, "note name cannot be empty"),
            Self::InvalidPath(path) => write!(f, "invalid destination path: {path}"),
            Self::Unchanged => write!(f, "destination is the same as the current path"),
            Self::SaveFailed(reason) => {
                write!(f, "cannot rename before saving open notes: {reason}")
            }
            Self::Move(err) => write!(f, "{err}"),
            Self::Io(err) => write!(f, "{err}"),
        }
    }
}

impl std::error::Error for RenameError {}

fn resolve_rename_destination(old_rel: &Path, input: &str) -> Result<PathBuf, RenameError> {
    let trimmed = input.trim().replace('\\', "/");
    if trimmed.is_empty() {
        return Err(RenameError::EmptyName);
    }
    if trimmed.starts_with('/') || trimmed.ends_with('/') {
        return Err(RenameError::InvalidPath(trimmed));
    }
    let raw_segments: Vec<&str> = trimmed.split('/').collect();
    if raw_segments
        .iter()
        .any(|seg| seg.is_empty() || matches!(*seg, "." | "..") || seg.starts_with('.'))
    {
        return Err(RenameError::InvalidPath(trimmed));
    }
    let has_slash = raw_segments.len() > 1;
    let raw_rel = if has_slash {
        let mut parts: Vec<String> = Vec::with_capacity(raw_segments.len());
        let (folders, last) = raw_segments.split_at(raw_segments.len() - 1);
        for folder in folders {
            parts.push((*folder).to_owned());
        }
        let stem = sanitize_note_stem(last[0], 0);
        parts.push(format!("{stem}.md"));
        PathBuf::from(parts.join("/"))
    } else {
        let stem = sanitize_note_stem(raw_segments[0], 0);
        let file_name = format!("{stem}.md");
        match old_rel.parent().filter(|p| !p.as_os_str().is_empty()) {
            Some(parent) => parent.join(file_name),
            None => PathBuf::from(file_name),
        }
    };
    if !is_vault_relative(&raw_rel) || is_hidden(&raw_rel) {
        return Err(RenameError::InvalidPath(
            raw_rel.to_string_lossy().into_owned(),
        ));
    }
    if raw_rel == old_rel {
        return Err(RenameError::Unchanged);
    }
    Ok(raw_rel)
}

fn collect_all_visible_files(vault_root: &Path) -> io::Result<Vec<FilePath>> {
    let mut out = Vec::new();
    let mut stack = vec![PathBuf::new()];
    while let Some(folder) = stack.pop() {
        let dir = if folder.as_os_str().is_empty() {
            vault_root.to_path_buf()
        } else {
            vault_root.join(&folder)
        };
        for item in fs::read_dir(&dir)? {
            let item = item?;
            let file_type = item.file_type()?;
            if file_type.is_symlink() {
                continue;
            }
            let rel = if folder.as_os_str().is_empty() {
                PathBuf::from(item.file_name())
            } else {
                folder.join(item.file_name())
            };
            if !is_vault_relative(&rel) || is_hidden(&rel) {
                continue;
            }
            if file_type.is_dir() {
                stack.push(rel);
            } else if file_type.is_file() {
                let rel_str = rel.to_string_lossy().replace('\\', "/");
                if let Ok(fp) = FilePath::new(&rel_str) {
                    out.push(fp);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn count_changed_links(was: &str, wrote: &str) -> usize {
    let old_spans = link_spans(was);
    let new_spans = link_spans(wrote);
    let mut changed = 0usize;
    for (old_span, new_span) in old_spans.iter().zip(new_spans.iter()) {
        let old_slice = was.get(old_span.start..old_span.end);
        let new_slice = wrote.get(new_span.start..new_span.end);
        if old_slice != new_slice || old_span.angle != new_span.angle {
            changed += 1;
        }
    }
    if changed == 0 && was != wrote {
        1
    } else {
        changed
    }
}

fn is_same_inode(a: &Path, b: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        match (fs::symlink_metadata(a), fs::symlink_metadata(b)) {
            (Ok(ma), Ok(mb)) => ma.dev() == mb.dev() && ma.ino() == mb.ino(),
            _ => false,
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (a, b);
        false
    }
}

fn move_entry_preserving_case(from: &Path, to: &Path) -> Result<(), MoveError> {
    if is_same_inode(from, to) {
        fs::rename(from, to).map_err(|source| MoveError::Io {
            from: from.to_path_buf(),
            to: to.to_path_buf(),
            source,
        })
    } else {
        move_without_overwriting(from, to)
    }
}

pub fn rename_note_in_vault(
    vault_root: &Path,
    old_rel: &Path,
    new_name_or_rel: &str,
) -> Result<RenameOutcome, RenameError> {
    let new_rel = resolve_rename_destination(old_rel, new_name_or_rel)?;
    rename_note_in_vault_to_rel(vault_root, old_rel, &new_rel)
}

pub fn rename_note_in_vault_to_rel(
    vault_root: &Path,
    old_rel: &Path,
    new_rel: &Path,
) -> Result<RenameOutcome, RenameError> {
    if new_rel.as_os_str().is_empty() {
        return Err(RenameError::EmptyName);
    }
    if !is_vault_relative(new_rel) || is_hidden(new_rel) {
        return Err(RenameError::InvalidPath(
            new_rel.to_string_lossy().into_owned(),
        ));
    }
    if new_rel == old_rel {
        return Err(RenameError::Unchanged);
    }
    let old_str = old_rel.to_string_lossy().replace('\\', "/");
    let new_str = new_rel.to_string_lossy().replace('\\', "/");
    let old_fp = FilePath::new(&old_str).map_err(|_| RenameError::InvalidPath(old_str.clone()))?;
    let new_fp = FilePath::new(&new_str).map_err(|_| RenameError::InvalidPath(new_str.clone()))?;

    let volume = Volume {
        case_sensitive: false,
    };
    let before_files = collect_all_visible_files(vault_root).map_err(RenameError::Io)?;
    let mut after_files = Vec::with_capacity(before_files.len());
    for file in &before_files {
        if *file == old_fp {
            after_files.push(new_fp.clone());
        } else {
            after_files.push(file.clone());
        }
    }

    let before_set = Arc::new(FileSet::new(volume, before_files.clone()));
    let after_set = Arc::new(FileSet::new(volume, after_files));
    let mv = Move {
        old: old_fp.clone(),
        new: new_fp.clone(),
    };
    let change = Change::new(before_set, after_set, &[mv], &[]);

    let mut notes = Vec::new();
    for file in &before_files {
        let rel_path = PathBuf::from(file.as_str());
        if !is_markdown_path(&rel_path) {
            continue;
        }
        let abs = vault_root.join(&rel_path);
        let Ok(text) = fs::read_to_string(&abs) else {
            continue;
        };
        notes.push(Note {
            path: file.clone(),
            text,
            index: IndexState::Current,
            online_only: false,
        });
    }

    let renamed = rewrite_vault(&link_spans, &change, &notes);

    let old_abs = vault_root.join(old_rel);
    let new_abs = vault_root.join(new_rel);
    if let Some(parent) = new_abs.parent() {
        fs::create_dir_all(parent).map_err(RenameError::Io)?;
    }
    move_entry_preserving_case(&old_abs, &new_abs).map_err(RenameError::Move)?;

    let mut links_updated = 0usize;
    let mut rewritten_rel_paths = Vec::with_capacity(renamed.edits.len());
    let mut rewritten_files = Vec::with_capacity(renamed.edits.len());
    for edit in &renamed.edits {
        let target_rel = PathBuf::from(edit.new.as_str());
        let target_abs = vault_root.join(&target_rel);
        fs::write(&target_abs, edit.wrote.as_bytes()).map_err(RenameError::Io)?;
        links_updated += count_changed_links(&edit.was, &edit.wrote);
        rewritten_rel_paths.push(target_rel.clone());
        rewritten_files.push(RenameFileEdit {
            rel_path: target_rel,
            before: edit.was.clone(),
            after: edit.wrote.clone(),
        });
    }

    let files_updated = renamed.edits.len();
    Ok(RenameOutcome {
        old_rel: old_rel.to_path_buf(),
        new_rel: new_rel.to_path_buf(),
        old_abs,
        new_abs,
        links_updated,
        files_updated,
        rewritten_rel_paths,
        rewritten_files,
    })
}

pub fn undo_rename_in_vault(
    vault_root: &Path,
    outcome: &RenameOutcome,
) -> Result<UndoRenameOutcome, RenameUndoError> {
    let old_abs = vault_root.join(&outcome.old_rel);
    let new_abs = vault_root.join(&outcome.new_rel);
    if old_abs.exists() && !is_same_inode(&old_abs, &new_abs) {
        return Err(RenameUndoError::DestinationExists(outcome.old_rel.clone()));
    }
    if !new_abs.exists() {
        return Err(RenameUndoError::SourceMissing(outcome.new_rel.clone()));
    }
    if let Some(parent) = old_abs.parent() {
        fs::create_dir_all(parent).map_err(RenameUndoError::Io)?;
    }
    move_entry_preserving_case(&new_abs, &old_abs).map_err(RenameUndoError::Move)?;

    let mut files_reverted = 0usize;
    let mut files_skipped = 0usize;
    let mut reverted_rel_paths = Vec::new();
    for file_edit in &outcome.rewritten_files {
        let current_rel = if file_edit.rel_path == outcome.new_rel {
            outcome.old_rel.clone()
        } else if let Ok(suffix) = file_edit.rel_path.strip_prefix(&outcome.new_rel) {
            outcome.old_rel.join(suffix)
        } else {
            file_edit.rel_path.clone()
        };
        let current_abs = vault_root.join(&current_rel);
        match fs::read_to_string(&current_abs) {
            Ok(current_text) if current_text == file_edit.after => {
                fs::write(&current_abs, file_edit.before.as_bytes())
                    .map_err(RenameUndoError::Io)?;
                files_reverted += 1;
                reverted_rel_paths.push(current_rel);
            }
            _ => {
                files_skipped += 1;
            }
        }
    }

    Ok(UndoRenameOutcome {
        restored_rel: outcome.old_rel.clone(),
        restored_abs: old_abs,
        files_reverted,
        files_skipped,
        reverted_rel_paths,
    })
}

pub fn rename_non_markdown_file_in_vault_to_rel(
    vault_root: &Path,
    old_rel: &Path,
    new_rel: &Path,
) -> Result<RenameOutcome, RenameError> {
    if new_rel.as_os_str().is_empty() {
        return Err(RenameError::EmptyName);
    }
    if !is_vault_relative(new_rel) || is_hidden(new_rel) {
        return Err(RenameError::InvalidPath(
            new_rel.to_string_lossy().into_owned(),
        ));
    }
    if new_rel == old_rel {
        return Err(RenameError::Unchanged);
    }
    let old_abs = vault_root.join(old_rel);
    let new_abs = vault_root.join(new_rel);
    if let Some(parent) = new_abs.parent() {
        fs::create_dir_all(parent).map_err(RenameError::Io)?;
    }
    move_entry_preserving_case(&old_abs, &new_abs).map_err(RenameError::Move)?;
    Ok(RenameOutcome {
        old_rel: old_rel.to_path_buf(),
        new_rel: new_rel.to_path_buf(),
        old_abs,
        new_abs,
        links_updated: 0,
        files_updated: 0,
        rewritten_rel_paths: Vec::new(),
        rewritten_files: Vec::new(),
    })
}

pub fn rename_folder_in_vault_to_rel(
    vault_root: &Path,
    old_rel: &Path,
    new_rel: &Path,
) -> Result<RenameOutcome, RenameError> {
    if new_rel.as_os_str().is_empty() {
        return Err(RenameError::EmptyName);
    }
    if !is_vault_relative(new_rel) || is_hidden(new_rel) {
        return Err(RenameError::InvalidPath(
            new_rel.to_string_lossy().into_owned(),
        ));
    }
    if new_rel == old_rel {
        return Err(RenameError::Unchanged);
    }
    if new_rel.starts_with(old_rel) {
        return Err(RenameError::InvalidPath(
            new_rel.to_string_lossy().into_owned(),
        ));
    }

    let volume = Volume {
        case_sensitive: false,
    };
    let before_files = collect_all_visible_files(vault_root).map_err(RenameError::Io)?;
    let mut after_files = Vec::with_capacity(before_files.len());
    let mut moves = Vec::new();
    for file in &before_files {
        let rel = PathBuf::from(file.as_str());
        if let Ok(suffix) = rel.strip_prefix(old_rel) {
            let moved_rel = new_rel.join(suffix);
            let moved_str = moved_rel.to_string_lossy().replace('\\', "/");
            let new_fp =
                FilePath::new(&moved_str).map_err(|_| RenameError::InvalidPath(moved_str))?;
            moves.push(Move {
                old: file.clone(),
                new: new_fp.clone(),
            });
            after_files.push(new_fp);
        } else {
            after_files.push(file.clone());
        }
    }

    let renamed_edits = if moves.is_empty() {
        Vec::new()
    } else {
        let before_set = Arc::new(FileSet::new(volume, before_files.clone()));
        let after_set = Arc::new(FileSet::new(volume, after_files));
        let change = Change::new(before_set, after_set, &moves, &[]);
        let mut notes = Vec::new();
        for file in &before_files {
            let rel_path = PathBuf::from(file.as_str());
            if !is_markdown_path(&rel_path) {
                continue;
            }
            let abs = vault_root.join(&rel_path);
            let Ok(text) = fs::read_to_string(&abs) else {
                continue;
            };
            notes.push(Note {
                path: file.clone(),
                text,
                index: IndexState::Current,
                online_only: false,
            });
        }
        rewrite_vault(&link_spans, &change, &notes).edits
    };

    let old_abs = vault_root.join(old_rel);
    let new_abs = vault_root.join(new_rel);
    if let Some(parent) = new_abs.parent() {
        fs::create_dir_all(parent).map_err(RenameError::Io)?;
    }
    move_entry_preserving_case(&old_abs, &new_abs).map_err(RenameError::Move)?;

    let mut links_updated = 0usize;
    let mut rewritten_rel_paths = Vec::with_capacity(renamed_edits.len());
    let mut rewritten_files = Vec::with_capacity(renamed_edits.len());
    for edit in &renamed_edits {
        let target_rel = PathBuf::from(edit.new.as_str());
        let target_abs = vault_root.join(&target_rel);
        fs::write(&target_abs, edit.wrote.as_bytes()).map_err(RenameError::Io)?;
        links_updated += count_changed_links(&edit.was, &edit.wrote);
        rewritten_rel_paths.push(target_rel.clone());
        rewritten_files.push(RenameFileEdit {
            rel_path: target_rel,
            before: edit.was.clone(),
            after: edit.wrote.clone(),
        });
    }

    let files_updated = renamed_edits.len();
    Ok(RenameOutcome {
        old_rel: old_rel.to_path_buf(),
        new_rel: new_rel.to_path_buf(),
        old_abs,
        new_abs,
        links_updated,
        files_updated,
        rewritten_rel_paths,
        rewritten_files,
    })
}
