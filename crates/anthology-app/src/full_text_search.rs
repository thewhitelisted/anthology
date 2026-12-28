use std::collections::BTreeSet;
use std::ops::Range;
use std::path::{Path, PathBuf};

use anthology_vault::db::{FileRecord, VaultDb};
use anthology_vault::disk_guard::{DiskHash, read_guarded};

use crate::fuzzy_finder::collect_vault_notes;
use crate::vault::{DiskVault, VaultSource};

pub const DEFAULT_SEARCH_LIMIT: usize = 50;
const MAX_MATCHES_PER_NOTE: usize = 8;
const SNIPPET_CONTEXT_CHARS: usize = 48;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchMatch {
    pub path: PathBuf,
    pub display_path: String,
    pub line: usize,
    pub byte_offset: usize,
    pub snippet: String,
    pub highlight: Option<Range<usize>>,
}

pub struct VaultSearchIndex {
    db: VaultDb,
}

impl VaultSearchIndex {
    pub fn from_db(db: VaultDb) -> Self {
        Self { db }
    }

    pub fn build_for_vault(vault: &dyn VaultSource) -> Result<Self, String> {
        let (db, _) = VaultDb::open_in_memory().map_err(|err| err.to_string())?;
        let mut index = Self { db };
        for entry in collect_vault_notes(vault) {
            let full_path = vault.root().join(&entry.path);
            let _ = index.upsert_file(&entry.path, &full_path);
        }
        Ok(index)
    }

    pub fn build_for_vault_root(root: &Path) -> Result<Self, String> {
        let vault = DiskVault::open(root).map_err(|err| err.to_string())?;
        Self::build_for_vault(&vault)
    }

    pub fn db(&self) -> &VaultDb {
        &self.db
    }

    pub fn upsert_file(&mut self, rel_path: &Path, full_path: &Path) -> Result<(), String> {
        let read = read_guarded(full_path).map_err(|err| err.to_string())?;
        self.upsert_file_from_bytes(rel_path, &read.bytes, read.disk_hash)
    }

    pub fn upsert_file_from_bytes(
        &mut self,
        rel_path: &Path,
        bytes: &[u8],
        disk_hash: DiskHash,
    ) -> Result<(), String> {
        let (bom_len, raw) = if let Some(stripped) = bytes.strip_prefix(&[0xEF, 0xBB, 0xBF]) {
            (3u8, stripped)
        } else {
            (0u8, bytes)
        };
        let Ok(body) = std::str::from_utf8(raw) else {
            return Ok(());
        };
        let path_str = rel_path.to_string_lossy().replace('\\', "/");
        let record = FileRecord {
            path: path_str.clone(),
            folded_path: path_str.to_lowercase(),
            disk_hash,
            mtime_ns: 0,
            ctime_ns: 0,
            size: bytes.len() as u64,
            inode: 0,
            bom_len,
            stale: false,
            indexed_at: 0,
            body: body.to_owned(),
            aliases: Vec::new(),
            links: Vec::new(),
            tags: Vec::new(),
            tasks: Vec::new(),
        };
        self.db
            .upsert_file(&record)
            .map_err(|err| err.to_string())?;
        Ok(())
    }

    pub fn remove_file(&mut self, rel_path: &Path) -> Result<(), String> {
        let path_str = rel_path.to_string_lossy().replace('\\', "/");
        self.db
            .delete_file(&path_str)
            .map(|_| ())
            .map_err(|err| err.to_string())
    }

    pub fn search(&self, query: &str, case_sensitive: bool, limit: usize) -> Vec<SearchMatch> {
        self.search_filtered(query, case_sensitive, false, limit)
    }

    pub fn search_filtered(
        &self,
        query: &str,
        case_sensitive: bool,
        tasks_only: bool,
        limit: usize,
    ) -> Vec<SearchMatch> {
        let trimmed = query.trim();
        if trimmed.is_empty() || limit == 0 {
            return Vec::new();
        }
        let Ok(hits) = self.db.search_fts_with_body(trimmed, limit) else {
            return Vec::new();
        };
        let mut results = Vec::new();
        for (hit, body) in hits {
            let line_hits = find_line_matches(
                &body,
                trimmed,
                case_sensitive,
                tasks_only,
                MAX_MATCHES_PER_NOTE,
            );
            if line_hits.is_empty() {
                if !case_sensitive && !tasks_only {
                    results.push(SearchMatch {
                        path: PathBuf::from(&hit.path),
                        display_path: hit.path,
                        line: 1,
                        byte_offset: 0,
                        snippet: hit.snippet,
                        highlight: None,
                    });
                }
                continue;
            }
            for item in line_hits {
                results.push(SearchMatch {
                    path: PathBuf::from(&hit.path),
                    display_path: hit.path.clone(),
                    line: item.line,
                    byte_offset: item.byte_offset,
                    snippet: item.snippet,
                    highlight: Some(item.highlight),
                });
            }
        }
        results
    }
}

struct LineMatch {
    line: usize,
    byte_offset: usize,
    snippet: String,
    highlight: Range<usize>,
}

fn find_line_matches(
    body: &str,
    query: &str,
    case_sensitive: bool,
    tasks_only: bool,
    max_matches: usize,
) -> Vec<LineMatch> {
    let mut matches = find_term_matches(body, &[query], case_sensitive, tasks_only, max_matches);
    if !matches.is_empty() {
        return matches;
    }
    let terms: Vec<&str> = query.split_whitespace().filter(|t| !t.is_empty()).collect();
    if terms.len() > 1 {
        matches = find_term_matches(body, &terms, case_sensitive, tasks_only, max_matches);
    }
    matches
}

fn is_task_markdown_line(line: &str) -> bool {
    let trimmed = line.trim_start();
    let Some(rest) = trimmed
        .strip_prefix("- ")
        .or_else(|| trimmed.strip_prefix("* "))
        .or_else(|| trimmed.strip_prefix("+ "))
    else {
        return false;
    };
    let bytes = rest.as_bytes();
    bytes.len() >= 4
        && bytes[0] == b'['
        && matches!(bytes[1], b' ' | b'x' | b'X' | b'-')
        && bytes[2] == b']'
        && bytes[3] == b' '
}

fn find_term_matches(
    body: &str,
    terms: &[&str],
    case_sensitive: bool,
    tasks_only: bool,
    max_matches: usize,
) -> Vec<LineMatch> {
    let lowered_terms: Vec<String> = if case_sensitive {
        Vec::new()
    } else {
        terms.iter().map(|term| term.to_lowercase()).collect()
    };

    let mut out = Vec::new();
    let mut line_start = 0usize;

    for (line_number, raw_line) in (1usize..).zip(body.split_inclusive('\n')) {
        let line_text = raw_line.trim_end_matches(['\r', '\n']);
        if (!tasks_only || is_task_markdown_line(line_text))
            && let Some((rel_start, rel_end)) =
                first_match_in_line(line_text, terms, &lowered_terms, case_sensitive)
        {
            let (snippet, highlight) = build_snippet(line_text, rel_start..rel_end);
            out.push(LineMatch {
                line: line_number,
                byte_offset: line_start + rel_start,
                snippet,
                highlight,
            });
            if out.len() >= max_matches {
                break;
            }
        }
        line_start += raw_line.len();
    }
    out
}

fn first_match_in_line(
    line: &str,
    terms: &[&str],
    lowered_terms: &[String],
    case_sensitive: bool,
) -> Option<(usize, usize)> {
    if case_sensitive {
        let mut best: Option<(usize, usize)> = None;
        for term in terms {
            if let Some(pos) = line.find(term) {
                let candidate = (pos, pos + term.len());
                if best.is_none_or(|current| candidate.0 < current.0) {
                    best = Some(candidate);
                }
            }
        }
        return best;
    }

    let mut best: Option<(usize, usize)> = None;
    for (byte_idx, _) in line.char_indices() {
        let tail = &line[byte_idx..];
        for lowered_term in lowered_terms {
            if let Some(matched_len) = case_insensitive_prefix_len(tail, lowered_term) {
                let candidate = (byte_idx, byte_idx + matched_len);
                if best.is_none_or(|current| candidate.0 < current.0) {
                    best = Some(candidate);
                }
            }
        }
        if best.is_some() {
            break;
        }
    }
    best
}

fn case_insensitive_prefix_len(text: &str, lowered_needle: &str) -> Option<usize> {
    let mut needle_chars = lowered_needle.chars();
    let mut consumed = 0usize;
    for ch in text.chars() {
        let mut lower_iter = ch.to_lowercase();
        let first_lower = lower_iter.next()?;
        if needle_chars.next() != Some(first_lower) {
            return None;
        }
        for extra in lower_iter {
            if needle_chars.next() != Some(extra) {
                return None;
            }
        }
        consumed += ch.len_utf8();
        if needle_chars.clone().next().is_none() {
            return Some(consumed);
        }
    }
    None
}

fn build_snippet(line: &str, range: Range<usize>) -> (String, Range<usize>) {
    let start_char = line[..range.start].chars().count();
    let end_char = line[..range.end].chars().count();
    let total_chars = line.chars().count();

    let window_start_char = start_char.saturating_sub(SNIPPET_CONTEXT_CHARS);
    let window_end_char = (end_char + SNIPPET_CONTEXT_CHARS).min(total_chars);

    let start_byte = char_to_byte(line, window_start_char);
    let end_byte = char_to_byte(line, window_end_char);
    let slice = &line[start_byte..end_byte];

    let mut snippet = String::new();
    let mut offset_shift = 0usize;
    if window_start_char > 0 {
        snippet.push_str("...");
        offset_shift = 3;
    }
    snippet.push_str(slice);
    if window_end_char < total_chars {
        snippet.push_str("...");
    }

    let hl_start = offset_shift + (range.start - start_byte);
    let hl_end = offset_shift + (range.end - start_byte);
    (snippet, hl_start..hl_end)
}

fn char_to_byte(text: &str, char_index: usize) -> usize {
    text.char_indices()
        .nth(char_index)
        .map_or(text.len(), |(byte_idx, _)| byte_idx)
}

#[derive(Debug, Clone)]
pub struct FullTextSearchState {
    query: String,
    case_sensitive: bool,
    tasks_only: bool,
    matches: Vec<SearchMatch>,
    selected: usize,
}

impl Default for FullTextSearchState {
    fn default() -> Self {
        Self::new()
    }
}

impl FullTextSearchState {
    pub fn new() -> Self {
        Self {
            query: String::new(),
            case_sensitive: false,
            tasks_only: false,
            matches: Vec::new(),
            selected: 0,
        }
    }

    pub fn query(&self) -> &str {
        &self.query
    }

    pub fn case_sensitive(&self) -> bool {
        self.case_sensitive
    }

    pub fn tasks_only(&self) -> bool {
        self.tasks_only
    }

    pub fn matches(&self) -> &[SearchMatch] {
        &self.matches
    }

    pub fn note_count(&self) -> usize {
        self.matches
            .iter()
            .map(|item| item.display_path.as_str())
            .collect::<BTreeSet<_>>()
            .len()
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_match(&self) -> Option<&SearchMatch> {
        self.matches.get(self.selected)
    }

    pub fn set_query(&mut self, query: impl Into<String>, index: Option<&VaultSearchIndex>) {
        self.query = query.into();
        self.refresh(index);
    }

    pub fn push_str(&mut self, text: &str, index: Option<&VaultSearchIndex>) {
        self.query.push_str(text);
        self.refresh(index);
    }

    pub fn pop_char(&mut self, index: Option<&VaultSearchIndex>) -> bool {
        if self.query.pop().is_some() {
            self.refresh(index);
            true
        } else {
            false
        }
    }

    pub fn toggle_case_sensitive(&mut self, index: Option<&VaultSearchIndex>) {
        self.case_sensitive = !self.case_sensitive;
        self.refresh(index);
    }

    pub fn toggle_tasks_only(&mut self, index: Option<&VaultSearchIndex>) {
        self.tasks_only = !self.tasks_only;
        self.refresh(index);
    }

    pub fn refresh(&mut self, index: Option<&VaultSearchIndex>) {
        self.matches = match index {
            Some(index) => index.search_filtered(
                &self.query,
                self.case_sensitive,
                self.tasks_only,
                DEFAULT_SEARCH_LIMIT,
            ),
            None => Vec::new(),
        };
        self.selected = 0;
    }

    pub fn move_up(&mut self) {
        if self.matches.is_empty() {
            self.selected = 0;
            return;
        }
        if self.selected == 0 {
            self.selected = self.matches.len() - 1;
        } else {
            self.selected -= 1;
        }
    }

    pub fn move_down(&mut self) {
        if self.matches.is_empty() {
            self.selected = 0;
            return;
        }
        self.selected = (self.selected + 1) % self.matches.len();
    }

    pub fn select(&mut self, index: usize) -> bool {
        if index < self.matches.len() {
            self.selected = index;
            true
        } else {
            false
        }
    }
}
