use std::path::{Path, PathBuf};

use nucleo_matcher::pattern::{AtomKind, CaseMatching, Normalization, Pattern};
use nucleo_matcher::{Config, Matcher, Utf32Str};

use crate::vault::{EntryKind, VaultSource};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileEntry {
    pub path: PathBuf,
    pub display: String,
    pub title: String,
    pub folder: String,
}

impl FileEntry {
    pub fn from_relative(path: PathBuf) -> Self {
        let display = path.to_string_lossy().replace('\\', "/");
        let file_name = path
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_else(|| display.clone());
        let title = file_name
            .strip_suffix(".md")
            .or_else(|| file_name.strip_suffix(".MD"))
            .unwrap_or(&file_name)
            .to_owned();
        let folder = path
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(|parent| parent.to_string_lossy().replace('\\', "/"))
            .unwrap_or_default();
        Self {
            path,
            display,
            title,
            folder,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileMatch {
    pub entry: FileEntry,
    pub score: u32,
    pub indices: Vec<u32>,
}

pub fn is_markdown_path(path: &Path) -> bool {
    path.extension()
        .and_then(|ext| ext.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
}

pub fn collect_vault_notes(vault: &dyn VaultSource) -> Vec<FileEntry> {
    let mut entries = Vec::new();
    let mut stack = vec![PathBuf::new()];
    while let Some(folder) = stack.pop() {
        let Ok(children) = vault.list(&folder) else {
            continue;
        };
        for child in children {
            match child.kind {
                EntryKind::Folder => stack.push(child.path),
                EntryKind::File if is_markdown_path(&child.path) => {
                    entries.push(FileEntry::from_relative(child.path));
                }
                EntryKind::File => {}
            }
        }
    }
    entries.sort_by(|a, b| a.display.cmp(&b.display));
    entries
}

pub fn rank_files(entries: &[FileEntry], query: &str) -> Vec<FileMatch> {
    let pattern = Pattern::parse(query.trim(), CaseMatching::Smart, Normalization::Smart);
    rank_by(entries, query, &pattern)
}

pub fn rank_files_literally(entries: &[FileEntry], query: &str) -> Vec<FileMatch> {
    let pattern = Pattern::new(
        query.trim(),
        CaseMatching::Smart,
        Normalization::Smart,
        AtomKind::Fuzzy,
    );
    rank_by(entries, query, &pattern)
}

fn rank_by(entries: &[FileEntry], query: &str, pattern: &Pattern) -> Vec<FileMatch> {
    let trimmed = query.trim();
    if trimmed.is_empty() {
        let mut results: Vec<FileMatch> = entries
            .iter()
            .cloned()
            .map(|entry| FileMatch {
                entry,
                score: 0,
                indices: Vec::new(),
            })
            .collect();
        results.sort_by(|a, b| a.entry.display.cmp(&b.entry.display));
        return results;
    }

    let mut matcher = Matcher::new(Config::DEFAULT.match_paths());
    let mut utf32_buf = Vec::new();
    let mut indices = Vec::new();
    let mut matches = Vec::new();

    for entry in entries {
        utf32_buf.clear();
        indices.clear();
        let haystack = Utf32Str::new(&entry.display, &mut utf32_buf);
        if let Some(score) = pattern.indices(haystack, &mut matcher, &mut indices) {
            indices.sort_unstable();
            indices.dedup();
            matches.push(FileMatch {
                entry: entry.clone(),
                score,
                indices: indices.clone(),
            });
        }
    }

    matches.sort_by(|a, b| {
        b.score
            .cmp(&a.score)
            .then_with(|| a.entry.display.len().cmp(&b.entry.display.len()))
            .then_with(|| a.entry.display.cmp(&b.entry.display))
    });
    matches
}

#[derive(Debug, Clone)]
pub struct FileFinderState {
    query: String,
    entries: Vec<FileEntry>,
    matches: Vec<FileMatch>,
    selected: usize,
}

impl FileFinderState {
    pub fn new(entries: Vec<FileEntry>) -> Self {
        let matches = rank_files(&entries, "");
        Self {
            query: String::new(),
            entries,
            matches,
            selected: 0,
        }
    }

    pub fn from_vault(vault: &dyn VaultSource) -> Self {
        Self::new(collect_vault_notes(vault))
    }

    pub fn query(&self) -> &str {
        &self.query
    }

    pub fn total_count(&self) -> usize {
        self.entries.len()
    }

    pub fn matches(&self) -> &[FileMatch] {
        &self.matches
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_match(&self) -> Option<&FileMatch> {
        self.matches.get(self.selected)
    }

    pub fn selected_entry(&self) -> Option<&FileEntry> {
        self.selected_match().map(|item| &item.entry)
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

    fn refresh(&mut self) {
        self.matches = rank_files(&self.entries, &self.query);
        self.selected = 0;
    }
}
