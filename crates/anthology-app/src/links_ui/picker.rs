use std::ops::Range;
use std::path::{Path, PathBuf};

use crate::fuzzy_finder::{FileEntry, FileMatch, collect_vault_notes, rank_files_literally};
use crate::vault::VaultSource;

use super::{detect_url, preview_new_note_rel_path};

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
        let matches = rank_files_literally(&self.files, trimmed);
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
