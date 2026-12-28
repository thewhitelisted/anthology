use anthology_vim::CommandName;

use crate::command_palette::{CommandMatch, rank_commands};
use crate::command_registry::{CommandInfo, CommandRegistry};
use crate::fuzzy_finder::{FileEntry, FileMatch, collect_vault_notes, rank_files};
use crate::vault::VaultSource;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuickOpenMode {
    Files,
    Commands,
}

#[derive(Debug, Clone)]
pub struct QuickOpenState {
    query: String,
    files: Vec<FileEntry>,
    commands: Vec<CommandInfo>,
    file_matches: Vec<FileMatch>,
    command_matches: Vec<CommandMatch>,
    selected: usize,
}

impl QuickOpenState {
    pub fn new(
        files: Vec<FileEntry>,
        commands: Vec<CommandInfo>,
        initial_query: impl Into<String>,
    ) -> Self {
        let mut state = Self {
            query: initial_query.into(),
            files,
            commands,
            file_matches: Vec::new(),
            command_matches: Vec::new(),
            selected: 0,
        };
        state.refresh();
        state
    }

    pub fn from_workspace(
        vault: Option<&dyn VaultSource>,
        registry: &CommandRegistry,
        initial_query: impl Into<String>,
    ) -> Self {
        let files = vault.map(collect_vault_notes).unwrap_or_default();
        let commands = registry.entries();
        Self::new(files, commands, initial_query)
    }

    pub fn mode(&self) -> QuickOpenMode {
        if self.query.starts_with('>') {
            QuickOpenMode::Commands
        } else {
            QuickOpenMode::Files
        }
    }

    pub fn query(&self) -> &str {
        &self.query
    }

    pub fn command_filter(&self) -> Option<&str> {
        self.query.strip_prefix('>').map(str::trim_start)
    }

    pub fn total_files(&self) -> usize {
        self.files.len()
    }

    pub fn total_commands(&self) -> usize {
        self.commands.len()
    }

    pub fn file_matches(&self) -> &[FileMatch] {
        &self.file_matches
    }

    pub fn command_matches(&self) -> &[CommandMatch] {
        &self.command_matches
    }

    pub fn create_note_title(&self) -> Option<&str> {
        if self.mode() != QuickOpenMode::Files {
            return None;
        }
        let trimmed = self.query.trim();
        if trimmed.is_empty() {
            return None;
        }
        let lowered = trimmed.to_lowercase();
        let has_exact = self.files.iter().any(|entry| {
            entry.title.to_lowercase() == lowered || entry.display.to_lowercase() == lowered
        });
        if has_exact { None } else { Some(trimmed) }
    }

    pub fn selected_create_note_title(&self) -> Option<&str> {
        let title = self.create_note_title()?;
        if self.selected == self.file_matches.len() {
            Some(title)
        } else {
            None
        }
    }

    pub fn result_count(&self) -> usize {
        match self.mode() {
            QuickOpenMode::Files => {
                self.file_matches.len() + usize::from(self.create_note_title().is_some())
            }
            QuickOpenMode::Commands => self.command_matches.len(),
        }
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_file(&self) -> Option<&FileEntry> {
        if self.mode() != QuickOpenMode::Files {
            return None;
        }
        self.file_matches.get(self.selected).map(|item| &item.entry)
    }

    pub fn selected_command(&self) -> Option<&CommandName> {
        if self.mode() != QuickOpenMode::Commands {
            return None;
        }
        self.command_matches
            .get(self.selected)
            .map(|item| &item.info.name)
    }

    pub fn set_query(&mut self, query: impl Into<String>) {
        self.query = query.into();
        self.refresh();
    }

    pub fn set_mode(&mut self, mode: QuickOpenMode) {
        match mode {
            QuickOpenMode::Files => {
                if let Some(rest) = self.query.strip_prefix('>') {
                    self.query = rest.trim_start().to_owned();
                    self.refresh();
                }
            }
            QuickOpenMode::Commands => {
                if !self.query.starts_with('>') {
                    let existing = self.query.clone();
                    self.query = format!(">{existing}");
                    self.refresh();
                }
            }
        }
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
        let len = self.result_count();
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
        let len = self.result_count();
        if len == 0 {
            self.selected = 0;
            return;
        }
        self.selected = (self.selected + 1) % len;
    }

    pub fn select(&mut self, index: usize) -> bool {
        if index < self.result_count() {
            self.selected = index;
            true
        } else {
            false
        }
    }

    fn refresh(&mut self) {
        match self.command_filter() {
            Some(filter) => {
                self.command_matches = rank_commands(&self.commands, filter);
                self.file_matches.clear();
            }
            None => {
                self.file_matches = rank_files(&self.files, &self.query);
                self.command_matches.clear();
            }
        }
        self.selected = 0;
    }
}
