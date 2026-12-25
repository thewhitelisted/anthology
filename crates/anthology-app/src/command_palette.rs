use anthology_vim::CommandName;
use nucleo_matcher::pattern::{CaseMatching, Normalization, Pattern};
use nucleo_matcher::{Config, Matcher, Utf32Str};

use crate::command_registry::{CommandInfo, CommandRegistry};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommandMatch {
    pub info: CommandInfo,
    pub score: u32,
    pub label_indices: Vec<u32>,
}

pub fn rank_commands(commands: &[CommandInfo], query: &str) -> Vec<CommandMatch> {
    let trimmed = query.trim();
    if trimmed.is_empty() {
        let mut results: Vec<CommandMatch> = commands
            .iter()
            .cloned()
            .map(|info| CommandMatch {
                info,
                score: 0,
                label_indices: Vec::new(),
            })
            .collect();
        results.sort_by(|a, b| {
            a.info
                .label
                .cmp(&b.info.label)
                .then_with(|| a.info.name.as_str().cmp(b.info.name.as_str()))
        });
        return results;
    }

    let mut matcher = Matcher::new(Config::DEFAULT);
    let pattern = Pattern::parse(trimmed, CaseMatching::Smart, Normalization::Smart);
    let mut utf32_buf = Vec::new();
    let mut indices = Vec::new();
    let mut matches = Vec::new();

    for info in commands {
        let label_len = info.label.chars().count() as u32;
        let combined = match &info.shortcut {
            Some(shortcut) => format!("{} {} {}", info.label, info.name.as_str(), shortcut),
            None => format!("{} {}", info.label, info.name.as_str()),
        };

        utf32_buf.clear();
        indices.clear();
        let label_haystack = Utf32Str::new(&info.label, &mut utf32_buf);
        let label_score = pattern.indices(label_haystack, &mut matcher, &mut indices);

        if let Some(score) = label_score {
            indices.sort_unstable();
            indices.dedup();
            matches.push(CommandMatch {
                info: info.clone(),
                score: score.saturating_add(16),
                label_indices: indices.clone(),
            });
            continue;
        }

        utf32_buf.clear();
        indices.clear();
        let combined_haystack = Utf32Str::new(&combined, &mut utf32_buf);
        if let Some(score) = pattern.indices(combined_haystack, &mut matcher, &mut indices) {
            indices.retain(|&idx| idx < label_len);
            indices.sort_unstable();
            indices.dedup();
            matches.push(CommandMatch {
                info: info.clone(),
                score,
                label_indices: indices.clone(),
            });
        }
    }

    matches.sort_by(|a, b| {
        b.score
            .cmp(&a.score)
            .then_with(|| a.info.label.cmp(&b.info.label))
            .then_with(|| a.info.name.as_str().cmp(b.info.name.as_str()))
    });
    matches
}

#[derive(Debug, Clone)]
pub struct CommandPaletteState {
    query: String,
    commands: Vec<CommandInfo>,
    matches: Vec<CommandMatch>,
    selected: usize,
    from_file_finder: bool,
}

impl CommandPaletteState {
    pub fn from_registry(registry: &CommandRegistry, from_file_finder: bool) -> Self {
        let commands = registry.entries();
        let matches = rank_commands(&commands, "");
        Self {
            query: String::new(),
            commands,
            matches,
            selected: 0,
            from_file_finder,
        }
    }

    pub fn query(&self) -> &str {
        &self.query
    }

    pub fn from_file_finder(&self) -> bool {
        self.from_file_finder
    }

    pub fn total_count(&self) -> usize {
        self.commands.len()
    }

    pub fn matches(&self) -> &[CommandMatch] {
        &self.matches
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_command(&self) -> Option<&CommandName> {
        self.matches.get(self.selected).map(|item| &item.info.name)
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
        self.matches = rank_commands(&self.commands, &self.query);
        self.selected = 0;
    }
}
