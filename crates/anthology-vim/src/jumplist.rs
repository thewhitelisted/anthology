use anthology_text::{AppliedEdit, Bias, map_offset};

use crate::dispatch::{Location, NoteId};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct JumpList {
    entries: Vec<Location>,
    /// Index of the current entry, or `entries.len()` when at the newest tip.
    cursor: usize,
}

impl JumpList {
    pub fn push(&mut self, loc: Location) {
        if self.cursor < self.entries.len() {
            self.entries.truncate(self.cursor);
        }
        if self.entries.last() == Some(&loc) {
            self.cursor = self.entries.len();
            return;
        }
        self.entries.push(loc);
        self.cursor = self.entries.len();
    }

    /// `Ctrl-O`: step backward in the jump list.
    pub fn backward(&mut self, current: Location) -> Option<Location> {
        if self.entries.is_empty() || self.cursor == 0 {
            return None;
        }
        if self.cursor == self.entries.len() && self.entries.last() != Some(&current) {
            self.entries.push(current);
        }
        self.cursor -= 1;
        self.entries.get(self.cursor).copied()
    }

    /// `Ctrl-I`: step forward in the jump list.
    pub fn forward(&mut self) -> Option<Location> {
        if self.cursor + 1 >= self.entries.len() {
            return None;
        }
        self.cursor += 1;
        self.entries.get(self.cursor).copied()
    }

    pub fn edited(&mut self, note: NoteId, applied: &[AppliedEdit]) {
        for entry in &mut self.entries {
            if entry.note == note {
                entry.offset = map_offset(applied, entry.offset, Bias::Before);
            }
        }
    }

    pub fn entries(&self) -> &[Location] {
        &self.entries
    }
}
