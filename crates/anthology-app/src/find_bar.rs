use std::ops::Range;

use crate::line_input::LineInput;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FindBarField {
    Query,
    Replacement,
}

#[derive(Debug, Clone)]
pub struct FindBarState {
    query: LineInput,
    replacement: LineInput,
    active_field: FindBarField,
    replace_open: bool,
    case_sensitive: bool,
    matches: Vec<Range<usize>>,
    active_match: Option<usize>,
}

impl FindBarState {
    pub fn new(initial_query: Option<&str>, replace_open: bool) -> Self {
        let mut query = match initial_query {
            Some(q) if !q.is_empty() => LineInput::new(q),
            _ => LineInput::default(),
        };
        if !query.text().is_empty() {
            query.select_all();
        }
        Self {
            query,
            replacement: LineInput::default(),
            active_field: FindBarField::Query,
            replace_open,
            case_sensitive: false,
            matches: Vec::new(),
            active_match: None,
        }
    }

    pub fn query(&self) -> &str {
        self.query.text()
    }

    pub fn query_input(&self) -> &LineInput {
        &self.query
    }

    pub fn query_input_mut(&mut self) -> &mut LineInput {
        &mut self.query
    }

    pub fn set_query(&mut self, text: impl Into<String>) {
        self.query.set_text(text);
    }

    pub fn replacement(&self) -> &str {
        self.replacement.text()
    }

    pub fn replacement_input(&self) -> &LineInput {
        &self.replacement
    }

    pub fn replacement_input_mut(&mut self) -> &mut LineInput {
        &mut self.replacement
    }

    pub fn set_replacement(&mut self, text: impl Into<String>) {
        self.replacement.set_text(text);
    }

    pub fn active_field(&self) -> FindBarField {
        self.active_field
    }

    pub fn set_active_field(&mut self, field: FindBarField) {
        if field == FindBarField::Replacement && !self.replace_open {
            self.replace_open = true;
        }
        self.active_field = field;
    }

    pub fn toggle_field(&mut self) {
        if !self.replace_open {
            return;
        }
        self.active_field = match self.active_field {
            FindBarField::Query => FindBarField::Replacement,
            FindBarField::Replacement => FindBarField::Query,
        };
    }

    pub fn active_input(&self) -> &LineInput {
        match self.active_field {
            FindBarField::Query => &self.query,
            FindBarField::Replacement => &self.replacement,
        }
    }

    pub fn active_input_mut(&mut self) -> &mut LineInput {
        match self.active_field {
            FindBarField::Query => &mut self.query,
            FindBarField::Replacement => &mut self.replacement,
        }
    }

    pub fn is_replace_open(&self) -> bool {
        self.replace_open
    }

    pub fn set_replace_open(&mut self, open: bool) {
        self.replace_open = open;
        if !open {
            self.active_field = FindBarField::Query;
        }
    }

    pub fn toggle_replace_open(&mut self) {
        self.set_replace_open(!self.replace_open);
    }

    pub fn is_case_sensitive(&self) -> bool {
        self.case_sensitive
    }

    pub fn toggle_case_sensitive(&mut self) {
        self.case_sensitive = !self.case_sensitive;
    }

    pub fn matches(&self) -> &[Range<usize>] {
        &self.matches
    }

    pub fn active_match_index(&self) -> Option<usize> {
        self.active_match
    }

    pub fn active_match_range(&self) -> Option<Range<usize>> {
        self.active_match
            .and_then(|idx| self.matches.get(idx).cloned())
    }

    pub fn match_count_label(&self) -> String {
        if self.query.text().is_empty() {
            return String::new();
        }
        if self.matches.is_empty() {
            return "No matches".to_owned();
        }
        format!(
            "{} of {}",
            self.active_match.unwrap_or(0) + 1,
            self.matches.len()
        )
    }

    pub fn recompute_matches(&mut self, haystack: &str, prefer_offset: usize) {
        self.matches = find_all_matches(haystack, self.query.text(), self.case_sensitive);
        if self.matches.is_empty() {
            self.active_match = None;
            return;
        }
        let chosen = self
            .matches
            .iter()
            .position(|r| r.start >= prefer_offset)
            .unwrap_or(0);
        self.active_match = Some(chosen);
    }

    pub fn next_match(&mut self) -> Option<Range<usize>> {
        let len = self.matches.len();
        if len == 0 {
            self.active_match = None;
            return None;
        }
        let next = match self.active_match {
            Some(idx) => (idx + 1) % len,
            None => 0,
        };
        self.active_match = Some(next);
        self.matches.get(next).cloned()
    }

    pub fn prev_match(&mut self) -> Option<Range<usize>> {
        let len = self.matches.len();
        if len == 0 {
            self.active_match = None;
            return None;
        }
        let prev = match self.active_match {
            Some(idx) => (idx + len - 1) % len,
            None => len - 1,
        };
        self.active_match = Some(prev);
        self.matches.get(prev).cloned()
    }
}

pub fn find_all_matches(haystack: &str, needle: &str, case_sensitive: bool) -> Vec<Range<usize>> {
    if needle.is_empty() || haystack.is_empty() {
        return Vec::new();
    }
    if case_sensitive {
        let mut out = Vec::new();
        let mut start = 0;
        while start <= haystack.len() {
            let Some(rel) = haystack[start..].find(needle) else {
                break;
            };
            let match_start = start + rel;
            let match_end = match_start + needle.len();
            out.push(match_start..match_end);
            start = match_end;
        }
        return out;
    }

    if needle.is_ascii() {
        let h_bytes = haystack.as_bytes();
        let n_bytes = needle.as_bytes();
        let n_len = n_bytes.len();
        if n_len > h_bytes.len() {
            return Vec::new();
        }
        let mut out = Vec::new();
        let mut i = 0;
        while i + n_len <= h_bytes.len() {
            if h_bytes[i..i + n_len].eq_ignore_ascii_case(n_bytes) {
                out.push(i..i + n_len);
                i += n_len;
            } else {
                i += 1;
            }
        }
        return out;
    }

    let needle_lower: Vec<char> = needle.chars().flat_map(char::to_lowercase).collect();
    if needle_lower.is_empty() {
        return Vec::new();
    }
    let hay_chars: Vec<(usize, usize, Vec<char>)> = haystack
        .char_indices()
        .map(|(idx, ch)| (idx, idx + ch.len_utf8(), ch.to_lowercase().collect()))
        .collect();
    let mut out = Vec::new();
    let mut ci = 0;
    while ci < hay_chars.len() {
        let mut ni = 0;
        let mut cj = ci;
        let mut matched = true;
        while ni < needle_lower.len() {
            if cj >= hay_chars.len() {
                matched = false;
                break;
            }
            let folded = &hay_chars[cj].2;
            if ni + folded.len() > needle_lower.len()
                || needle_lower[ni..ni + folded.len()] != folded[..]
            {
                matched = false;
                break;
            }
            ni += folded.len();
            cj += 1;
        }
        if matched && cj > ci {
            let start = hay_chars[ci].0;
            let end = hay_chars[cj - 1].1;
            out.push(start..end);
            ci = cj;
        } else {
            ci += 1;
        }
    }
    out
}
