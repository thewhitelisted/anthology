use std::ops::Range;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LineEditOutcome {
    Ignored,
    Changed,
    Copied,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LineInput {
    text: String,
    anchor: usize,
    head: usize,
}

impl LineInput {
    pub fn new(text: impl Into<String>) -> Self {
        let text = text.into();
        let len = text.len();
        Self {
            text,
            anchor: len,
            head: len,
        }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn cursor(&self) -> usize {
        self.head
    }

    pub fn selection(&self) -> Range<usize> {
        self.anchor.min(self.head)..self.anchor.max(self.head)
    }

    pub fn has_selection(&self) -> bool {
        self.anchor != self.head
    }

    pub fn selected_text(&self) -> &str {
        &self.text[self.selection()]
    }

    pub fn before_cursor(&self) -> &str {
        &self.text[..self.head]
    }

    pub fn after_cursor(&self) -> &str {
        &self.text[self.head..]
    }

    pub fn set_text(&mut self, text: impl Into<String>) {
        self.text = text.into();
        let len = self.text.len();
        self.anchor = len;
        self.head = len;
    }

    pub fn clear(&mut self) {
        self.text.clear();
        self.anchor = 0;
        self.head = 0;
    }

    pub fn select_all(&mut self) {
        self.anchor = 0;
        self.head = self.text.len();
    }

    pub fn insert_str(&mut self, raw: &str) -> bool {
        let cleaned: String = raw
            .chars()
            .filter(|&c| c != '\r' && c != '\n' && !c.is_control())
            .collect();
        if cleaned.is_empty() && !self.has_selection() {
            return false;
        }
        let range = self.selection();
        let start = range.start;
        self.text.replace_range(range, &cleaned);
        let next = start + cleaned.len();
        self.anchor = next;
        self.head = next;
        true
    }

    pub fn copy_text(&self) -> Option<String> {
        if self.has_selection() {
            Some(self.selected_text().to_owned())
        } else if !self.text.is_empty() {
            Some(self.text.clone())
        } else {
            None
        }
    }

    pub fn cut_text(&mut self) -> Option<String> {
        if self.has_selection() {
            let range = self.selection();
            let cut = self.text[range.clone()].to_owned();
            let start = range.start;
            self.text.replace_range(range, "");
            self.anchor = start;
            self.head = start;
            Some(cut)
        } else if !self.text.is_empty() {
            let cut = std::mem::take(&mut self.text);
            self.anchor = 0;
            self.head = 0;
            Some(cut)
        } else {
            None
        }
    }

    pub fn move_left(&mut self, extend: bool) {
        if !extend && self.has_selection() {
            let start = self.selection().start;
            self.anchor = start;
            self.head = start;
            return;
        }
        let prev = prev_char_boundary(&self.text, self.head);
        self.head = prev;
        if !extend {
            self.anchor = prev;
        }
    }

    pub fn move_right(&mut self, extend: bool) {
        if !extend && self.has_selection() {
            let end = self.selection().end;
            self.anchor = end;
            self.head = end;
            return;
        }
        let next = next_char_boundary(&self.text, self.head);
        self.head = next;
        if !extend {
            self.anchor = next;
        }
    }

    pub fn move_word_left(&mut self, extend: bool) {
        let target = prev_word_boundary(&self.text, self.head);
        self.head = target;
        if !extend {
            self.anchor = target;
        }
    }

    pub fn move_word_right(&mut self, extend: bool) {
        let target = next_word_boundary(&self.text, self.head);
        self.head = target;
        if !extend {
            self.anchor = target;
        }
    }

    pub fn move_home(&mut self, extend: bool) {
        self.head = 0;
        if !extend {
            self.anchor = 0;
        }
    }

    pub fn move_end(&mut self, extend: bool) {
        let len = self.text.len();
        self.head = len;
        if !extend {
            self.anchor = len;
        }
    }

    pub fn backspace(&mut self) -> bool {
        if self.has_selection() {
            let range = self.selection();
            let start = range.start;
            self.text.replace_range(range, "");
            self.anchor = start;
            self.head = start;
            return true;
        }
        if self.head == 0 {
            return false;
        }
        let prev = prev_char_boundary(&self.text, self.head);
        self.text.replace_range(prev..self.head, "");
        self.anchor = prev;
        self.head = prev;
        true
    }

    pub fn delete_forward(&mut self) -> bool {
        if self.has_selection() {
            let range = self.selection();
            let start = range.start;
            self.text.replace_range(range, "");
            self.anchor = start;
            self.head = start;
            return true;
        }
        if self.head >= self.text.len() {
            return false;
        }
        let next = next_char_boundary(&self.text, self.head);
        self.text.replace_range(self.head..next, "");
        true
    }

    pub fn delete_word_backward(&mut self) -> bool {
        if self.has_selection() {
            return self.backspace();
        }
        if self.head == 0 {
            return false;
        }
        let start = prev_word_boundary(&self.text, self.head);
        self.text.replace_range(start..self.head, "");
        self.anchor = start;
        self.head = start;
        true
    }

    pub fn delete_to_start(&mut self) -> bool {
        if self.has_selection() {
            return self.backspace();
        }
        if self.head == 0 {
            return false;
        }
        self.text.replace_range(0..self.head, "");
        self.anchor = 0;
        self.head = 0;
        true
    }

    #[allow(clippy::too_many_arguments)]
    pub fn handle_key_edit(
        &mut self,
        key: &str,
        platform: bool,
        alt: bool,
        control: bool,
        shift: bool,
        text_input: Option<&str>,
        clipboard_read: impl FnOnce() -> Option<String>,
        clipboard_write: impl FnOnce(String),
    ) -> LineEditOutcome {
        let paste = key.eq_ignore_ascii_case("v") && (!alt || shift);
        if platform && !control && (!alt || paste) {
            if key.eq_ignore_ascii_case("a") {
                self.select_all();
                return LineEditOutcome::Changed;
            }
            if key.eq_ignore_ascii_case("c") {
                if let Some(text) = self.copy_text() {
                    clipboard_write(text);
                }
                return LineEditOutcome::Copied;
            }
            if key.eq_ignore_ascii_case("x") {
                if let Some(text) = self.cut_text() {
                    clipboard_write(text);
                    return LineEditOutcome::Changed;
                }
                return LineEditOutcome::Copied;
            }
            if paste {
                if let Some(text) = clipboard_read() {
                    let _ = self.insert_str(&text);
                }
                return LineEditOutcome::Changed;
            }
            if key == "backspace" {
                let _ = self.delete_to_start();
                return LineEditOutcome::Changed;
            }
            if key == "left" {
                self.move_home(shift);
                return LineEditOutcome::Changed;
            }
            if key == "right" {
                self.move_end(shift);
                return LineEditOutcome::Changed;
            }
            return LineEditOutcome::Ignored;
        }

        if key == "backspace" {
            if alt {
                let _ = self.delete_word_backward();
            } else {
                let _ = self.backspace();
            }
            return LineEditOutcome::Changed;
        }

        if key == "delete" {
            let _ = self.delete_forward();
            return LineEditOutcome::Changed;
        }

        if key == "left" && !control {
            if alt {
                self.move_word_left(shift);
            } else {
                self.move_left(shift);
            }
            return LineEditOutcome::Changed;
        }

        if key == "right" && !control {
            if alt {
                self.move_word_right(shift);
            } else {
                self.move_right(shift);
            }
            return LineEditOutcome::Changed;
        }

        if key == "home" && !control && !alt {
            self.move_home(shift);
            return LineEditOutcome::Changed;
        }

        if key == "end" && !control && !alt {
            self.move_end(shift);
            return LineEditOutcome::Changed;
        }

        if control && !alt && !platform {
            if key.eq_ignore_ascii_case("a") {
                self.move_home(shift);
                return LineEditOutcome::Changed;
            }
            if key.eq_ignore_ascii_case("e") {
                self.move_end(shift);
                return LineEditOutcome::Changed;
            }
            if key.eq_ignore_ascii_case("u") {
                let _ = self.delete_to_start();
                return LineEditOutcome::Changed;
            }
            if key.eq_ignore_ascii_case("w") {
                let _ = self.delete_word_backward();
                return LineEditOutcome::Changed;
            }
        }

        if !control
            && !alt
            && !platform
            && let Some(text) = text_input
        {
            let _ = self.insert_str(text);
            return LineEditOutcome::Changed;
        }

        LineEditOutcome::Ignored
    }
}

fn prev_char_boundary(text: &str, offset: usize) -> usize {
    let mut i = offset.min(text.len());
    if i == 0 {
        return 0;
    }
    i -= 1;
    while i > 0 && !text.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn next_char_boundary(text: &str, offset: usize) -> usize {
    let mut i = offset.min(text.len());
    if i >= text.len() {
        return text.len();
    }
    i += 1;
    while i < text.len() && !text.is_char_boundary(i) {
        i += 1;
    }
    i
}

fn is_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

fn prev_word_boundary(text: &str, offset: usize) -> usize {
    let slice = &text[..offset.min(text.len())];
    let mut iter = slice.char_indices().rev().peekable();
    while let Some(&(_, ch)) = iter.peek() {
        if ch.is_whitespace() {
            iter.next();
        } else {
            break;
        }
    }
    let Some(&(last_idx, last_ch)) = iter.peek() else {
        return 0;
    };
    let word_kind = is_word_char(last_ch);
    let mut boundary = last_idx;
    for (idx, ch) in iter {
        if is_word_char(ch) == word_kind && !ch.is_whitespace() {
            boundary = idx;
        } else {
            break;
        }
    }
    boundary
}

fn next_word_boundary(text: &str, offset: usize) -> usize {
    let start = offset.min(text.len());
    let slice = &text[start..];
    let mut iter = slice.char_indices().peekable();
    while let Some(&(_, ch)) = iter.peek() {
        if ch.is_whitespace() {
            iter.next();
        } else {
            break;
        }
    }
    let Some(&(_, first_ch)) = iter.peek() else {
        return text.len();
    };
    let word_kind = is_word_char(first_ch);
    for (idx, ch) in iter {
        if is_word_char(ch) != word_kind || ch.is_whitespace() {
            return start + idx;
        }
    }
    text.len()
}
