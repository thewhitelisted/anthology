#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ScannedRust {
    pub code: String,
    pub production_code: String,
    pub production_strings: Vec<(usize, String)>,
}

pub fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

pub fn has_ident(text: &str, ident: &str) -> bool {
    text.match_indices(ident).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + ident.len()..].chars().next();
        !before.is_some_and(is_ident_char) && !after.is_some_and(is_ident_char)
    })
}

pub fn has_fn_def(code: &str, fn_name: &str) -> bool {
    for (at, _) in code.match_indices(fn_name) {
        let after = code[at + fn_name.len()..].chars().next();
        if after.is_some_and(is_ident_char) {
            continue;
        }
        let prefix = code[..at].trim_end();
        if let Some(before_fn) = prefix.strip_suffix("fn") {
            let before = before_fn.chars().next_back();
            if !before.is_some_and(is_ident_char) && prefix.len() < at {
                return true;
            }
        }
    }
    false
}

struct Cursor {
    chars: Vec<char>,
    at: usize,
    line: usize,
    scan: ScannedRust,
}

impl Cursor {
    fn new(source: &str) -> Self {
        Self {
            chars: source.chars().collect(),
            at: 0,
            line: 1,
            scan: ScannedRust::default(),
        }
    }

    fn peek(&self, ahead: usize) -> Option<char> {
        self.chars.get(self.at + ahead).copied()
    }

    fn previous(&self) -> Option<char> {
        self.at.checked_sub(1).map(|at| self.chars[at])
    }

    fn starts_with(&self, text: &str) -> bool {
        text.chars()
            .enumerate()
            .all(|(ahead, c)| self.peek(ahead) == Some(c))
    }

    fn advance(&mut self, keep_code: bool, keep_prod: bool) -> Option<char> {
        let c = self.peek(0)?;
        self.at += 1;
        if c == '\n' {
            self.line += 1;
        }
        self.scan
            .code
            .push(if keep_code || c == '\n' { c } else { ' ' });
        self.scan
            .production_code
            .push(if keep_prod || c == '\n' { c } else { ' ' });
        Some(c)
    }

    fn skip(&mut self, count: usize, keep_code: bool, keep_prod: bool) {
        for _ in 0..count {
            self.advance(keep_code, keep_prod);
        }
    }

    fn line_comment(&mut self) {
        while self.peek(0).is_some_and(|c| c != '\n') {
            self.advance(false, false);
        }
    }

    fn block_comment(&mut self) {
        let mut depth = 0usize;
        while self.peek(0).is_some() {
            if self.starts_with("/*") {
                depth += 1;
                self.skip(2, false, false);
            } else if self.starts_with("*/") {
                depth -= 1;
                self.skip(2, false, false);
                if depth == 0 {
                    break;
                }
            } else {
                self.advance(false, false);
            }
        }
    }

    fn raw_string_hashes(&self) -> Option<usize> {
        if self.peek(0) != Some('r') {
            return None;
        }
        let before = self.previous();
        if before.is_some_and(is_ident_char) && !matches!(before, Some('b' | 'c')) {
            return None;
        }
        let hashes = (1..)
            .take_while(|&ahead| self.peek(ahead) == Some('#'))
            .count();
        (self.peek(hashes + 1) == Some('"')).then_some(hashes)
    }

    fn raw_string(&mut self, hashes: usize, record: bool) {
        let start_line = self.line;
        self.skip(hashes + 2, false, false);
        let terminator = format!("\"{}", "#".repeat(hashes));
        let mut content = String::new();
        while self.peek(0).is_some() && !self.starts_with(&terminator) {
            if let Some(c) = self.advance(false, false)
                && record
            {
                content.push(c);
            }
        }
        self.skip(terminator.len(), false, false);
        if record {
            self.scan.production_strings.push((start_line, content));
        }
    }

    fn normal_string(&mut self, record: bool) {
        let start_line = self.line;
        self.advance(false, false);
        let mut content = String::new();
        while let Some(c) = self.advance(false, false) {
            if c == '\\' {
                if record {
                    content.push(c);
                }
                if let Some(escaped) = self.advance(false, false)
                    && record
                {
                    content.push(escaped);
                }
            } else if c == '"' {
                break;
            } else if record {
                content.push(c);
            }
        }
        if record {
            self.scan.production_strings.push((start_line, content));
        }
    }

    fn char_literal(&mut self, keep_prod: bool) {
        if self.peek(1) == Some('\\') {
            self.advance(false, false);
            while let Some(c) = self.advance(false, false) {
                if c == '\\' {
                    self.advance(false, false);
                } else if c == '\'' {
                    break;
                }
            }
        } else if self.peek(2) == Some('\'') {
            self.skip(3, false, false);
        } else {
            self.advance(true, keep_prod);
        }
    }

    fn cfg_test_attr_len(&self) -> Option<usize> {
        if self.peek(0) != Some('#') || self.peek(1) != Some('[') {
            return None;
        }
        let mut ahead = 0usize;
        let mut depth = 0usize;
        let mut compact = String::new();
        while let Some(c) = self.peek(ahead) {
            ahead += 1;
            if !c.is_whitespace() {
                compact.push(c);
            }
            match c {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
        }
        (compact == "#[cfg(test)]").then_some(ahead)
    }

    fn skip_attribute_in_test(&mut self) {
        let mut depth = 0usize;
        while let Some(c) = self.peek(0) {
            if self.starts_with("//") {
                self.line_comment();
            } else if self.starts_with("/*") {
                self.block_comment();
            } else if let Some(hashes) = self.raw_string_hashes() {
                self.raw_string(hashes, false);
            } else if c == '"' {
                self.normal_string(false);
            } else {
                self.advance(true, false);
                match c {
                    '[' => depth += 1,
                    ']' if depth > 0 => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn skip_cfg_test_item(&mut self) {
        let mut depth = 0usize;
        let mut seen_brace = false;
        while let Some(c) = self.peek(0) {
            if self.starts_with("//") {
                self.line_comment();
            } else if self.starts_with("/*") {
                self.block_comment();
            } else if let Some(hashes) = self.raw_string_hashes() {
                self.raw_string(hashes, false);
            } else if c == '"' {
                self.normal_string(false);
            } else if c == '\'' {
                self.char_literal(false);
            } else if depth == 0 && self.starts_with("#[") {
                self.skip_attribute_in_test();
            } else if c == '{' {
                depth += 1;
                seen_brace = true;
                self.advance(true, false);
            } else if c == '}' {
                self.advance(true, false);
                if depth > 0 {
                    depth -= 1;
                    if depth == 0 && seen_brace {
                        break;
                    }
                }
            } else if c == ';' && depth == 0 {
                self.advance(true, false);
                break;
            } else {
                self.advance(true, false);
            }
        }
    }
}

pub fn scan_rust(source: &str) -> ScannedRust {
    let mut cursor = Cursor::new(source);
    while let Some(c) = cursor.peek(0) {
        if cursor.starts_with("//") {
            cursor.line_comment();
        } else if cursor.starts_with("/*") {
            cursor.block_comment();
        } else if let Some(len) = cursor.cfg_test_attr_len() {
            cursor.skip(len, true, false);
            cursor.skip_cfg_test_item();
        } else if let Some(hashes) = cursor.raw_string_hashes() {
            cursor.raw_string(hashes, true);
        } else if c == '"' {
            cursor.normal_string(true);
        } else if c == '\'' {
            cursor.char_literal(true);
        } else {
            cursor.advance(true, true);
        }
    }
    cursor.scan
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn has_ident_respects_word_boundaries() {
        assert!(has_ident("fs::read_dir(&dir)", "read_dir"));
        assert!(has_ident("WalkDir::new(root)", "WalkDir"));
        assert!(!has_ident("my_read_dir(&dir)", "read_dir"));
        assert!(!has_ident("read_dir_all(&dir)", "read_dir"));
        assert!(!has_ident("MyWalkDir::new(root)", "WalkDir"));
    }

    #[test]
    fn scan_rust_strips_strings_and_comments_from_code() {
        let source = r##"
fn demo() {
    let a = "read_dir and WalkDir";
    let b = r#"read_dir inside raw string"#;
    let c = fs::read_dir(".");
}
"##;
        let scanned = scan_rust(source);
        let matching_lines: Vec<usize> = scanned
            .code
            .lines()
            .enumerate()
            .filter(|(_, line)| has_ident(line, "read_dir") || has_ident(line, "WalkDir"))
            .map(|(idx, _)| idx + 1)
            .collect();
        assert_eq!(matching_lines, vec![5]);
    }

    #[test]
    fn scan_rust_skips_cfg_test_for_production_strings_and_code() {
        let source = r#"
fn prod() -> &'static str {
    "@due(2026-01-01)"
}

#[cfg(test)]
mod tests {
    fn helper() -> &'static str {
        let _ = fs::read_dir(".");
        "@sched(2026-01-02)"
    }
}
"#;
        let scanned = scan_rust(source);
        assert_eq!(
            scanned.production_strings,
            vec![(3, "@due(2026-01-01)".to_owned())]
        );
        assert!(has_ident(&scanned.code, "read_dir"));
        assert!(!has_ident(&scanned.production_code, "read_dir"));
    }

    #[test]
    fn has_fn_def_detects_definitions_only() {
        assert!(has_fn_def(
            "pub fn task_line_range(a: &str) {}",
            "task_line_range"
        ));
        assert!(has_fn_def(
            "fn   enclosing_task(a: &str) {}",
            "enclosing_task"
        ));
        assert!(!has_fn_def(
            "let r = task_line_range(a, t);",
            "task_line_range"
        ));
        assert!(!has_fn_def("fn my_task_line_range() {}", "task_line_range"));
        assert!(!has_fn_def(
            "fn task_line_range_extra() {}",
            "task_line_range"
        ));
    }
}
