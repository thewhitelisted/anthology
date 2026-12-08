#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comment {
    pub line: usize,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Scan {
    pub comments: Vec<Comment>,
    pub code: String,
}

pub fn has_word(text: &str, word: &str) -> bool {
    let joined = |inside: Option<char>, outside: Option<char>| {
        inside.is_some_and(is_word_char) && outside.is_some_and(is_word_char)
    };
    text.match_indices(word).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + word.len()..].chars().next();
        !joined(word.chars().next(), before) && !joined(word.chars().next_back(), after)
    })
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

struct Cursor {
    chars: Vec<char>,
    at: usize,
    line: usize,
    scan: Scan,
}

impl Cursor {
    fn new(source: &str) -> Cursor {
        Cursor {
            chars: source.chars().collect(),
            at: 0,
            line: 1,
            scan: Scan::default(),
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

    fn advance(&mut self, keep: bool) -> Option<char> {
        let c = self.peek(0)?;
        self.at += 1;
        if c == '\n' {
            self.line += 1;
        }
        let shown = if keep || c == '\n' { c } else { ' ' };
        self.scan.code.push(shown);
        Some(c)
    }

    fn skip(&mut self, count: usize) {
        for _ in 0..count {
            self.advance(false);
        }
    }

    fn line_comment(&mut self) {
        let (line, start) = (self.line, self.at);
        while self.peek(0).is_some_and(|c| c != '\n') {
            self.advance(false);
        }
        self.record(line, start);
    }

    fn block_comment(&mut self, open: &str, close: &str) {
        let (line, start) = (self.line, self.at);
        let mut depth = 0usize;
        while self.peek(0).is_some() {
            if self.starts_with(open) {
                depth += 1;
                self.skip(open.len());
            } else if self.starts_with(close) {
                depth -= 1;
                self.skip(close.len());
                if depth == 0 {
                    break;
                }
            } else {
                self.advance(false);
            }
        }
        self.record(line, start);
    }

    fn record(&mut self, line: usize, start: usize) {
        self.scan.comments.push(Comment {
            line,
            text: self.chars[start..self.at].iter().collect(),
        });
    }

    fn escaped(&mut self, quote: char) {
        self.advance(false);
        while let Some(c) = self.advance(false) {
            if c == '\\' {
                self.advance(false);
            } else if c == quote {
                break;
            }
        }
    }

    fn verbatim(&mut self, opener: usize, terminator: &str) {
        self.skip(opener);
        while self.peek(0).is_some() && !self.starts_with(terminator) {
            self.advance(false);
        }
        self.skip(terminator.len());
    }

    fn raw_string_hashes(&self) -> Option<usize> {
        if self.peek(0) != Some('r') {
            return None;
        }
        let before = self.previous();
        if before.is_some_and(is_word_char) && !matches!(before, Some('b' | 'c')) {
            return None;
        }
        let hashes = (1..)
            .take_while(|&ahead| self.peek(ahead) == Some('#'))
            .count();
        (self.peek(hashes + 1) == Some('"')).then_some(hashes)
    }

    fn raw_string(&mut self, hashes: usize) {
        let terminator = format!("\"{}", "#".repeat(hashes));
        self.verbatim(hashes + 2, &terminator);
    }

    fn char_literal(&mut self) {
        if self.peek(1) == Some('\\') {
            self.escaped('\'');
        } else if self.peek(2) == Some('\'') {
            self.skip(3);
        } else {
            self.advance(true);
        }
    }
}

pub fn rust(source: &str) -> Scan {
    let mut cursor = Cursor::new(source);
    while let Some(c) = cursor.peek(0) {
        if cursor.starts_with("//") {
            cursor.line_comment();
        } else if cursor.starts_with("/*") {
            cursor.block_comment("/*", "*/");
        } else if let Some(hashes) = cursor.raw_string_hashes() {
            cursor.raw_string(hashes);
        } else if c == '"' {
            cursor.escaped('"');
        } else if c == '\'' {
            cursor.char_literal();
        } else {
            cursor.advance(true);
        }
    }
    cursor.scan
}

pub fn lean(source: &str) -> Scan {
    let mut cursor = Cursor::new(source);
    while let Some(c) = cursor.peek(0) {
        if cursor.starts_with("--") {
            cursor.line_comment();
        } else if cursor.starts_with("/-") {
            cursor.block_comment("/-", "-/");
        } else if let Some(hashes) = cursor.raw_string_hashes() {
            cursor.raw_string(hashes);
        } else if c == '"' {
            cursor.escaped('"');
        } else if c == '\'' && !cursor.previous().is_some_and(is_word_char) {
            cursor.char_literal();
        } else {
            cursor.advance(true);
        }
    }
    cursor.scan
}

pub fn toml(source: &str) -> Scan {
    let mut cursor = Cursor::new(source);
    while let Some(c) = cursor.peek(0) {
        if cursor.starts_with("\"\"\"") {
            cursor.verbatim(3, "\"\"\"");
        } else if cursor.starts_with("'''") {
            cursor.verbatim(3, "'''");
        } else if c == '"' {
            cursor.escaped('"');
        } else if c == '\'' {
            cursor.verbatim(1, "'");
        } else if c == '#' {
            cursor.line_comment();
        } else {
            cursor.advance(true);
        }
    }
    cursor.scan
}

fn hash_comments(source: &str, quotes: &[char], starts_after: fn(char) -> bool) -> Scan {
    let mut cursor = Cursor::new(source);
    let mut quote = None;
    while let Some(c) = cursor.peek(0) {
        let before = cursor.previous();
        if c == '\n' {
            quote = None;
            cursor.advance(true);
        } else if let Some(open) = quote {
            if cursor.advance(false) == Some(open) {
                quote = None;
            }
        } else if c == '#' && before.is_none_or(starts_after) {
            cursor.line_comment();
        } else if quotes.contains(&c) && !before.is_some_and(char::is_alphanumeric) {
            quote = Some(c);
            cursor.advance(false);
        } else {
            cursor.advance(true);
        }
    }
    cursor.scan
}

pub fn yaml(source: &str) -> Scan {
    hash_comments(source, &['"', '\''], char::is_whitespace)
}

pub fn ignore_file(source: &str) -> Scan {
    hash_comments(source, &[], |before| before == '\n')
}

pub fn shell(source: &str) -> Scan {
    let mut scan = hash_comments(source, &[], |before| {
        before.is_whitespace() || ";&|()`".contains(before)
    });
    if source.starts_with("#!") {
        scan.comments.retain(|comment| comment.line != 1);
    }
    scan
}
