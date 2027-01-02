use anthology_parse::{BlockKind, Document, Inline};

pub(super) fn normalize_paste_line_endings(text: &str, line_ending: &str) -> String {
    if !text.contains('\r') && line_ending == "\n" {
        return text.to_owned();
    }
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\r' {
            if chars.peek() == Some(&'\n') {
                chars.next();
            }
            out.push_str(line_ending);
        } else if ch == '\n' {
            out.push_str(line_ending);
        } else {
            out.push(ch);
        }
    }
    out
}

pub(super) fn auto_close_pair(ch: u8) -> Option<u8> {
    match ch {
        b'(' => Some(b')'),
        b'[' => Some(b']'),
        b'{' => Some(b'}'),
        b'"' => Some(b'"'),
        b'`' => Some(b'`'),
        b'$' => Some(b'$'),
        _ => None,
    }
}

pub(super) fn is_closed_token(typed: &str) -> bool {
    typed.contains('(') && typed.ends_with(')')
}

pub(super) fn is_closing_delim(ch: u8) -> bool {
    matches!(ch, b')' | b']' | b'}' | b'"' | b'`' | b'$')
}

pub(super) fn is_escaped_at(text: &str, offset: usize) -> bool {
    let bytes = text.as_bytes();
    let mut i = offset.min(bytes.len());
    let mut backslashes = 0usize;
    while i > 0 && bytes[i - 1] == b'\\' {
        backslashes += 1;
        i -= 1;
    }
    backslashes % 2 == 1
}

pub(super) fn next_char_allows_autoclose(text: &str, offset: usize) -> bool {
    let Some(next) = text.get(offset..).and_then(|s| s.chars().next()) else {
        return true;
    };
    next.is_whitespace()
        || matches!(
            next,
            ')' | ']' | '}' | ',' | '.' | ';' | ':' | '"' | '`' | '$'
        )
}

pub(super) fn is_in_code_or_verbatim(document: &Document, offset: usize) -> bool {
    for block in document.blocks() {
        let span = block.span();
        if offset < span.start || offset > span.end {
            continue;
        }
        for node in block.nodes() {
            if matches!(
                node.kind,
                BlockKind::FencedCode { .. }
                    | BlockKind::IndentedCode { .. }
                    | BlockKind::Frontmatter(_)
                    | BlockKind::Html
            ) && offset >= node.span.start
                && offset <= node.span.end
            {
                return true;
            }
            for inline in &node.inlines {
                if let Inline::Code { span, .. } = inline
                    && offset > span.start
                    && offset < span.end
                {
                    return true;
                }
            }
        }
    }
    false
}
