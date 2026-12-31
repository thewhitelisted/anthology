use std::ops::Range;

use gpui::Hsla;

use crate::theme::EditorTheme;

const CODE_KEYWORDS: &[&str] = &[
    "as",
    "assert",
    "async",
    "await",
    "break",
    "catch",
    "class",
    "const",
    "continue",
    "crate",
    "def",
    "default",
    "elif",
    "else",
    "enum",
    "export",
    "false",
    "fn",
    "for",
    "from",
    "function",
    "if",
    "impl",
    "import",
    "in",
    "let",
    "loop",
    "match",
    "mod",
    "move",
    "mut",
    "None",
    "not",
    "null",
    "Ok",
    "or",
    "pub",
    "ref",
    "return",
    "self",
    "Self",
    "Some",
    "struct",
    "trait",
    "true",
    "True",
    "False",
    "try",
    "type",
    "undefined",
    "use",
    "var",
    "where",
    "while",
    "with",
    "yield",
    "and",
    "Err",
];

pub(crate) fn highlight_code_spans(line: &str, theme: &EditorTheme) -> Vec<(Range<usize>, Hsla)> {
    let bytes = line.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut spans: Vec<(Range<usize>, Hsla)> = Vec::new();
    let default_color = theme.text_secondary;

    let push_span = |spans: &mut Vec<(Range<usize>, Hsla)>, range: Range<usize>, color: Hsla| {
        if range.is_empty() {
            return;
        }
        if let Some((prev_range, prev_color)) = spans.last_mut()
            && *prev_color == color
            && prev_range.end == range.start
        {
            prev_range.end = range.end;
            return;
        }
        spans.push((range, color));
    };

    while i < len {
        let b = bytes[i];
        if b == b'#' || (b == b'/' && i + 1 < len && bytes[i + 1] == b'/') {
            push_span(&mut spans, i..len, theme.code_com);
            break;
        }
        if b == b'"' || b == b'\'' {
            let quote = b;
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    i += 2;
                    continue;
                }
                if bytes[i] == quote {
                    i += 1;
                    break;
                }
                i += 1;
            }
            push_span(&mut spans, start..i, theme.code_str);
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.' || bytes[i] == b'_')
            {
                i += 1;
            }
            push_span(&mut spans, start..i, theme.code_num);
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &line[start..i];
            let next_is_call = i < len && bytes[i] == b'(';
            let color = if CODE_KEYWORDS.contains(&word) {
                theme.code_kw
            } else if next_is_call {
                theme.code_fn
            } else {
                default_color
            };
            push_span(&mut spans, start..i, color);
            continue;
        }
        let ch_len = line[i..].chars().next().map_or(1, char::len_utf8);
        push_span(&mut spans, i..(i + ch_len), default_color);
        i += ch_len;
    }

    spans
}
