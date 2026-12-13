use std::ops::Range;

use anthology_parse::{Document, ObjectKind};
use anthology_text::Content;

use crate::motions::{line_of, snap_grapheme};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectScope {
    Inner,
    Around,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedObject {
    pub range: Range<usize>,
    pub linewise: bool,
}

/// Resolve `ih` / `ah` section text object (`SPEC.md:307`, Gate 0 C4).
/// - No-op in preamble/frontmatter before the first heading.
/// - `ah` includes heading line + body + trailing blank lines up to next heading with `level <= current`.
/// - `ih` selects body below heading excluding trailing blank lines; returns `None` when empty or all blank.
pub fn resolve_section(
    content: &Content,
    doc: &Document,
    scope: ObjectScope,
    cursor: usize,
) -> Option<ResolvedObject> {
    let sec = doc.object_at(ObjectKind::Section, cursor)?;
    match scope {
        ObjectScope::Around => Some(ResolvedObject {
            range: sec.outer.start..sec.outer.end,
            linewise: true,
        }),
        ObjectScope::Inner => {
            let body_start = sec.inner.start;
            let body_end = sec.inner.end;
            if body_start >= body_end {
                return None;
            }
            let first_line = line_of(content, body_start);
            let mut last_non_blank_end = None;
            let total_lines = content.line_count();
            for line in first_line..total_lines {
                let Ok(lr) = content.line_range(line) else {
                    break;
                };
                if lr.start >= body_end {
                    break;
                }
                if lr.start < body_start || lr.end > body_end {
                    continue;
                }
                if let Ok(cr) = content.line_content_range(line)
                    && let Ok(text) = content.slice(cr)
                    && !text.trim().is_empty()
                {
                    last_non_blank_end = Some(lr.end);
                }
            }
            let trimmed_end = last_non_blank_end?;
            if trimmed_end <= body_start {
                None
            } else {
                Some(ResolvedObject {
                    range: body_start..trimmed_end,
                    linewise: true,
                })
            }
        }
    }
}

/// Resolve inline Anthology text objects (`i$`/`a$`, `il`/`al`; `SPEC.md:308`, Gate 0 C4).
/// If cursor is inside a span, select it; otherwise seek forward on the current line only.
pub fn resolve_inline_object(
    content: &Content,
    doc: &Document,
    kind: ObjectKind,
    scope: ObjectScope,
    cursor: usize,
) -> Option<ResolvedObject> {
    let pick = |obj: anthology_parse::TextObject| {
        let span = match scope {
            ObjectScope::Inner => obj.inner,
            ObjectScope::Around => obj.outer,
        };
        ResolvedObject {
            range: span.start..span.end,
            linewise: false,
        }
    };
    if let Some(obj) = doc.object_at(kind, cursor) {
        return Some(pick(obj));
    }
    let line = line_of(content, snap_grapheme(content, cursor));
    let line_end = content.line_range(line).ok()?.end;
    let next = doc.next_object(kind, cursor)?;
    if next.outer.start < line_end {
        Some(pick(next))
    } else {
        None
    }
}

/// Resolve fenced code block text object (`ic` / `ac`; Gate 0 C4).
pub fn resolve_fenced_code(
    doc: &Document,
    scope: ObjectScope,
    cursor: usize,
) -> Option<ResolvedObject> {
    let obj = doc.object_at(ObjectKind::FencedCode, cursor)?;
    let span = match scope {
        ObjectScope::Inner => obj.inner,
        ObjectScope::Around => obj.outer,
    };
    Some(ResolvedObject {
        range: span.start..span.end,
        linewise: true,
    })
}

/// Resolve standard word text objects (`iw`/`aw`, `iW`/`aW`).
pub fn resolve_word_object(
    content: &Content,
    scope: ObjectScope,
    big_word: bool,
    cursor: usize,
) -> Option<ResolvedObject> {
    let text = content.text();
    let cur = snap_grapheme(content, cursor);
    if cur >= text.len() {
        return None;
    }
    let ch = text[cur..].chars().next()?;
    let cls = |c: char| -> u8 {
        if c.is_whitespace() {
            0
        } else if big_word || c.is_alphanumeric() || c == '_' {
            1
        } else {
            2
        }
    };
    let target_cls = cls(ch);
    let mut start = cur;
    for (idx, c) in text[..cur].char_indices().rev() {
        if cls(c) == target_cls && c != '\n' && c != '\r' {
            start = idx;
        } else {
            break;
        }
    }
    let mut end = cur + ch.len_utf8();
    for (rel, c) in text[end..].char_indices() {
        if cls(c) == target_cls && c != '\n' && c != '\r' {
            end = cur + ch.len_utf8() + rel + c.len_utf8();
        } else {
            break;
        }
    }
    if scope == ObjectScope::Around && target_cls != 0 {
        let mut trail = end;
        for (rel, c) in text[end..].char_indices() {
            if c == ' ' || c == '\t' {
                trail = end + rel + c.len_utf8();
            } else {
                break;
            }
        }
        if trail > end {
            end = trail;
        } else {
            for (idx, c) in text[..start].char_indices().rev() {
                if c == ' ' || c == '\t' {
                    start = idx;
                } else {
                    break;
                }
            }
        }
    }
    Some(ResolvedObject {
        range: snap_grapheme(content, start)..snap_grapheme(content, end),
        linewise: false,
    })
}

/// Resolve quote text objects (`i"`/`a"`, `i'`/`a'`, `` i` ``/`` a` ``) on the current line.
pub fn resolve_quote_object(
    content: &Content,
    quote: char,
    scope: ObjectScope,
    cursor: usize,
) -> Option<ResolvedObject> {
    let cur = snap_grapheme(content, cursor);
    let line = line_of(content, cur);
    let cr = content.line_content_range(line).ok()?;
    let line_text = content.slice(cr.clone()).ok()?;
    let positions: Vec<usize> = line_text
        .char_indices()
        .filter_map(|(i, c)| (c == quote).then_some(cr.start + i))
        .collect();
    for &[open, close] in positions.as_chunks::<2>().0 {
        if (open <= cur && cur <= close) || open >= cur {
            let range = match scope {
                ObjectScope::Inner => (open + quote.len_utf8())..close,
                ObjectScope::Around => open..(close + quote.len_utf8()),
            };
            return Some(ResolvedObject {
                range,
                linewise: false,
            });
        }
    }
    None
}

/// Resolve paired delimiter text objects (`(`, `[`, `{`, `<`).
pub fn resolve_pair_object(
    content: &Content,
    open: char,
    close: char,
    scope: ObjectScope,
    cursor: usize,
) -> Option<ResolvedObject> {
    let text = content.text();
    let cur = snap_grapheme(content, cursor);
    // Find enclosing pair (prefer innermost)
    let mut stack = Vec::new();
    let mut best: Option<(usize, usize)> = None;
    for (idx, ch) in text.char_indices() {
        if ch == open {
            stack.push(idx);
        } else if ch == close
            && let Some(o) = stack.pop()
            && o <= cur
            && cur <= idx
            && best.is_none_or(|(bo, bc)| (idx - o) < (bc - bo))
        {
            best = Some((o, idx));
        }
    }
    let (o, c) = best?;
    let range = match scope {
        ObjectScope::Inner => (o + open.len_utf8())..c,
        ObjectScope::Around => o..(c + close.len_utf8()),
    };
    Some(ResolvedObject {
        range,
        linewise: false,
    })
}

/// Resolve any text object by its character specifier (`h`, `$`, `l`, `c`, `w`, `W`, quotes, brackets).
pub fn resolve_text_object(
    content: &Content,
    doc: &Document,
    scope: ObjectScope,
    spec: char,
    cursor: usize,
) -> Option<ResolvedObject> {
    match spec {
        'h' => resolve_section(content, doc, scope, cursor),
        '$' => resolve_inline_object(content, doc, ObjectKind::Math, scope, cursor),
        'l' => resolve_inline_object(content, doc, ObjectKind::Link, scope, cursor),
        'c' => resolve_fenced_code(doc, scope, cursor),
        'w' => resolve_word_object(content, scope, false, cursor),
        'W' => resolve_word_object(content, scope, true, cursor),
        '"' | '\'' | '`' => resolve_quote_object(content, spec, scope, cursor),
        '(' | ')' | 'b' => resolve_pair_object(content, '(', ')', scope, cursor),
        '[' | ']' => resolve_pair_object(content, '[', ']', scope, cursor),
        '{' | '}' | 'B' => resolve_pair_object(content, '{', '}', scope, cursor),
        '<' | '>' => resolve_pair_object(content, '<', '>', scope, cursor),
        _ => None,
    }
}
