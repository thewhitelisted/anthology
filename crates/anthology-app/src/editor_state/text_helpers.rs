use anthology_parse::{BlockKind, Document};
use anthology_text::{AppliedEdit, Bias, Content, map_offset};

pub(super) fn initial_caret_offset(content: &Content, document: &Document) -> usize {
    if let Some(first) = document.blocks().first()
        && matches!(first.kind(), BlockKind::Frontmatter(_))
    {
        return snap_grapheme_back(content, first.span().end);
    }
    0
}

pub(super) fn edits_touch_line_of(
    content: &Content,
    applied: &[AppliedEdit],
    offset: usize,
) -> bool {
    let line_of = |at: usize| content.line_column(at).map(|(line, _)| line).ok();
    let Some(caret_line) = line_of(offset) else {
        return false;
    };
    applied.iter().enumerate().any(|(idx, edit)| {
        let later = &applied[idx + 1..];
        let start = line_of(map_offset(later, edit.inserted.start, Bias::Before));
        let end = line_of(map_offset(later, edit.inserted.end, Bias::After));
        matches!((start, end), (Some(s), Some(e)) if s <= caret_line && caret_line <= e)
    })
}

pub(super) fn earliest_changed_start(applied: &[AppliedEdit], fallback: usize) -> usize {
    if applied.is_empty() {
        return fallback;
    }
    applied
        .iter()
        .enumerate()
        .map(|(idx, edit)| map_offset(&applied[idx + 1..], edit.inserted.start, Bias::Before))
        .min()
        .unwrap_or(fallback)
}

pub(super) fn snap_char_back(content: &Content, offset: usize) -> usize {
    let mut off = offset.min(content.len_bytes());
    while off > 0 && !content.is_char_boundary(off) {
        off -= 1;
    }
    off
}

pub fn snap_grapheme_back(content: &Content, offset: usize) -> usize {
    let off = snap_char_back(content, offset);
    if content.is_grapheme_boundary(off) {
        off
    } else {
        content
            .prev_grapheme_boundary(off)
            .ok()
            .flatten()
            .unwrap_or(0)
    }
}

fn is_word_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

fn snap_str_char_back(text: &str, offset: usize) -> usize {
    let mut off = offset.min(text.len());
    while off > 0 && !text.is_char_boundary(off) {
        off -= 1;
    }
    off
}

pub(super) fn prev_word_boundary(text: &str, offset: usize) -> usize {
    let start = snap_str_char_back(text, offset);
    let slice = &text[..start];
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

pub(super) fn next_word_boundary(text: &str, offset: usize) -> usize {
    let start = snap_str_char_back(text, offset);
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

pub(super) fn has_surrounding_marker(text: &str, start: usize, end: usize, marker: &str) -> bool {
    let m = marker.len();
    if start < m || end + m > text.len() {
        return false;
    }
    if text.get(start - m..start) != Some(marker) || text.get(end..end + m) != Some(marker) {
        return false;
    }
    if marker == "*" {
        let double_before = start >= 2 && text.get(start - 2..start) == Some("**");
        let double_after = end + 2 <= text.len() && text.get(end..end + 2) == Some("**");
        if double_before && double_after {
            let triple_before = start >= 3 && text.get(start - 3..start) == Some("***");
            let triple_after = end + 3 <= text.len() && text.get(end..end + 3) == Some("***");
            return triple_before && triple_after;
        }
    }
    true
}

pub(super) fn has_inner_marker(selected: &str, marker: &str) -> bool {
    let m = marker.len();
    if selected.len() < 2 * m || !selected.starts_with(marker) || !selected.ends_with(marker) {
        return false;
    }
    if marker == "*"
        && selected.starts_with("**")
        && selected.ends_with("**")
        && !(selected.starts_with("***") && selected.ends_with("***"))
    {
        return false;
    }
    true
}

pub(super) fn word_range_at(text: &str, pos: usize) -> Option<(usize, usize)> {
    let pos = snap_str_char_back(text, pos);
    let before_is_word = text[..pos].chars().next_back().is_some_and(is_word_char);
    let after_is_word = text[pos..].chars().next().is_some_and(is_word_char);
    if !before_is_word && !after_is_word {
        return None;
    }
    let mut start = pos;
    for (idx, ch) in text[..pos].char_indices().rev() {
        if is_word_char(ch) {
            start = idx;
        } else {
            break;
        }
    }
    let mut end = pos;
    for (rel, ch) in text[pos..].char_indices() {
        if is_word_char(ch) {
            end = pos + rel + ch.len_utf8();
        } else {
            break;
        }
    }
    (start < end).then_some((start, end))
}
