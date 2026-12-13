use anthology_parse::{Document, ObjectKind, Span};
use anthology_text::Content;

use crate::layout::{LayoutQuery, VisualLine};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JumpDirection {
    Next,
    Prev,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CharFind {
    pub ch: char,
    pub forward: bool,
    pub till: bool,
}

/// Snap any byte offset to a valid grapheme boundary in `0..=content.len_bytes()`.
pub fn snap_grapheme(content: &Content, offset: usize) -> usize {
    let mut o = offset.min(content.len_bytes());
    while o > 0 && !content.is_char_boundary(o) {
        o -= 1;
    }
    if content.is_grapheme_boundary(o) {
        o
    } else {
        content
            .prev_grapheme_boundary(o)
            .ok()
            .flatten()
            .unwrap_or(0)
    }
}

/// Return the 0-based line index containing `offset` (snapped to a grapheme boundary).
pub fn line_of(content: &Content, offset: usize) -> usize {
    let o = snap_grapheme(content, offset);
    content.line_column(o).map(|(l, _)| l).unwrap_or(0)
}

/// Clamp a Normal-mode block cursor off the line break on non-empty lines (`SPEC.md`, C2).
pub fn clamp_normal_caret(content: &Content, offset: usize) -> usize {
    let o = snap_grapheme(content, offset);
    let line = line_of(content, o);
    let Ok(cr) = content.line_content_range(line) else {
        return o;
    };
    if cr.start == cr.end {
        cr.start
    } else if o >= cr.end {
        content
            .prev_grapheme_boundary(cr.end)
            .ok()
            .flatten()
            .unwrap_or(cr.start)
    } else {
        o
    }
}

pub fn move_left(
    content: &Content,
    offset: usize,
    count: usize,
    allow_past_line_end: bool,
) -> usize {
    let mut cur = snap_grapheme(content, offset);
    let line = line_of(content, cur);
    let Ok(cr) = content.line_content_range(line) else {
        return cur;
    };
    for _ in 0..count {
        if cur <= cr.start {
            break;
        }
        if let Ok(Some(prev)) = content.prev_grapheme_boundary(cur) {
            cur = prev.max(cr.start);
        } else {
            break;
        }
    }
    if allow_past_line_end {
        cur
    } else {
        clamp_normal_caret(content, cur)
    }
}

pub fn move_right(
    content: &Content,
    offset: usize,
    count: usize,
    allow_past_line_end: bool,
) -> usize {
    let mut cur = snap_grapheme(content, offset);
    let line = line_of(content, cur);
    let Ok(cr) = content.line_content_range(line) else {
        return cur;
    };
    let limit = if allow_past_line_end {
        cr.end
    } else if cr.start == cr.end {
        cr.start
    } else {
        content
            .prev_grapheme_boundary(cr.end)
            .ok()
            .flatten()
            .unwrap_or(cr.start)
    };
    for _ in 0..count {
        if cur >= limit {
            break;
        }
        if let Ok(Some(next)) = content.next_grapheme_boundary(cur) {
            cur = next.min(limit);
        } else {
            break;
        }
    }
    cur
}

pub fn move_line_start(content: &Content, offset: usize) -> usize {
    let line = line_of(content, snap_grapheme(content, offset));
    content.line_range(line).map(|r| r.start).unwrap_or(0)
}

pub fn move_first_non_blank(content: &Content, offset: usize) -> usize {
    let line = line_of(content, snap_grapheme(content, offset));
    let Ok(cr) = content.line_content_range(line) else {
        return 0;
    };
    let Ok(text) = content.slice(cr.clone()) else {
        return cr.start;
    };
    for (idx, ch) in text.char_indices() {
        if !ch.is_whitespace() {
            return snap_grapheme(content, cr.start + idx);
        }
    }
    cr.start
}

pub fn move_line_end(content: &Content, offset: usize, count: usize, inclusive: bool) -> usize {
    let start_line = line_of(content, snap_grapheme(content, offset));
    let target_line =
        (start_line + count.saturating_sub(1)).min(content.line_count().saturating_sub(1));
    let Ok(cr) = content.line_content_range(target_line) else {
        return snap_grapheme(content, offset);
    };
    if inclusive {
        cr.end
    } else {
        clamp_normal_caret(content, cr.end)
    }
}

/// Logical vertical motion (`j` / `k`) with sticky grapheme column (Gate 0 C1, C5).
pub fn move_logical_vertical(
    content: &Content,
    offset: usize,
    down: bool,
    count: usize,
    sticky_col: Option<usize>,
    allow_past_line_end: bool,
) -> (usize, usize) {
    let cur = snap_grapheme(content, offset);
    let col = sticky_col.unwrap_or_else(|| content.grapheme_column(cur).unwrap_or(0));
    let line = line_of(content, cur);
    let max_line = content.line_count().saturating_sub(1);
    let target_line = if down {
        (line + count).min(max_line)
    } else {
        line.saturating_sub(count)
    };
    let raw = content
        .offset_at_grapheme_column(target_line, col)
        .unwrap_or(cur);
    let landed = if allow_past_line_end {
        raw
    } else {
        clamp_normal_caret(content, raw)
    };
    (landed, col)
}

/// Visual-line vertical motion (`gj` / `gk`) with sticky goal-x via `LayoutQuery` (Gate 0 C5).
pub fn move_visual_vertical(
    content: &Content,
    layout: &dyn LayoutQuery,
    offset: usize,
    down: bool,
    count: usize,
    sticky_x: Option<f32>,
    allow_past_line_end: bool,
) -> (usize, f32) {
    let cur = snap_grapheme(content, offset);
    let goal_x = sticky_x.unwrap_or_else(|| layout.x_of(cur));
    let mut vline = layout.visual_line_at(cur);
    for _ in 0..count {
        let next = if down {
            layout.visual_line_below(vline)
        } else {
            layout.visual_line_above(vline)
        };
        if let Some(nl) = next {
            vline = nl;
        } else {
            break;
        }
    }
    let raw = snap_grapheme(content, layout.offset_at_x(vline, goal_x));
    let landed = if allow_past_line_end {
        raw
    } else {
        clamp_normal_caret(content, raw)
    };
    (landed, goal_x)
}

pub fn move_file_start(content: &Content, count: Option<usize>) -> usize {
    let target_line = count
        .map(|n| n.saturating_sub(1))
        .unwrap_or(0)
        .min(content.line_count().saturating_sub(1));
    let start = content
        .line_range(target_line)
        .map(|r| r.start)
        .unwrap_or(0);
    move_first_non_blank(content, start)
}

pub fn move_file_end(content: &Content, count: Option<usize>) -> usize {
    let mut max_line = content.line_count().saturating_sub(1);
    if max_line > 0
        && let Ok(last) = content.line_range(max_line)
        && last.start == last.end
    {
        max_line -= 1;
    }
    let target_line = match count {
        Some(n) => n.saturating_sub(1).min(max_line),
        None => max_line,
    };
    let start = content
        .line_range(target_line)
        .map(|r| r.start)
        .unwrap_or(0);
    move_first_non_blank(content, start)
}

fn char_class(ch: char, big_word: bool) -> u8 {
    if ch.is_whitespace() {
        0
    } else if big_word || ch.is_alphanumeric() || ch == '_' {
        1
    } else {
        2
    }
}

pub fn move_word_forward(content: &Content, offset: usize, count: usize, big_word: bool) -> usize {
    let text = content.text();
    let len = text.len();
    let mut cur = snap_grapheme(content, offset);
    for _ in 0..count {
        if cur >= len {
            break;
        }
        let mut iter = text[cur..].char_indices();
        let Some((_, first)) = iter.next() else {
            break;
        };
        let cls = char_class(first, big_word);
        let mut pos = cur + first.len_utf8();
        if cls != 0 {
            for (rel, ch) in iter.by_ref() {
                if char_class(ch, big_word) != cls {
                    pos = cur + rel;
                    break;
                }
                pos = cur + rel + ch.len_utf8();
            }
        }
        // Skip whitespace to start of next word
        let mut landed = pos;
        for (rel, ch) in text[pos..].char_indices() {
            if !ch.is_whitespace() {
                landed = pos + rel;
                break;
            }
            landed = pos + rel + ch.len_utf8();
        }
        cur = snap_grapheme(content, landed);
    }
    cur
}

pub fn move_word_backward(content: &Content, offset: usize, count: usize, big_word: bool) -> usize {
    let text = content.text();
    let mut cur = snap_grapheme(content, offset);
    for _ in 0..count {
        if cur == 0 {
            break;
        }
        let prefix = &text[..cur];
        let mut rev = prefix.char_indices().rev().peekable();
        // Skip whitespace backwards
        while let Some(&(_, ch)) = rev.peek() {
            if ch.is_whitespace() {
                rev.next();
            } else {
                break;
            }
        }
        let Some((mut start, first)) = rev.next() else {
            cur = 0;
            break;
        };
        let cls = char_class(first, big_word);
        for (idx, ch) in rev {
            if char_class(ch, big_word) == cls {
                start = idx;
            } else {
                break;
            }
        }
        cur = snap_grapheme(content, start);
    }
    cur
}

pub fn move_word_end(content: &Content, offset: usize, count: usize, big_word: bool) -> usize {
    let text = content.text();
    let len = text.len();
    let mut cur = snap_grapheme(content, offset);
    for _ in 0..count {
        let Ok(Some(next)) = content.next_grapheme_boundary(cur) else {
            break;
        };
        if next >= len {
            break;
        }
        let mut iter = text[next..].char_indices().peekable();
        // Skip leading whitespace
        while let Some(&(_, ch)) = iter.peek() {
            if ch.is_whitespace() {
                iter.next();
            } else {
                break;
            }
        }
        let Some((rel0, first)) = iter.next() else {
            break;
        };
        let cls = char_class(first, big_word);
        let mut last_start = next + rel0;
        for (rel, ch) in iter {
            if char_class(ch, big_word) == cls {
                last_start = next + rel;
            } else {
                break;
            }
        }
        cur = snap_grapheme(content, last_start);
    }
    cur
}

pub fn find_char_on_line(
    content: &Content,
    offset: usize,
    find: CharFind,
    count: usize,
) -> Option<usize> {
    let cur = snap_grapheme(content, offset);
    let line = line_of(content, cur);
    let cr = content.line_content_range(line).ok()?;
    let line_text = content.slice(cr.clone()).ok()?;
    let rel_cur = cur.saturating_sub(cr.start);
    let mut hits = 0usize;
    let mut target_rel = None;
    if find.forward {
        for (idx, ch) in line_text.char_indices() {
            if idx > rel_cur && ch == find.ch {
                hits += 1;
                if hits == count {
                    target_rel = Some(idx);
                    break;
                }
            }
        }
        let found = cr.start + target_rel?;
        if find.till {
            content.prev_grapheme_boundary(found).ok().flatten()
        } else {
            Some(snap_grapheme(content, found))
        }
    } else {
        for (idx, ch) in line_text.char_indices().rev() {
            if idx < rel_cur && ch == find.ch {
                hits += 1;
                if hits == count {
                    target_rel = Some(idx);
                    break;
                }
            }
        }
        let found = cr.start + target_rel?;
        if find.till {
            content.next_grapheme_boundary(found).ok().flatten()
        } else {
            Some(snap_grapheme(content, found))
        }
    }
}

/// `%` bracket matching on the current line / buffer.
pub fn match_bracket(content: &Content, offset: usize) -> Option<usize> {
    let text = content.text();
    let cur = snap_grapheme(content, offset);
    let line = line_of(content, cur);
    let cr = content.line_content_range(line).ok()?;
    let pairs = [('(', ')'), ('[', ']'), ('{', '}')];

    // Find bracket at or after cursor on the current line
    let mut start_pos = None;
    for (rel, ch) in text[cur..cr.end].char_indices() {
        if pairs.iter().any(|&(o, c)| ch == o || ch == c) {
            start_pos = Some((cur + rel, ch));
            break;
        }
    }
    let (pos, ch) = start_pos?;
    if let Some(&(_, close)) = pairs.iter().find(|&&(o, _)| o == ch) {
        let mut depth = 0usize;
        for (rel, c) in text[pos..].char_indices() {
            if c == ch {
                depth += 1;
            } else if c == close {
                depth -= 1;
                if depth == 0 {
                    return Some(snap_grapheme(content, pos + rel));
                }
            }
        }
        None
    } else if let Some(&(open, _)) = pairs.iter().find(|&&(_, c)| c == ch) {
        let mut depth = 0usize;
        for (idx, c) in text[..pos + ch.len_utf8()].char_indices().rev() {
            if c == ch {
                depth += 1;
            } else if c == open {
                depth -= 1;
                if depth == 0 {
                    return Some(snap_grapheme(content, idx));
                }
            }
        }
        None
    } else {
        None
    }
}

/// Counted structural jump (`]]`/`[[`, `]$`/`[$`, `]k`/`[k`, `]-`/`[-`; Gate 0 C4).
/// Clamps to the last/first available target when count exceeds remaining targets;
/// returns `None` (no-op) if no target exists in that direction.
pub fn structural_jump(
    doc: &Document,
    kind: ObjectKind,
    dir: JumpDirection,
    cursor: usize,
    count: usize,
) -> Option<usize> {
    let steps = count.max(1);
    let mut pos = cursor;
    let mut moved = false;
    for _ in 0..steps {
        let next = match dir {
            JumpDirection::Next => doc.next_object(kind, pos),
            JumpDirection::Prev => doc.prev_object(kind, pos),
        };
        if let Some(obj) = next {
            pos = obj.outer.start;
            moved = true;
        } else {
            break;
        }
    }
    moved.then_some(pos)
}

/// Counted diagnostic jump (`]d`/`[d`; Gate 0 C4). Clamps to last/first available target.
pub fn diagnostic_jump(
    diagnostics: &[Span],
    dir: JumpDirection,
    cursor: usize,
    count: usize,
) -> Option<usize> {
    let steps = count.max(1);
    let mut pos = cursor;
    let mut moved = false;
    for _ in 0..steps {
        let next = match dir {
            JumpDirection::Next => diagnostics
                .iter()
                .map(|s| s.start)
                .filter(|&s| s > pos)
                .min(),
            JumpDirection::Prev => diagnostics
                .iter()
                .map(|s| s.start)
                .filter(|&s| s < pos)
                .max(),
        };
        if let Some(target) = next {
            pos = target;
            moved = true;
        } else {
            break;
        }
    }
    moved.then_some(pos)
}

/// Count visual lines from `first` to `last` inclusive via `LayoutQuery`.
pub fn viewport_lines(layout: &dyn LayoutQuery) -> Vec<VisualLine> {
    let vp = layout.viewport();
    let mut lines = vec![vp.first];
    let mut cur = vp.first;
    while cur != vp.last {
        if let Some(below) = layout.visual_line_below(cur) {
            lines.push(below);
            cur = below;
        } else {
            break;
        }
    }
    lines
}

/// `Ctrl-D` / `Ctrl-U` half-page scroll + caret move (Gate 0 C5).
pub fn scroll_half_page(
    content: &Content,
    layout: &dyn LayoutQuery,
    offset: usize,
    down: bool,
    count: Option<usize>,
) -> (usize, VisualLine) {
    let vp_lines = viewport_lines(layout);
    let half = count.unwrap_or_else(|| (vp_lines.len() / 2).max(1));
    let mut first = layout.viewport().first;
    let mut cur_line = layout.visual_line_at(snap_grapheme(content, offset));
    for _ in 0..half {
        let next_first = if down {
            layout.visual_line_below(first)
        } else {
            layout.visual_line_above(first)
        };
        if let Some(nf) = next_first {
            first = nf;
        }
        let next_cur = if down {
            layout.visual_line_below(cur_line)
        } else {
            layout.visual_line_above(cur_line)
        };
        if let Some(nc) = next_cur {
            cur_line = nc;
        }
    }
    let caret = move_first_non_blank(content, cur_line.start);
    (caret, first)
}

/// `zz` / `zt` / `zb` viewport scroll target (Gate 0 C5).
pub fn scroll_align_caret(layout: &dyn LayoutQuery, offset: usize, align: char) -> VisualLine {
    let cur = layout.visual_line_at(offset);
    let vp_len = viewport_lines(layout).len();
    let up_steps = match align {
        't' => 0,
        'z' => vp_len / 2,
        'b' => vp_len.saturating_sub(1),
        _ => 0,
    };
    let mut first = cur;
    for _ in 0..up_steps {
        if let Some(above) = layout.visual_line_above(first) {
            first = above;
        } else {
            break;
        }
    }
    first
}

/// `H` / `M` / `L` viewport caret target (Gate 0 C5).
pub fn viewport_jump(
    content: &Content,
    layout: &dyn LayoutQuery,
    which: char,
    count: usize,
) -> usize {
    let lines = viewport_lines(layout);
    if lines.is_empty() {
        return 0;
    }
    let idx = match which {
        'H' => count.saturating_sub(1).min(lines.len() - 1),
        'M' => lines.len() / 2,
        'L' => lines.len().saturating_sub(count.max(1)),
        _ => 0,
    };
    move_first_non_blank(content, lines[idx].start)
}
