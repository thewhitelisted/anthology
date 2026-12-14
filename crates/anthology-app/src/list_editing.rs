use std::ops::{Range, RangeInclusive};

use anthology_parse::{Block as ParsedBlock, BlockKind, Document};
use anthology_text::{AppliedEdit, Bias, Content, Edit, map_offset};

use crate::editor_state::EditorState;
use crate::task_line::{Block, Kind, Line, continue_line, toggle};

struct Blocks(Vec<ParsedBlock>);

impl Blocks {
    fn of(document: &Document) -> Self {
        Self(document.blocks())
    }

    fn covering(&self, line: Range<usize>) -> impl Iterator<Item = (&ParsedBlock, usize)> {
        let end = line.end.max(line.start + 1);
        self.0.iter().flat_map(move |block| {
            block
                .preorder()
                .filter(move |&idx| {
                    let span = block[idx].span;
                    span.start < end && line.start < span.end
                })
                .map(move |idx| (block, idx))
        })
    }

    fn line_block(&self, line: Range<usize>) -> Block {
        self.covering(line)
            .find_map(|(block, idx)| match &block[idx].kind {
                BlockKind::Heading { .. } => Some(Block::Heading),
                BlockKind::ThematicBreak => Some(Block::Rule),
                BlockKind::Frontmatter(_)
                | BlockKind::FencedCode { .. }
                | BlockKind::IndentedCode { .. }
                | BlockKind::DisplayMath { .. }
                | BlockKind::Html
                | BlockKind::LinkDefinitions => Some(Block::Verbatim),
                BlockKind::Paragraph
                | BlockKind::BlockQuote
                | BlockKind::List { .. }
                | BlockKind::ListItem(_) => None,
            })
            .unwrap_or(Block::Prose)
    }

    fn quote_depth(&self, line: Range<usize>) -> usize {
        self.covering(line)
            .filter(|(block, idx)| block[*idx].kind == BlockKind::BlockQuote)
            .count()
    }

    fn parent_item_marker(&self, marker_start: usize) -> Option<usize> {
        self.0.iter().find_map(|block| {
            let item = block.preorder().find(|&idx| {
                matches!(&block[idx].kind, BlockKind::ListItem(item) if item.marker.start == marker_start)
            })?;
            block
                .ancestors(item)
                .map(|idx| &block[idx].kind)
                .take_while(|kind| **kind != BlockKind::BlockQuote)
                .find_map(|kind| match kind {
                    BlockKind::ListItem(parent) => Some(parent.marker.start),
                    _ => None,
                })
        })
    }
}

fn quote_prefix(text: &[u8], depth: usize) -> (usize, usize) {
    let mut ends = vec![0];
    let mut at = 0;
    while ends.len() <= depth {
        let marker = at
            + text[at..]
                .iter()
                .take_while(|&&b| b == b' ' || b == b'\t')
                .count();
        if text.get(marker) != Some(&b'>') {
            break;
        }
        at = marker + 1;
        if text.get(at) == Some(&b' ') {
            at += 1;
        }
        ends.push(at);
    }
    let len = ends.len();
    (ends[len - 1], if len > 1 { ends[len - 2] } else { 0 })
}

fn leading_ws(text: &[u8]) -> usize {
    text.iter()
        .take_while(|&&b| b == b' ' || b == b'\t')
        .count()
}

fn line_text(content: &Content, line: usize) -> Option<(Range<usize>, Vec<u8>)> {
    let range = content.line_content_range(line).ok()?;
    let text = content.slice(range.clone()).ok()?.into_bytes();
    Some((range, text))
}

fn line_model(blocks: &Blocks, content: &Content, line: usize) -> Option<(Range<usize>, Line)> {
    let (range, text) = line_text(content, line)?;
    let (quote_len, quote_outer_len) = quote_prefix(&text, blocks.quote_depth(range.clone()));
    let marker_start = range.start + quote_len + leading_ws(&text[quote_len..]);
    let parent_indent = blocks.parent_item_marker(marker_start).and_then(|parent| {
        let (parent_line, parent_col) = content.line_column(parent).ok()?;
        let (parent_range, parent_text) = line_text(content, parent_line)?;
        let (parent_quote, _) = quote_prefix(&parent_text, blocks.quote_depth(parent_range));
        let before_marker = parent_text.get(parent_quote..parent_col)?;
        Some(
            before_marker
                .iter()
                .map(|&b| if b == b'\t' { b } else { b' ' })
                .collect(),
        )
    });
    let model = Line {
        block: blocks.line_block(range.clone()),
        text,
        quote_len,
        quote_outer_len,
        parent_indent,
    };
    Some((range, model))
}

pub fn line_models(state: &EditorState) -> Option<Vec<Line>> {
    let content = state.content()?;
    let blocks = Blocks::of(state.document());
    (0..content.line_count())
        .map(|line| line_model(&blocks, content, line).map(|(_, model)| model))
        .collect()
}

fn line_edit(range: Range<usize>, old: &[u8], new: &[u8]) -> Option<Edit> {
    let prefix = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    let room = old.len().min(new.len()) - prefix;
    let suffix = old
        .iter()
        .rev()
        .zip(new.iter().rev())
        .take(room)
        .take_while(|(a, b)| a == b)
        .count();
    let inserted = String::from_utf8(new[prefix..new.len() - suffix].to_vec()).ok()?;
    Some(Edit::new(
        range.start + prefix..range.end - suffix,
        inserted,
    ))
}

pub fn toggle_lines(
    state: &mut EditorState,
    kind: Kind,
    lines: RangeInclusive<usize>,
) -> Option<Vec<AppliedEdit>> {
    if state.is_read_only() {
        state.set_status_message("Buffer is read-only");
        return None;
    }
    let content = state.content()?;
    let (caret_line, caret_col) = content.line_column(state.selection().head).ok()?;
    let blocks = Blocks::of(state.document());
    let first = (*lines.start()).min(caret_line);
    let last = (*lines.end())
        .max(caret_line)
        .min(content.line_count().saturating_sub(1));
    let mut ranges = Vec::new();
    let mut models = Vec::new();
    for line in first..=last {
        let (range, model) = line_model(&blocks, content, line)?;
        ranges.push(range);
        models.push(model);
    }
    let result = toggle(
        kind,
        &models,
        lines.start() - first,
        lines.end() - first,
        (caret_line - first, caret_col),
    );
    if result.undo_steps == 0 {
        return None;
    }
    let edits: Vec<Edit> = ranges
        .iter()
        .zip(&models)
        .zip(&result.texts)
        .filter(|((_, model), new)| model.text != **new)
        .map(|((range, model), new)| line_edit(range.clone(), &model.text, new))
        .collect::<Option<_>>()?;
    let caret_start = ranges[caret_line - first].start;
    let applied = state.replace_ranges_with_edits(&edits)?;
    let caret = map_offset(&applied, caret_start, Bias::Before) + result.caret.1;
    state.set_caret(caret);
    Some(applied)
}

pub fn continue_at_caret(state: &mut EditorState) -> Option<Vec<AppliedEdit>> {
    if state.is_read_only() {
        return None;
    }
    let content = state.content()?;
    let head = state.selection().head;
    let (line, col) = content.line_column(head).ok()?;
    let line_ending = content.line_ending().as_str();
    let blocks = Blocks::of(state.document());
    let (range, model) = line_model(&blocks, content, line)?;
    let result = continue_line(&model, col);
    let new = result.lines.join(line_ending.as_bytes());
    let caret_offset = result.lines[..result.caret_line]
        .iter()
        .map(|l| l.len() + line_ending.len())
        .sum::<usize>()
        + result.caret_col;
    let start = range.start;
    let edit = line_edit(range, &model.text, &new)?;
    let applied = state.replace_ranges_with_edits(&[edit])?;
    let caret = map_offset(&applied, start, Bias::Before) + caret_offset;
    state.set_caret(caret);
    Some(applied)
}

pub fn enter(state: &mut EditorState) -> Option<Vec<AppliedEdit>> {
    let range = state.selected_range();
    if range.is_empty() {
        return continue_at_caret(state);
    }
    if !state.open_undo_session() {
        return None;
    }
    let applied = state
        .replace_range_with_edits(range, "")
        .map(|mut applied| {
            let continued = continue_at_caret(state).or_else(|| state.insert_newline_with_edits());
            applied.extend(continued.unwrap_or_default());
            applied
        });
    state.close_undo_session();
    applied
}

fn type_text(state: &mut EditorState, range: Range<usize>, text: &str) -> Option<Vec<AppliedEdit>> {
    let caret = range.start + text.len();
    let applied = if range.is_empty() && text.is_empty() {
        Vec::new()
    } else {
        state.replace_ranges_with_edits(&[Edit::new(range, text)])?
    };
    state.set_caret(caret);
    Some(applied)
}

fn replay_lines(
    state: &mut EditorState,
    edit: &Edit,
    applied: &mut Vec<AppliedEdit>,
) -> Option<()> {
    let line_ending = state.content()?.line_ending().as_str();
    let mut segments = edit.text.split(line_ending);
    applied.extend(type_text(state, edit.range.clone(), segments.next()?)?);
    for segment in segments {
        applied.extend(continue_at_caret(state).or_else(|| state.insert_newline_with_edits())?);
        let at = state.selection().head;
        applied.extend(type_text(state, at..at, segment)?);
    }
    Some(())
}

pub fn replay_typed(state: &mut EditorState, edit: &Edit) -> Option<Vec<AppliedEdit>> {
    let opened = !state.is_undo_session_open() && state.open_undo_session();
    let mut applied = Vec::new();
    let replayed = replay_lines(state, edit, &mut applied);
    if opened {
        state.close_undo_session();
    }
    (replayed.is_some() || !applied.is_empty()).then_some(applied)
}
