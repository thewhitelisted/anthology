use std::ops::Range;

use anthology_parse::{Block, BlockKind, Inline, Span};
use anthology_text::{SelectionKind, VisualKind};

use crate::editor_state::EditorState;
use crate::vim_host::selection_ranges_for_paint;

use super::{LinkPickerContext, escape_link_label, find_link_at_caret};

pub fn link_picker_start(state: &EditorState) -> Option<(LinkPickerContext, String)> {
    let text = state.text();
    let mut ranges = selection_ranges_for_paint(state);
    ranges.retain(|range| !range.is_empty());
    let range = match ranges.as_slice() {
        [] => return Some(start_at_caret(state, &text, state.selection().head)),
        [range] => range.clone(),
        _ => return None,
    };
    let blocks = state.document().blocks_in_range(range.clone());
    let whole_line = state.selection().kind == SelectionKind::Visual(VisualKind::Line);
    let range = one_line(&text, &blocks, range, whole_line)?;
    if range.is_empty() {
        return Some(start_at_caret(state, &text, range.start));
    }
    for inline in inlines(&blocks) {
        let Inline::Link {
            span,
            image,
            label,
            target,
            ..
        } = inline
        else {
            continue;
        };
        if span.end <= range.start || range.end <= span.start {
            continue;
        }
        if *image || range.start < span.start || span.end < range.end {
            return None;
        }
        let context = LinkPickerContext::EditLink {
            outer: span.start..span.end,
            label: label.slice(&text)?.to_owned(),
        };
        return Some((context, target.slice(&text)?.to_owned()));
    }
    let context = LinkPickerContext::WrapSelection {
        label: text.get(range.clone())?.to_owned(),
        range: range.clone(),
    };
    Some((context, without_marks(&text, &blocks, range)))
}

pub fn with_label_as_written(link: String, label: &str) -> String {
    match link.strip_prefix(&format!("[{}]", escape_link_label(label))) {
        Some(target) if !label.is_empty() => format!("[{label}]{target}"),
        _ => link,
    }
}

fn start_at_caret(state: &EditorState, text: &str, caret: usize) -> (LinkPickerContext, String) {
    match find_link_at_caret(text, state.document(), caret) {
        Some(link) => (
            LinkPickerContext::EditLink {
                outer: link.outer,
                label: link.label,
            },
            link.target,
        ),
        None => (
            LinkPickerContext::InsertAtCaret { offset: caret },
            String::new(),
        ),
    }
}

fn one_line(
    text: &str,
    blocks: &[Block],
    range: Range<usize>,
    whole_line: bool,
) -> Option<Range<usize>> {
    let selected = text.get(range.clone())?;
    let line = selected.strip_suffix('\n').unwrap_or(selected);
    if line.contains('\n') {
        return None;
    }
    if line.len() == selected.len() && !whole_line {
        return Some(range);
    }
    let end = range.start + line.trim_end_matches('\r').len();
    let nodes = || blocks.iter().flat_map(Block::nodes);
    let content = nodes()
        .find_map(|node| match &node.kind {
            BlockKind::Heading { content, .. } => overlap(content.span, range.start..end),
            BlockKind::Paragraph => overlap(node.span, range.start..end),
            _ => None,
        })
        .unwrap_or(range.start..end);
    let checkbox = nodes().find_map(|node| match &node.kind {
        BlockKind::ListItem(item) => item
            .task
            .map(|task| task.checkbox)
            .filter(|checkbox| checkbox.start == content.start && checkbox.end <= end),
        _ => None,
    });
    let Some(checkbox) = checkbox else {
        return Some(content);
    };
    let spaces = text.get(checkbox.end..content.end)?;
    Some(content.end - spaces.trim_start().len()..content.end)
}

fn overlap(span: Span, range: Range<usize>) -> Option<Range<usize>> {
    let shared = span.start.max(range.start)..span.end.min(range.end);
    (!shared.is_empty()).then_some(shared)
}

fn inlines(blocks: &[Block]) -> impl Iterator<Item = &Inline> {
    blocks
        .iter()
        .flat_map(Block::nodes)
        .flat_map(|node| &node.inlines)
}

fn without_marks(text: &str, blocks: &[Block], range: Range<usize>) -> String {
    let mut marks: Vec<Range<usize>> = inlines(blocks)
        .filter_map(|inline| match inline {
            Inline::Strong { span, content, .. } | Inline::Emphasis { span, content, .. } => {
                Some((*span, *content))
            }
            Inline::Code { span, content } => Some((*span, content.span)),
            _ => None,
        })
        .filter(|(span, _)| range.start <= span.start && span.end <= range.end)
        .flat_map(|(span, content)| [span.start..content.start, content.end..span.end])
        .collect();
    marks.sort_by_key(|mark| mark.start);
    let mut plain = String::new();
    let mut at = range.start;
    for mark in marks {
        plain.push_str(text.get(at..mark.start).unwrap_or_default());
        at = mark.end.max(at);
    }
    plain.push_str(text.get(at..range.end).unwrap_or_default());
    plain.replace('\t', " ").trim().to_owned()
}
