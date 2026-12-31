use std::collections::BTreeSet;
use std::ops::Range;

use anthology_parse::{
    Block, BlockKind, BlockNode, Document, Inline, Span, enclosing_task, is_on_task_line,
};
use anthology_text::{Content, Selection, SelectionKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaretShape {
    Bar,
    Block,
    Underline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CursorState {
    pub selection: Selection,
    pub shape: CaretShape,
}

impl CursorState {
    pub fn new(selection: Selection, shape: CaretShape) -> Self {
        Self { selection, shape }
    }

    pub fn bar(offset: usize) -> Self {
        Self {
            selection: Selection::caret(offset),
            shape: CaretShape::Bar,
        }
    }

    pub fn block(offset: usize) -> Self {
        Self {
            selection: Selection::caret(offset),
            shape: CaretShape::Block,
        }
    }

    pub fn underline(offset: usize) -> Self {
        Self {
            selection: Selection::caret(offset),
            shape: CaretShape::Underline,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RevealState {
    touched_lines: BTreeSet<usize>,
    revealed_inlines: Vec<Span>,
    revealed_blocks: Vec<Span>,
    ranges: Vec<Range<usize>>,
}

impl RevealState {
    pub fn ranges(&self) -> &[Range<usize>] {
        &self.ranges
    }

    pub fn is_line_touched(&self, line: usize) -> bool {
        self.touched_lines.contains(&line)
    }

    pub fn touches_line_range(&self, start_line: usize, end_line: usize) -> bool {
        self.touched_lines
            .range(start_line..=end_line)
            .next()
            .is_some()
    }

    pub fn is_inline_revealed(&self, span: Span) -> bool {
        self.revealed_inlines.contains(&span)
    }

    pub fn is_block_revealed(&self, span: Span) -> bool {
        self.revealed_blocks.contains(&span)
    }

    pub(crate) fn touched_lines_in(&self, lines: Range<usize>) -> impl Iterator<Item = usize> + '_ {
        self.touched_lines.range(lines).copied()
    }

    pub(crate) fn revealed_inlines(&self) -> &[Span] {
        &self.revealed_inlines
    }

    pub(crate) fn revealed_blocks(&self) -> &[Span] {
        &self.revealed_blocks
    }
}

pub fn compute_reveal(text: &Content, document: &Document, cursor: CursorState) -> RevealState {
    let selection = sanitize_selection(text, cursor.selection);
    let active_ranges = active_selection_ranges(text, selection);
    let touched_lines = compute_touched_lines(text, selection, &active_ranges);

    let mut revealed_inlines = Vec::new();
    let mut revealed_blocks = Vec::new();
    let mut raw_ranges: Vec<Range<usize>> = Vec::new();

    let len = text.len_bytes();
    let mut query_start = len;
    let mut query_end = 0usize;
    if let Some(&first_line) = touched_lines.first()
        && let Ok(r) = text.line_range(first_line)
    {
        query_start = query_start.min(r.start);
        query_end = query_end.max(r.end);
    }
    if let Some(&last_line) = touched_lines.last()
        && let Ok(r) = text.line_range(last_line)
    {
        query_start = query_start.min(r.start);
        query_end = query_end.max(r.end);
    }
    query_start = query_start.min(selection.head);
    query_end = query_end.max(selection.head.saturating_add(1).min(len));
    for r in &active_ranges {
        query_start = query_start.min(r.start);
        query_end = query_end.max(r.end);
    }

    if query_start < query_end {
        document.visit_blocks_in_range(query_start..query_end, |block_ref| {
            let block = block_ref.to_owned_block();
            for (idx, node) in block.nodes().iter().enumerate() {
                collect_block_reveal(
                    text,
                    &block,
                    idx,
                    node,
                    selection,
                    cursor.shape,
                    &active_ranges,
                    &touched_lines,
                    &mut revealed_inlines,
                    &mut revealed_blocks,
                    &mut raw_ranges,
                );

                let mut own_line_loaded = false;
                let mut own_line: Option<Range<usize>> = None;

                for inline in &node.inlines {
                    let span = inline.span();
                    if span.start >= span.end || span.end > len {
                        continue;
                    }
                    match inline {
                        Inline::Link { image: true, .. } => {
                            let on_touched_line = span_line_bounds(text, span).is_some_and(
                                |(first_line, last_line)| {
                                    touched_lines.range(first_line..=last_line).next().is_some()
                                },
                            );
                            if on_touched_line
                                || inline_is_revealed(span, selection, cursor.shape, &active_ranges)
                            {
                                revealed_inlines.push(span);
                                raw_ranges.push(span.start..span.end);
                            }
                        }
                        Inline::Code { .. }
                        | Inline::Math { .. }
                        | Inline::Link { image: false, .. }
                        | Inline::Autolink { .. }
                        | Inline::EmailAutolink { .. }
                        | Inline::Html { .. }
                        | Inline::Emphasis { .. }
                        | Inline::Strong { .. } => {
                            if inline_is_revealed(span, selection, cursor.shape, &active_ranges) {
                                revealed_inlines.push(span);
                                raw_ranges.push(span.start..span.end);
                            }
                        }
                        Inline::TaskToken { .. } | Inline::Priority { .. } => {
                            if inline_is_revealed(span, selection, cursor.shape, &active_ranges) {
                                if !own_line_loaded {
                                    own_line = task_line(text, &block, idx);
                                    own_line_loaded = true;
                                }
                                if is_on_task_line(span, own_line.as_ref()) {
                                    if !revealed_inlines.contains(&span) {
                                        revealed_inlines.push(span);
                                    }
                                    raw_ranges.push(span.start..span.end);
                                }
                            }
                        }
                        Inline::Tag { .. } => {
                            if inline_is_revealed(span, selection, cursor.shape, &active_ranges) {
                                if !revealed_inlines.contains(&span) {
                                    revealed_inlines.push(span);
                                }
                                raw_ranges.push(span.start..span.end);
                            }
                        }
                    }
                }
            }
        });
    }

    let ranges = normalize_revealed_ranges(text, raw_ranges);
    RevealState {
        touched_lines,
        revealed_inlines,
        revealed_blocks,
        ranges,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_block_reveal(
    text: &Content,
    block: &Block,
    node_idx: usize,
    node: &BlockNode,
    selection: Selection,
    shape: CaretShape,
    active_ranges: &[Range<usize>],
    touched_lines: &BTreeSet<usize>,
    revealed_inlines: &mut Vec<Span>,
    revealed_blocks: &mut Vec<Span>,
    raw_ranges: &mut Vec<Range<usize>>,
) {
    let len = text.len_bytes();
    if node.span.start >= node.span.end || node.span.end > len {
        return;
    }
    let Some((first_line, last_line)) = span_line_bounds(text, node.span) else {
        return;
    };
    let touches_block = touched_lines.range(first_line..=last_line).next().is_some();
    if !touches_block {
        return;
    }

    match &node.kind {
        BlockKind::Frontmatter(_) | BlockKind::DisplayMath { .. } => {
            revealed_blocks.push(node.span);
            let block_start = text
                .line_range(first_line)
                .map_or(node.span.start, |r| r.start);
            raw_ranges.push(block_start..node.span.end);
        }
        BlockKind::FencedCode { content, .. } => {
            revealed_blocks.push(node.span);
            if let Ok(open_line) = text.line_content_range(first_line)
                && open_line.start < open_line.end
            {
                raw_ranges.push(open_line);
            }
            let body_end_line = if content.lines.is_empty() {
                first_line
            } else {
                content
                    .lines
                    .last()
                    .and_then(|l| line_of_offset(text, l.start))
                    .unwrap_or(first_line)
            };
            if last_line > body_end_line
                && let Ok(close_line) = text.line_content_range(last_line)
                && close_line.start < close_line.end
            {
                raw_ranges.push(close_line);
            }
        }
        BlockKind::Heading { content, .. } => {
            if let Some((_, marker_range)) =
                transient_nested_list_item_marker(text, block, node_idx, |l| {
                    touched_lines.contains(&l)
                })
            {
                raw_ranges.push(marker_range);
                return;
            }
            revealed_blocks.push(node.span);
            for line in first_line..=last_line {
                if !touched_lines.contains(&line) {
                    continue;
                }
                let Ok(line_content) = text.line_content_range(line) else {
                    continue;
                };
                if let Some(heading_line) = content
                    .lines
                    .iter()
                    .find(|l| l.start >= line_content.start && l.end <= line_content.end)
                {
                    if line_content.start < heading_line.start {
                        raw_ranges.push(line_content.start..heading_line.start);
                    }
                    if heading_line.end < line_content.end {
                        raw_ranges.push(heading_line.end..line_content.end);
                    }
                } else if line_content.start < line_content.end {
                    raw_ranges.push(line_content);
                }
            }
        }
        BlockKind::ListItem(item) => {
            if let Some(task) = item.task {
                let prefix_span = Span {
                    start: item.marker.start,
                    end: task.checkbox.end,
                };
                if prefix_span.start < prefix_span.end
                    && inline_is_revealed(prefix_span, selection, shape, active_ranges)
                {
                    if !revealed_inlines.contains(&prefix_span) {
                        revealed_inlines.push(prefix_span);
                    }
                    raw_ranges.push(prefix_span.start..prefix_span.end);
                }
            } else if let Some(marker_line) = line_of_offset(text, item.marker.start)
                && touched_lines.contains(&marker_line)
                && item.marker.start < item.marker.end
            {
                raw_ranges.push(item.marker.start..item.marker.end);
            }
        }
        BlockKind::BlockQuote => {
            let depth = blockquote_depth(block, node_idx);
            for line in first_line..=last_line {
                if !touched_lines.contains(&line) {
                    continue;
                }
                if let Some(prefix) = blockquote_prefix_range(text, line, depth) {
                    raw_ranges.push(prefix);
                }
            }
        }
        BlockKind::ThematicBreak => {
            for line in first_line..=last_line {
                if !touched_lines.contains(&line) {
                    continue;
                }
                if let Ok(line_content) = text.line_content_range(line)
                    && line_content.start < line_content.end
                {
                    raw_ranges.push(line_content);
                }
            }
        }
        BlockKind::Paragraph
        | BlockKind::List { .. }
        | BlockKind::IndentedCode { .. }
        | BlockKind::Html
        | BlockKind::LinkDefinitions => {}
    }
}

pub(crate) fn task_line(text: &Content, block: &Block, node_idx: usize) -> Option<Range<usize>> {
    let task = enclosing_task(block, node_idx)?;
    text.line_content_range(line_of_offset(text, task.checkbox.start)?)
        .ok()
}

pub(crate) fn blockquote_depth(block: &Block, node_idx: usize) -> u8 {
    let count = std::iter::once(node_idx)
        .chain(block.ancestors(node_idx))
        .filter(|&idx| {
            matches!(
                block.node(idx).map(|n| &n.kind),
                Some(BlockKind::BlockQuote)
            )
        })
        .count();
    u8::try_from(count).unwrap_or(u8::MAX)
}

pub(crate) fn transient_nested_list_item_marker(
    text: &Content,
    block: &Block,
    node_idx: usize,
    is_line_touched: impl Fn(usize) -> bool,
) -> Option<(usize, Range<usize>)> {
    let node = block.node(node_idx)?;
    let BlockKind::Heading { level: 2, content } = &node.kind else {
        return None;
    };
    let parent_idx = node.parent?;
    if !matches!(
        block.node(parent_idx).map(|p| &p.kind),
        Some(BlockKind::ListItem(_))
    ) {
        return None;
    }
    let (first_line, last_line) = span_line_bounds(text, node.span)?;
    if last_line <= first_line || !is_line_touched(last_line) {
        return None;
    }
    let lc = text.line_content_range(last_line).ok()?;
    if content
        .lines
        .iter()
        .any(|l| l.start >= lc.start && l.end <= lc.end)
    {
        return None;
    }
    let bq_depth = blockquote_depth(block, node_idx);
    let slice = text.slice(lc.clone()).ok()?;
    let bytes = slice.as_bytes();
    let mut i = 0;
    for _ in 0..bq_depth {
        while matches!(bytes.get(i), Some(b' ' | b'\t')) {
            i += 1;
        }
        if bytes.get(i) != Some(&b'>') {
            break;
        }
        i += 1;
        if bytes.get(i) == Some(&b' ') {
            i += 1;
        }
    }
    while matches!(bytes.get(i), Some(b' ' | b'\t')) {
        i += 1;
    }
    if bytes.get(i) != Some(&b'-') {
        return None;
    }
    if !bytes[i + 1..].iter().all(|b| *b == b' ' || *b == b'\t') {
        return None;
    }
    Some((last_line, lc.start + i..lc.start + i + 1))
}

pub(crate) fn blockquote_prefix_range(
    text: &Content,
    line: usize,
    max_depth: u8,
) -> Option<Range<usize>> {
    if max_depth == 0 {
        return None;
    }
    let range = text.line_content_range(line).ok()?;
    let slice = text.slice(range.clone()).ok()?;
    let bytes = slice.as_bytes();
    let mut i = 0;
    let mut matched = 0u8;
    while matched < max_depth {
        let mut j = i;
        while j < bytes.len() && (bytes[j] == b' ' || bytes[j] == b'\t') {
            j += 1;
        }
        if bytes.get(j) != Some(&b'>') {
            break;
        }
        matched += 1;
        i = j + 1;
        if bytes.get(i) == Some(&b' ') {
            i += 1;
        }
    }
    (matched > 0).then_some(range.start..range.start + i)
}

fn inline_is_revealed(
    span: Span,
    selection: Selection,
    shape: CaretShape,
    active_ranges: &[Range<usize>],
) -> bool {
    match selection.kind {
        SelectionKind::Exclusive if selection.anchor == selection.head => {
            let caret = selection.head;
            match shape {
                CaretShape::Bar => span.start < caret && caret < span.end,
                CaretShape::Block | CaretShape::Underline => {
                    span.start <= caret && caret < span.end
                }
            }
        }
        SelectionKind::Exclusive | SelectionKind::Visual(_) => active_ranges.iter().any(|range| {
            range.start < range.end && span.start < range.end && range.start < span.end
        }),
    }
}

fn active_selection_ranges(text: &Content, selection: Selection) -> Vec<Range<usize>> {
    selection.ranges(text).unwrap_or_default()
}

fn compute_touched_lines(
    text: &Content,
    selection: Selection,
    active_ranges: &[Range<usize>],
) -> BTreeSet<usize> {
    let mut lines = BTreeSet::new();
    match selection.kind {
        SelectionKind::Exclusive if selection.anchor == selection.head => {
            if let Some(line) = line_of_offset(text, selection.head) {
                lines.insert(line);
            }
        }
        SelectionKind::Exclusive => {
            if let Some(line) = line_of_offset(text, selection.head) {
                lines.insert(line);
            }
            for range in active_ranges {
                insert_range_lines(text, range, &mut lines);
            }
        }
        SelectionKind::Visual(_) => {
            let anchor_line = line_of_offset(text, selection.anchor);
            let head_line = line_of_offset(text, selection.head);
            if let (Some(a), Some(h)) = (anchor_line, head_line) {
                let low = a.min(h);
                let high = a.max(h);
                for line in low..=high {
                    lines.insert(line);
                }
            }
            for range in active_ranges {
                insert_range_lines(text, range, &mut lines);
            }
        }
    }
    lines
}

fn insert_range_lines(text: &Content, range: &Range<usize>, out: &mut BTreeSet<usize>) {
    if range.start >= range.end {
        return;
    }
    let Some(first) = line_of_offset(text, range.start) else {
        return;
    };
    let last_offset = text
        .prev_grapheme_boundary(range.end)
        .ok()
        .flatten()
        .unwrap_or(range.start);
    let last = line_of_offset(text, last_offset).unwrap_or(first);
    for line in first..=last {
        out.insert(line);
    }
}

pub(crate) fn span_line_bounds(text: &Content, span: Span) -> Option<(usize, usize)> {
    if span.start >= span.end || span.end > text.len_bytes() {
        return None;
    }
    let first = text.line_of_byte(span.start);
    let last = text.line_of_byte(span.end - 1);
    Some((first, last))
}

pub(crate) fn line_of_offset(text: &Content, offset: usize) -> Option<usize> {
    Some(text.line_of_byte(offset))
}

pub(crate) fn snap_to_grapheme_back(text: &Content, offset: usize) -> usize {
    let mut off = offset.min(text.len_bytes());
    while off > 0 && !text.is_char_boundary(off) {
        off -= 1;
    }
    if text.is_grapheme_boundary(off) {
        off
    } else {
        text.prev_grapheme_boundary(off).ok().flatten().unwrap_or(0)
    }
}

pub(crate) fn snap_to_grapheme_forward(text: &Content, offset: usize) -> usize {
    let len = text.len_bytes();
    let mut off = offset.min(len);
    while off < len && !text.is_char_boundary(off) {
        off += 1;
    }
    if text.is_grapheme_boundary(off) {
        off
    } else {
        text.next_grapheme_boundary(off)
            .ok()
            .flatten()
            .unwrap_or(len)
    }
}

fn sanitize_selection(text: &Content, selection: Selection) -> Selection {
    Selection {
        anchor: snap_to_grapheme_back(text, selection.anchor),
        head: snap_to_grapheme_back(text, selection.head),
        kind: selection.kind,
    }
}

fn normalize_revealed_ranges(text: &Content, raw: Vec<Range<usize>>) -> Vec<Range<usize>> {
    let mut aligned: Vec<Range<usize>> = raw
        .into_iter()
        .filter_map(|range| {
            if range.start >= range.end {
                return None;
            }
            let start = snap_to_grapheme_back(text, range.start);
            let end = snap_to_grapheme_forward(text, range.end);
            (start < end).then_some(start..end)
        })
        .collect();

    aligned.sort_by_key(|r| (r.start, r.end));

    let mut merged: Vec<Range<usize>> = Vec::with_capacity(aligned.len());
    for range in aligned {
        if let Some(last) = merged.last_mut()
            && range.start <= last.end
        {
            if range.end > last.end {
                last.end = range.end;
            }
        } else {
            merged.push(range);
        }
    }
    merged
}
