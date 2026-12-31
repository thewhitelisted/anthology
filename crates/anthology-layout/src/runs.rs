use std::cmp::Reverse;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::Range;

use anthology_parse::{
    Block, BlockKind, BlockNode, Document, Inline, Span, TaskState, is_on_task_line,
};
use anthology_text::Content;

use crate::reveal::{
    RevealState, blockquote_depth, blockquote_prefix_range, line_of_offset, snap_to_grapheme_back,
    snap_to_grapheme_forward, span_line_bounds, task_line, transient_nested_list_item_marker,
};
use crate::shaper::{
    BoxSize, Emphasis, InlineBoxKind, MathErrorInfo, MathMeasure, RunStyle, TextShaper,
};

pub(crate) struct FastHasher(u64);

impl Default for FastHasher {
    #[inline]
    fn default() -> Self {
        Self(0xcbf29ce484222325)
    }
}

impl FastHasher {
    const K: u64 = 0x517cc1b727220a95;

    #[inline]
    fn add_word(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(Self::K);
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let word = u64::from_ne_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            self.add_word(word);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let word = u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            self.add_word(u64::from(word));
            bytes = &bytes[4..];
        }
        for &b in bytes {
            self.add_word(u64::from(b));
        }
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_word(i as u64);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_word(i);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_word(u64::from(i));
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_word(u64::from(i));
    }
}

pub(crate) type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoxKind {
    InlineMath {
        tex: String,
    },
    DisplayMath {
        tex: String,
    },
    Frontmatter {
        tags: Vec<String>,
        aliases: Vec<String>,
    },
    Checkbox {
        state: TaskState,
    },
    TaskPill {
        text: String,
    },
    Image {
        alt: String,
        target: String,
    },
}

impl BoxKind {
    pub fn as_shaper_kind(&self) -> InlineBoxKind<'_> {
        match self {
            Self::InlineMath { tex } => InlineBoxKind::InlineMath { tex },
            Self::DisplayMath { tex } => InlineBoxKind::DisplayMath { tex },
            Self::Frontmatter { tags, aliases } => InlineBoxKind::Frontmatter {
                tags: tags.len(),
                aliases: aliases.len(),
            },
            Self::Checkbox { state } => InlineBoxKind::Checkbox { state: *state },
            Self::TaskPill { text } => InlineBoxKind::TaskPill { text },
            Self::Image { alt, target } => InlineBoxKind::Image { alt, target },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathErrorSpan {
    pub span: Range<usize>,
    pub error_range: Range<usize>,
    pub message: String,
    pub display: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenClass {
    Pill,
    Invalid,
    Plain,
}

pub type TokenClassifier = fn(&str) -> TokenClass;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RunKind {
    Text(RunStyle),
    Hidden,
    InlineBox(BoxKind),
}

#[derive(Debug, Clone, PartialEq)]
pub struct InlineRun {
    pub range: Range<usize>,
    pub kind: RunKind,
    pub x: f32,
    pub width: f32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LineBlockStyle {
    pub blockquote_depth: u8,
    pub in_fenced_code: bool,
    pub is_thematic_break: bool,
    pub is_heading: bool,
    pub is_setext_underline: bool,
    pub is_cancelled_task: bool,
    pub is_done_task: bool,
    pub task_text_start: Option<usize>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct LogicalRun {
    pub range: Range<usize>,
    pub kind: RunKind,
    pub pill_slot: bool,
    pub measured_box: Option<BoxSize>,
}

#[derive(Debug, Clone, PartialEq)]
pub(crate) struct CollapsedBlock {
    pub range: Range<usize>,
    pub box_kind: BoxKind,
    pub measured_box: Option<BoxSize>,
}

type LineMarks<T> = FastMap<usize, Vec<(Range<usize>, T)>>;

pub(crate) struct DocumentDecorations {
    pub collapsed: FastMap<usize, CollapsedBlock>,
    pub math_errors: Vec<MathErrorSpan>,
    line_styles: FastMap<usize, RunStyle>,
    line_block_styles: FastMap<usize, LineBlockStyle>,
    line_decorations: FastMap<usize, Vec<LogicalRun>>,
    line_emphasis: LineMarks<Emphasis>,
}

impl DocumentDecorations {
    pub(crate) fn build<S: TextShaper>(
        text: &Content,
        document: &Document,
        reveal: &RevealState,
        shaper: &S,
        classify: TokenClassifier,
    ) -> Self {
        Self::build_for_blocks(text, document.blocks(), reveal, shaper, classify)
    }

    pub(crate) fn build_for_blocks<S: TextShaper>(
        text: &Content,
        blocks: impl IntoIterator<Item = Block>,
        reveal: &RevealState,
        shaper: &S,
        classify: TokenClassifier,
    ) -> Self {
        let mut collapsed = FastMap::default();
        let mut math_errors = Vec::new();
        let mut line_styles = FastMap::default();
        let mut line_block_styles: FastMap<usize, LineBlockStyle> = FastMap::default();
        let mut line_decorations: FastMap<usize, Vec<LogicalRun>> = FastMap::default();
        let mut line_emphasis: LineMarks<Emphasis> = FastMap::default();
        let len = text.len_bytes();

        for block in blocks {
            for (idx, node) in block.nodes().iter().enumerate() {
                if node.span.start >= node.span.end || node.span.end > len {
                    continue;
                }
                let Some((first_line, last_line)) = span_line_bounds(text, node.span) else {
                    continue;
                };

                if let Some((marker_line, marker_range)) =
                    transient_nested_list_item_marker(text, &block, idx, |l| {
                        reveal.is_line_touched(l)
                    })
                {
                    push_dec(
                        &mut line_decorations,
                        marker_line,
                        marker_range,
                        RunKind::Text(RunStyle::SyntaxRevealed),
                    );
                } else {
                    record_line_block_style(
                        text,
                        &node.kind,
                        first_line,
                        last_line,
                        &mut line_block_styles,
                    );

                    match &node.kind {
                        BlockKind::Frontmatter(fm) if !reveal.is_block_revealed(node.span) => {
                            let start = text
                                .line_range(first_line)
                                .map_or(node.span.start, |r| r.start);
                            let end = snap_to_grapheme_forward(text, node.span.end);
                            if start < end {
                                collapsed.insert(
                                    first_line,
                                    CollapsedBlock {
                                        range: start..end,
                                        box_kind: BoxKind::Frontmatter {
                                            tags: fm.tags.clone(),
                                            aliases: fm.aliases.clone(),
                                        },
                                        measured_box: None,
                                    },
                                );
                            }
                            continue;
                        }
                        BlockKind::DisplayMath { content, .. }
                            if !reveal.is_block_revealed(node.span) =>
                        {
                            let start = text
                                .line_range(first_line)
                                .map_or(node.span.start, |r| r.start);
                            let end = snap_to_grapheme_forward(text, node.span.end);
                            if start < end {
                                let tex = text
                                    .slice(content.span.start..content.span.end)
                                    .unwrap_or_default();
                                match shaper.measure_math(&tex, true) {
                                    MathMeasure::Box(size) => {
                                        collapsed.insert(
                                            first_line,
                                            CollapsedBlock {
                                                range: start..end,
                                                box_kind: BoxKind::DisplayMath { tex },
                                                measured_box: Some(size),
                                            },
                                        );
                                        continue;
                                    }
                                    MathMeasure::Error(err) => {
                                        for line in first_line..=last_line {
                                            line_styles.insert(line, RunStyle::MathError);
                                        }
                                        math_errors.push(build_math_error_span(
                                            node.span,
                                            content.span,
                                            err,
                                            true,
                                        ));
                                        continue;
                                    }
                                }
                            }
                            continue;
                        }
                        _ => {}
                    }

                    if let Some(style) = base_style_for_node(node) {
                        for line in first_line..=last_line {
                            line_styles.insert(line, style);
                        }
                    }

                    collect_block_decorations(
                        text,
                        node,
                        first_line,
                        last_line,
                        blockquote_depth(&block, idx),
                        reveal,
                        &mut line_decorations,
                    );
                }

                let mut own_line_loaded = false;
                let mut own_line: Option<Range<usize>> = None;

                for inline in &node.inlines {
                    if !own_line_loaded
                        && matches!(inline, Inline::TaskToken { .. } | Inline::Priority { .. })
                    {
                        own_line = task_line(text, &block, idx);
                        own_line_loaded = true;
                    }
                    collect_inline_decorations(
                        text,
                        inline,
                        own_line.as_ref(),
                        reveal,
                        shaper,
                        classify,
                        &mut line_decorations,
                        &mut line_emphasis,
                        &mut math_errors,
                    );
                }
            }
        }

        for (line, marks) in &mut line_emphasis {
            let depth = line_block_styles
                .get(line)
                .map_or(0, |style| style.blockquote_depth);
            let Some(start) = line_text_start(text, *line, depth) else {
                continue;
            };
            marks.retain_mut(|(range, _)| {
                range.start = range.start.max(start);
                range.start < range.end
            });
        }

        math_errors.sort_by_key(|err| (err.span.start, err.span.end));

        Self {
            collapsed,
            math_errors,
            line_styles,
            line_block_styles,
            line_decorations,
            line_emphasis,
        }
    }

    pub(crate) fn base_style(&self, line: usize) -> RunStyle {
        self.line_styles
            .get(&line)
            .copied()
            .unwrap_or(RunStyle::BODY)
    }

    pub(crate) fn block_style(&self, line: usize) -> LineBlockStyle {
        self.line_block_styles
            .get(&line)
            .copied()
            .unwrap_or_default()
    }

    pub(crate) fn runs_for_line(
        &self,
        text: &Content,
        line: usize,
        content_range: Range<usize>,
    ) -> Vec<LogicalRun> {
        let base = self.base_style(line);
        if content_range.is_empty() {
            return Vec::new();
        }
        let line_decs = self.line_decorations.get(&line);
        let line_emps = self.line_emphasis.get(&line);
        if line_decs.is_none() && line_emps.is_none() {
            return vec![LogicalRun {
                range: content_range,
                kind: RunKind::Text(base),
                pill_slot: false,
                measured_box: None,
            }];
        }

        let clamp = |range: &Range<usize>| {
            let s = snap_to_grapheme_back(text, range.start.max(content_range.start))
                .max(content_range.start);
            let e = snap_to_grapheme_forward(text, range.end.min(content_range.end))
                .min(content_range.end);
            (s < e).then_some(s..e)
        };

        let mut segments = vec![LogicalRun {
            range: content_range.clone(),
            kind: RunKind::Text(base),
            pill_slot: false,
            measured_box: None,
        }];

        if let Some(decs) = line_decs {
            let mut clamped: Vec<LogicalRun> = decs
                .iter()
                .filter_map(|run| {
                    clamp(&run.range).map(|range| LogicalRun {
                        range,
                        kind: run.kind.clone(),
                        pill_slot: run.pill_slot,
                        measured_box: run.measured_box,
                    })
                })
                .collect();

            clamped.sort_by_key(|r| (Reverse(r.range.len()), decoration_precedence(&r.kind)));

            let mut scratch = Vec::with_capacity(clamped.len() * 2 + 2);
            for dec in clamped {
                paint_decoration_into(&mut segments, dec, &mut scratch);
                std::mem::swap(&mut segments, &mut scratch);
            }
            segments = coalesce_runs(segments);
        }

        if let Some(emps) = line_emps {
            let marks: Vec<(Range<usize>, Emphasis)> = emps
                .iter()
                .filter_map(|(range, emphasis)| clamp(range).map(|r| (r, *emphasis)))
                .collect();
            if !marks.is_empty() {
                segments = coalesce_runs(apply_emphasis(segments, &marks));
            }
        }

        segments
    }
}

fn decoration_precedence(kind: &RunKind) -> u8 {
    match kind {
        RunKind::Text(RunStyle::SyntaxRevealed) => 1,
        RunKind::Text(_) => 0,
        RunKind::Hidden => 2,
        RunKind::InlineBox(_) => 3,
    }
}

fn paint_decoration_into(
    segments: &mut Vec<LogicalRun>,
    dec: LogicalRun,
    out: &mut Vec<LogicalRun>,
) {
    out.clear();
    let mut placed = false;

    for seg in segments.drain(..) {
        if seg.range.end <= dec.range.start {
            out.push(seg);
            continue;
        }
        if seg.range.start >= dec.range.end {
            if !placed {
                out.push(dec.clone());
                placed = true;
            }
            out.push(seg);
            continue;
        }
        if seg.range.start < dec.range.start {
            out.push(LogicalRun {
                range: seg.range.start..dec.range.start,
                kind: seg.kind.clone(),
                pill_slot: seg.pill_slot,
                measured_box: seg.measured_box,
            });
        }
        if !placed {
            out.push(dec.clone());
            placed = true;
        }
        if seg.range.end > dec.range.end {
            out.push(LogicalRun {
                range: dec.range.end..seg.range.end,
                kind: seg.kind,
                pill_slot: seg.pill_slot,
                measured_box: seg.measured_box,
            });
        }
    }

    if !placed {
        out.push(dec);
    }
}

fn apply_emphasis(
    segments: Vec<LogicalRun>,
    marks: &[(Range<usize>, Emphasis)],
) -> Vec<LogicalRun> {
    if marks.is_empty() {
        return segments;
    }
    let mut out = Vec::with_capacity(segments.len());
    for seg in segments {
        let RunKind::Text(style) = seg.kind else {
            out.push(seg);
            continue;
        };
        if seg.pill_slot {
            out.push(seg);
            continue;
        }
        let mut cuts: Vec<usize> = marks
            .iter()
            .flat_map(|(range, _)| [range.start, range.end])
            .filter(|&at| seg.range.start < at && at < seg.range.end)
            .collect();
        cuts.push(seg.range.start);
        cuts.push(seg.range.end);
        cuts.sort_unstable();
        cuts.dedup();
        for piece in cuts.windows(2) {
            let emphasis = marks
                .iter()
                .filter(|(range, _)| range.start <= piece[0] && piece[1] <= range.end)
                .fold(Emphasis::NONE, |acc, (_, e)| acc.union(*e));
            out.push(LogicalRun {
                range: piece[0]..piece[1],
                kind: RunKind::Text(style.with_emphasis(emphasis)),
                pill_slot: false,
                measured_box: None,
            });
        }
    }
    out
}

fn coalesce_runs(segments: Vec<LogicalRun>) -> Vec<LogicalRun> {
    let mut merged: Vec<LogicalRun> = Vec::with_capacity(segments.len());
    for seg in segments {
        let can_merge = !matches!(seg.kind, RunKind::InlineBox(_))
            && !seg.pill_slot
            && merged.last().is_some_and(|prev| {
                !prev.pill_slot && prev.kind == seg.kind && prev.range.end == seg.range.start
            });
        if can_merge {
            if let Some(prev) = merged.last_mut() {
                prev.range.end = seg.range.end;
            }
        } else {
            merged.push(seg);
        }
    }
    merged
}

fn record_line_block_style(
    text: &Content,
    kind: &BlockKind,
    first_line: usize,
    last_line: usize,
    out: &mut FastMap<usize, LineBlockStyle>,
) {
    match kind {
        BlockKind::BlockQuote => {
            for line in first_line..=last_line {
                let entry = out.entry(line).or_default();
                entry.blockquote_depth = entry.blockquote_depth.saturating_add(1);
            }
        }
        BlockKind::FencedCode { .. } => {
            for line in first_line..=last_line {
                out.entry(line).or_default().in_fenced_code = true;
            }
        }
        BlockKind::ThematicBreak => {
            for line in first_line..=last_line {
                out.entry(line).or_default().is_thematic_break = true;
            }
        }
        BlockKind::Heading { content, .. } => {
            for line in first_line..=last_line {
                let entry = out.entry(line).or_default();
                entry.is_heading = true;
                if let Ok(lc) = text.line_content_range(line)
                    && lc.start < lc.end
                    && !content
                        .lines
                        .iter()
                        .any(|l| l.start >= lc.start && l.end <= lc.end)
                {
                    entry.is_setext_underline = true;
                }
            }
        }
        BlockKind::ListItem(item) => {
            if let Some(task) = item.task
                && let Some(line) = line_of_offset(text, item.marker.start)
            {
                let entry = out.entry(line).or_default();
                entry.task_text_start = Some(task.checkbox.end);
                match task.state {
                    TaskState::Cancelled => entry.is_cancelled_task = true,
                    TaskState::Done => entry.is_done_task = true,
                    TaskState::Open => {}
                }
            }
        }
        _ => {}
    }
}

fn base_style_for_node(node: &BlockNode) -> Option<RunStyle> {
    match &node.kind {
        BlockKind::Heading { level, .. } => Some(RunStyle::Heading(*level, Emphasis::NONE)),
        BlockKind::FencedCode { .. } | BlockKind::IndentedCode { .. } => Some(RunStyle::Code),
        BlockKind::Frontmatter(_) => Some(RunStyle::Frontmatter),
        BlockKind::DisplayMath { .. } => Some(RunStyle::MathSource),
        BlockKind::BlockQuote => Some(RunStyle::BlockQuote(Emphasis::NONE)),
        BlockKind::Paragraph
        | BlockKind::List { .. }
        | BlockKind::ListItem(_)
        | BlockKind::ThematicBreak
        | BlockKind::Html
        | BlockKind::LinkDefinitions => None,
    }
}

fn collect_block_decorations(
    text: &Content,
    node: &BlockNode,
    first_line: usize,
    last_line: usize,
    bq_depth: u8,
    reveal: &RevealState,
    out: &mut FastMap<usize, Vec<LogicalRun>>,
) {
    match &node.kind {
        BlockKind::Heading { content, .. } => {
            for line in first_line..=last_line {
                let Ok(lc) = text.line_content_range(line) else {
                    continue;
                };
                let syntax_kind = if reveal.is_line_touched(line) {
                    RunKind::Text(RunStyle::SyntaxRevealed)
                } else {
                    RunKind::Hidden
                };
                if let Some(hl) = content
                    .lines
                    .iter()
                    .find(|l| l.start >= lc.start && l.end <= lc.end)
                {
                    if lc.start < hl.start {
                        push_dec(out, line, lc.start..hl.start, syntax_kind.clone());
                    }
                    if hl.end < lc.end {
                        push_dec(out, line, hl.end..lc.end, syntax_kind);
                    }
                } else if lc.start < lc.end {
                    push_dec(out, line, lc, syntax_kind);
                }
            }
        }
        BlockKind::FencedCode { content, .. } => {
            let fence_kind = if reveal.is_block_revealed(node.span) {
                RunKind::Text(RunStyle::SyntaxRevealed)
            } else {
                RunKind::Hidden
            };
            if let Ok(open_lc) = text.line_content_range(first_line)
                && open_lc.start < open_lc.end
            {
                push_dec(out, first_line, open_lc, fence_kind.clone());
            }
            let body_end_line = content
                .lines
                .last()
                .and_then(|l| line_of_offset(text, l.start))
                .unwrap_or(first_line);
            if last_line > body_end_line
                && let Ok(close_lc) = text.line_content_range(last_line)
                && close_lc.start < close_lc.end
            {
                push_dec(out, last_line, close_lc, fence_kind);
            }
        }
        BlockKind::ListItem(item) => {
            let Some(line) = line_of_offset(text, item.marker.start) else {
                return;
            };
            let touched = reveal.is_line_touched(line);
            if let Some(task) = item.task {
                let prefix_span = Span {
                    start: item.marker.start,
                    end: task.checkbox.end,
                };
                if reveal.is_inline_revealed(prefix_span) {
                    if item.marker.start < task.checkbox.end {
                        push_dec(
                            out,
                            line,
                            item.marker.start..task.checkbox.end,
                            RunKind::Text(RunStyle::SyntaxRevealed),
                        );
                    }
                } else {
                    if item.marker.start < task.checkbox.start {
                        push_dec(
                            out,
                            line,
                            item.marker.start..task.checkbox.start,
                            RunKind::Hidden,
                        );
                    }
                    if task.checkbox.start < task.checkbox.end {
                        push_dec(
                            out,
                            line,
                            task.checkbox.start..task.checkbox.end,
                            RunKind::InlineBox(BoxKind::Checkbox { state: task.state }),
                        );
                    }
                }
            } else if item.marker.start < item.marker.end {
                let kind = if touched {
                    RunKind::Text(RunStyle::SyntaxRevealed)
                } else {
                    RunKind::Text(RunStyle::ListMarker)
                };
                push_dec(out, line, item.marker.start..item.marker.end, kind);
            }
        }
        BlockKind::BlockQuote => {
            for line in first_line..=last_line {
                if let Some(prefix) = blockquote_prefix_range(text, line, bq_depth) {
                    let kind = if reveal.is_line_touched(line) {
                        RunKind::Text(RunStyle::SyntaxRevealed)
                    } else {
                        RunKind::Hidden
                    };
                    push_dec(out, line, prefix, kind);
                }
            }
        }
        BlockKind::ThematicBreak => {
            for line in first_line..=last_line {
                if let Ok(lc) = text.line_content_range(line)
                    && lc.start < lc.end
                {
                    let kind = if reveal.is_line_touched(line) {
                        RunKind::Text(RunStyle::SyntaxRevealed)
                    } else {
                        RunKind::Hidden
                    };
                    push_dec(out, line, lc, kind);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_inline_decorations<S: TextShaper>(
    text: &Content,
    inline: &Inline,
    task_line: Option<&Range<usize>>,
    reveal: &RevealState,
    shaper: &S,
    classify: TokenClassifier,
    out: &mut FastMap<usize, Vec<LogicalRun>>,
    emphasis_out: &mut LineMarks<Emphasis>,
    math_errors: &mut Vec<MathErrorSpan>,
) {
    let span = inline.span();
    if span.start >= span.end || span.end > text.len_bytes() {
        return;
    }
    let Some((first_line, last_line)) = span_line_bounds(text, span) else {
        return;
    };
    let revealed = reveal.is_inline_revealed(span);

    match inline {
        Inline::Code { content, .. } => {
            let delim = if revealed {
                RunKind::Text(RunStyle::SyntaxRevealed)
            } else {
                RunKind::Hidden
            };
            push_span_across_lines(
                text,
                first_line,
                last_line,
                span.start..content.span.start,
                &delim,
                out,
            );
            push_span_across_lines(
                text,
                first_line,
                last_line,
                content.span.start..content.span.end,
                &RunKind::Text(RunStyle::Code),
                out,
            );
            push_span_across_lines(
                text,
                first_line,
                last_line,
                content.span.end..span.end,
                &delim,
                out,
            );
        }
        Inline::Math {
            content, display, ..
        } => {
            if revealed {
                let delim = RunKind::Text(RunStyle::SyntaxRevealed);
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    span.start..content.span.start,
                    &delim,
                    out,
                );
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    content.span.start..content.span.end,
                    &RunKind::Text(RunStyle::MathSource),
                    out,
                );
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    content.span.end..span.end,
                    &delim,
                    out,
                );
            } else {
                let tex = text
                    .slice(content.span.start..content.span.end)
                    .unwrap_or_default();
                match shaper.measure_math(&tex, *display) {
                    MathMeasure::Box(size) => {
                        let box_kind = if *display {
                            BoxKind::DisplayMath { tex }
                        } else {
                            BoxKind::InlineMath { tex }
                        };
                        let kind = RunKind::InlineBox(box_kind);
                        push_span_across_lines_with_box(
                            text,
                            first_line,
                            last_line,
                            span.start..span.end,
                            &kind,
                            Some(size),
                            out,
                        );
                    }
                    MathMeasure::Error(err) => {
                        push_span_across_lines(
                            text,
                            first_line,
                            last_line,
                            span.start..span.end,
                            &RunKind::Text(RunStyle::MathError),
                            out,
                        );
                        math_errors.push(build_math_error_span(span, content.span, err, *display));
                    }
                }
            }
        }
        Inline::Link {
            image,
            label,
            target,
            ..
        } => {
            if *image {
                let image_revealed = revealed || reveal.touches_line_range(first_line, last_line);
                if image_revealed {
                    let delim = RunKind::Text(RunStyle::SyntaxRevealed);
                    push_span_across_lines(
                        text,
                        first_line,
                        last_line,
                        span.start..label.start,
                        &delim,
                        out,
                    );
                    push_span_across_lines(
                        text,
                        first_line,
                        last_line,
                        label.start..label.end,
                        &RunKind::Text(RunStyle::LinkLabel(Emphasis::NONE)),
                        out,
                    );
                    push_span_across_lines(
                        text,
                        first_line,
                        last_line,
                        label.end..span.end,
                        &delim,
                        out,
                    );
                } else {
                    let alt = text.slice(label.start..label.end).unwrap_or_default();
                    let target_str = text.slice(target.start..target.end).unwrap_or_default();
                    let box_kind = BoxKind::Image {
                        alt,
                        target: target_str,
                    };
                    let size = shaper.measure_box(box_kind.as_shaper_kind());
                    let kind = RunKind::InlineBox(box_kind);
                    push_span_across_lines_with_box(
                        text,
                        first_line,
                        last_line,
                        span.start..span.end,
                        &kind,
                        Some(size),
                        out,
                    );
                }
            } else {
                let delim = if revealed {
                    RunKind::Text(RunStyle::SyntaxRevealed)
                } else {
                    RunKind::Hidden
                };
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    span.start..label.start,
                    &delim,
                    out,
                );
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    label.start..label.end,
                    &RunKind::Text(RunStyle::LinkLabel(Emphasis::NONE)),
                    out,
                );
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    label.end..span.end,
                    &delim,
                    out,
                );
            }
        }
        Inline::Autolink { target, .. }
        | Inline::EmailAutolink {
            address: target, ..
        } => {
            let delim = if revealed {
                RunKind::Text(RunStyle::SyntaxRevealed)
            } else {
                RunKind::Hidden
            };
            push_span_across_lines(
                text,
                first_line,
                last_line,
                span.start..target.start,
                &delim,
                out,
            );
            push_span_across_lines(
                text,
                first_line,
                last_line,
                target.start..target.end,
                &RunKind::Text(RunStyle::LinkLabel(Emphasis::NONE)),
                out,
            );
            push_span_across_lines(
                text,
                first_line,
                last_line,
                target.end..span.end,
                &delim,
                out,
            );
        }
        Inline::Html { .. } => {
            if revealed {
                push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    span.start..span.end,
                    &RunKind::Text(RunStyle::SyntaxRevealed),
                    out,
                );
            }
        }
        Inline::Emphasis { content, .. } | Inline::Strong { content, .. } => {
            let emphasis = if matches!(inline, Inline::Strong { .. }) {
                Emphasis::BOLD
            } else {
                Emphasis::ITALIC
            };
            for line in first_line..=last_line {
                let Ok(lc) = text.line_content_range(line) else {
                    continue;
                };
                let s = content.start.max(lc.start);
                let e = content.end.min(lc.end);
                if s < e {
                    emphasis_out.entry(line).or_default().push((s..e, emphasis));
                }
            }
            let delim = if revealed {
                RunKind::Text(RunStyle::SyntaxRevealed)
            } else {
                RunKind::Hidden
            };
            push_span_across_lines(
                text,
                first_line,
                last_line,
                span.start..content.start,
                &delim,
                out,
            );
            push_span_across_lines(
                text,
                first_line,
                last_line,
                content.end..span.end,
                &delim,
                out,
            );
        }
        Inline::TaskToken { .. } => {
            if !is_on_task_line(span, task_line) {
                return;
            }
            let raw = text.slice(span.start..span.end).unwrap_or_default();
            match classify(&raw) {
                TokenClass::Pill => {
                    push_pill_slot_raw(text, first_line, last_line, span, raw, revealed, out);
                }
                TokenClass::Invalid => push_span_across_lines(
                    text,
                    first_line,
                    last_line,
                    span.start..span.end,
                    &RunKind::Text(RunStyle::InvalidToken),
                    out,
                ),
                TokenClass::Plain => {}
            }
        }
        Inline::Priority { .. } => {
            if !is_on_task_line(span, task_line) {
                return;
            }
            push_pill_slot(text, first_line, last_line, span, revealed, out);
        }
        Inline::Tag { .. } => {
            push_pill_slot(text, first_line, last_line, span, revealed, out);
        }
    }
}

fn build_math_error_span(
    span: Span,
    content_span: Span,
    err: MathErrorInfo,
    display: bool,
) -> MathErrorSpan {
    let err_start = content_span
        .start
        .saturating_add(err.tex_range.start)
        .clamp(span.start, span.end);
    let err_end = content_span
        .start
        .saturating_add(err.tex_range.end)
        .clamp(err_start, span.end);
    let error_range = if err_start < err_end {
        err_start..err_end
    } else {
        span.start..span.end
    };
    MathErrorSpan {
        span: span.start..span.end,
        error_range,
        message: err.message,
        display,
    }
}

fn line_text_start(text: &Content, line: usize, blockquote_depth: u8) -> Option<usize> {
    let range = text.line_content_range(line).ok()?;
    let slice = text.slice(range.clone()).ok()?;
    let bytes = slice.as_bytes();
    let blank = |at: &mut usize| {
        while matches!(bytes.get(*at), Some(b' ' | b'\t')) {
            *at += 1;
        }
    };
    let mut at = 0;
    blank(&mut at);
    for _ in 0..blockquote_depth {
        if bytes.get(at) != Some(&b'>') {
            break;
        }
        at += 1;
        blank(&mut at);
    }
    Some(range.start + at)
}

fn push_pill_slot(
    text: &Content,
    first_line: usize,
    last_line: usize,
    span: Span,
    revealed: bool,
    out: &mut FastMap<usize, Vec<LogicalRun>>,
) {
    let raw = text.slice(span.start..span.end).unwrap_or_default();
    push_pill_slot_raw(text, first_line, last_line, span, raw, revealed, out);
}

fn push_pill_slot_raw(
    text: &Content,
    first_line: usize,
    last_line: usize,
    span: Span,
    raw: String,
    revealed: bool,
    out: &mut FastMap<usize, Vec<LogicalRun>>,
) {
    let kind = if revealed {
        RunKind::Text(RunStyle::PillToken)
    } else {
        RunKind::InlineBox(BoxKind::TaskPill { text: raw })
    };
    for line in first_line..=last_line {
        let Ok(lc) = text.line_content_range(line) else {
            continue;
        };
        let s = span.start.max(lc.start);
        let e = span.end.min(lc.end);
        if s < e {
            out.entry(line).or_default().push(LogicalRun {
                range: s..e,
                kind: kind.clone(),
                pill_slot: true,
                measured_box: None,
            });
        }
    }
}

fn push_span_across_lines(
    text: &Content,
    first_line: usize,
    last_line: usize,
    range: Range<usize>,
    kind: &RunKind,
    out: &mut FastMap<usize, Vec<LogicalRun>>,
) {
    push_span_across_lines_with_box(text, first_line, last_line, range, kind, None, out);
}

fn push_span_across_lines_with_box(
    text: &Content,
    first_line: usize,
    last_line: usize,
    range: Range<usize>,
    kind: &RunKind,
    measured_box: Option<BoxSize>,
    out: &mut FastMap<usize, Vec<LogicalRun>>,
) {
    if range.start >= range.end {
        return;
    }
    for line in first_line..=last_line {
        let Ok(lc) = text.line_content_range(line) else {
            continue;
        };
        let s = range.start.max(lc.start);
        let e = range.end.min(lc.end);
        if s < e {
            out.entry(line).or_default().push(LogicalRun {
                range: s..e,
                kind: kind.clone(),
                pill_slot: false,
                measured_box,
            });
        }
    }
}

fn push_dec(
    out: &mut FastMap<usize, Vec<LogicalRun>>,
    line: usize,
    range: Range<usize>,
    kind: RunKind,
) {
    if range.start < range.end {
        out.entry(line).or_default().push(LogicalRun {
            range,
            kind,
            pill_slot: false,
            measured_box: None,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(range: Range<usize>, style: RunStyle) -> LogicalRun {
        LogicalRun {
            range,
            kind: RunKind::Text(style),
            pill_slot: false,
            measured_box: None,
        }
    }

    #[test]
    fn apply_emphasis_unions_overlapping_marks_and_leaves_atomic_runs_whole() {
        let pill = LogicalRun {
            range: 4..8,
            kind: RunKind::Text(RunStyle::PillToken),
            pill_slot: true,
            measured_box: None,
        };
        let segments = vec![
            text(0..4, RunStyle::BODY),
            pill.clone(),
            text(8..12, RunStyle::Code),
            text(12..16, RunStyle::LinkLabel(Emphasis::NONE)),
        ];
        let marks = [(1..15, Emphasis::BOLD), (2..6, Emphasis::ITALIC)];
        assert_eq!(
            coalesce_runs(apply_emphasis(segments, &marks)),
            vec![
                text(0..1, RunStyle::BODY),
                text(1..2, RunStyle::Body(Emphasis::BOLD)),
                text(2..4, RunStyle::Body(Emphasis::BOLD_ITALIC)),
                pill,
                text(8..12, RunStyle::Code),
                text(12..15, RunStyle::LinkLabel(Emphasis::BOLD)),
                text(15..16, RunStyle::LinkLabel(Emphasis::NONE)),
            ]
        );
    }
}
