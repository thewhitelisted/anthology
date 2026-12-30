use std::ops::Range;

use anthology_parse::{BlockKind, Document, Inline, LineSpan, Span};
use anthology_text::Content;

use crate::reveal::{
    CursorState, RevealState, blockquote_prefix_range, compute_reveal, snap_to_grapheme_back,
};
use crate::runs::{
    BoxKind, DocumentDecorations, InlineRun, LineBlockStyle, LogicalRun, MathErrorSpan, RunKind,
    TokenClassifier,
};
use crate::shaper::{
    BoxSize, InlineBoxKind, MathMeasure, RunStyle, TextShaper, sanitize_non_negative,
    sanitize_positive,
};

const BLOCKQUOTE_BAR_GUTTER: f32 = 12.0;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VisualLine {
    pub start: usize,
    pub end: usize,
}

impl VisualLine {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub const fn len(&self) -> usize {
        self.end.saturating_sub(self.start)
    }

    pub const fn is_empty(&self) -> bool {
        self.start == self.end
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Viewport {
    pub first: VisualLine,
    pub last: VisualLine,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CaretStop {
    pub offset: usize,
    pub x: f32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct VisualLineLayout {
    pub range: VisualLine,
    pub logical_line: usize,
    pub runs: Vec<InlineRun>,
    pub stops: Vec<CaretStop>,
    pub y: f32,
    pub width: f32,
    pub height: f32,
    pub is_collapsed: bool,
    pub block_style: LineBlockStyle,
    pub strike: Option<(f32, f32)>,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct LayoutConfig {
    pub max_width: Option<f32>,
    pub viewport_height: f32,
}

impl Default for LayoutConfig {
    fn default() -> Self {
        Self {
            max_width: None,
            viewport_height: 600.0,
        }
    }
}

#[derive(Debug, Clone)]
pub struct Layout {
    lines: Vec<VisualLineLayout>,
    reveal: RevealState,
    math_errors: Vec<MathErrorSpan>,
    viewport_height: f32,
    first_visible_index: usize,
    total_height: f32,
}

impl Layout {
    pub fn build<S: TextShaper>(
        text: &Content,
        document: &Document,
        cursor: CursorState,
        shaper: &S,
        config: LayoutConfig,
        classify: TokenClassifier,
    ) -> Self {
        let reveal = compute_reveal(text, document, cursor);
        let decorations = DocumentDecorations::build(text, document, &reveal, shaper, classify);
        let max_width = config.max_width.filter(|w| w.is_finite() && *w > 0.0);
        let viewport_height = sanitize_non_negative(config.viewport_height);

        let mut lines: Vec<VisualLineLayout> = Vec::with_capacity(text.line_count());
        layout_line_range(
            text,
            &decorations,
            &reveal,
            shaper,
            max_width,
            0..text.line_count(),
            &mut lines,
        );

        if lines.is_empty() {
            let base_height =
                sanitize_positive(shaper.line_metrics(RunStyle::BODY).line_height, 1.0);
            lines.push(VisualLineLayout {
                range: VisualLine::new(0, 0),
                logical_line: 0,
                runs: Vec::new(),
                stops: vec![CaretStop { offset: 0, x: 0.0 }],
                y: 0.0,
                width: 0.0,
                height: base_height,
                is_collapsed: false,
                block_style: LineBlockStyle::default(),
                strike: None,
            });
        }

        if let Some(last) = lines.last_mut()
            && !last.is_collapsed
            && last.stops.last().map(|s| s.offset) != Some(last.range.end)
        {
            last.stops.push(CaretStop {
                offset: last.range.end,
                x: last.width,
            });
        }

        let mut y = 0.0_f32;
        for line in &mut lines {
            line.y = y;
            y += line.height;
        }

        Self {
            lines,
            reveal,
            math_errors: decorations.math_errors,
            viewport_height,
            first_visible_index: 0,
            total_height: y,
        }
    }

    pub(crate) fn from_parts(
        lines: Vec<VisualLineLayout>,
        reveal: RevealState,
        math_errors: Vec<MathErrorSpan>,
        viewport_height: f32,
        total_height: f32,
    ) -> Self {
        Self {
            lines,
            reveal,
            math_errors,
            viewport_height: sanitize_non_negative(viewport_height),
            first_visible_index: 0,
            total_height,
        }
    }

    pub fn build_source<S: TextShaper>(
        text: &Content,
        document: &Document,
        cursor: CursorState,
        shaper: &S,
        config: LayoutConfig,
    ) -> Self {
        let reveal = compute_reveal(text, document, cursor);
        let max_width = config.max_width.filter(|w| w.is_finite() && *w > 0.0);
        let viewport_height = sanitize_non_negative(config.viewport_height);
        let base_height = sanitize_positive(shaper.line_metrics(RunStyle::BODY).line_height, 1.0);

        let mut lines: Vec<VisualLineLayout> = Vec::with_capacity(text.line_count());
        let mut units: Vec<WrapUnit> = Vec::new();
        let mut rel_offsets: Vec<usize> = Vec::new();
        let line_count = text.line_count();

        for logical_line in 0..line_count {
            let Ok(line_range) = text.line_range(logical_line) else {
                break;
            };
            let content_range = text
                .line_content_range(logical_line)
                .unwrap_or_else(|_| line_range.clone());
            let block_style = LineBlockStyle::default();

            if content_range.is_empty() {
                lines.push(VisualLineLayout {
                    range: VisualLine::new(line_range.start, line_range.end),
                    logical_line,
                    runs: Vec::new(),
                    stops: vec![CaretStop {
                        offset: line_range.start,
                        x: 0.0,
                    }],
                    y: 0.0,
                    width: 0.0,
                    height: base_height,
                    is_collapsed: false,
                    block_style,
                    strike: None,
                });
            } else {
                let logical_runs = [crate::runs::LogicalRun {
                    range: content_range.clone(),
                    kind: RunKind::Text(RunStyle::BODY),
                    pill_slot: false,
                    measured_box: None,
                }];
                build_wrap_units(
                    text,
                    &logical_runs,
                    shaper,
                    base_height,
                    &mut units,
                    &mut rel_offsets,
                );
                wrap_units_into_lines(
                    &units,
                    LineWrapContext {
                        logical_line,
                        line_range,
                        content_range,
                        base_height,
                        start_x: 0.0,
                        block_style,
                        max_width,
                    },
                    &mut lines,
                );
            }
        }

        if lines.is_empty() {
            lines.push(VisualLineLayout {
                range: VisualLine::new(0, 0),
                logical_line: 0,
                runs: Vec::new(),
                stops: vec![CaretStop { offset: 0, x: 0.0 }],
                y: 0.0,
                width: 0.0,
                height: base_height,
                is_collapsed: false,
                block_style: LineBlockStyle::default(),
                strike: None,
            });
        }

        if let Some(last) = lines.last_mut()
            && !last.is_collapsed
            && last.stops.last().map(|s| s.offset) != Some(last.range.end)
        {
            last.stops.push(CaretStop {
                offset: last.range.end,
                x: last.width,
            });
        }

        let mut y = 0.0_f32;
        for line in &mut lines {
            line.y = y;
            y += line.height;
        }

        Self {
            lines,
            reveal,
            math_errors: Vec::new(),
            viewport_height,
            first_visible_index: 0,
            total_height: y,
        }
    }

    pub fn math_errors(&self) -> &[MathErrorSpan] {
        &self.math_errors
    }

    pub fn math_error_at(&self, offset: usize) -> Option<&MathErrorSpan> {
        self.math_errors
            .iter()
            .find(|err| err.span.start <= offset && offset < err.span.end)
    }

    pub fn lines(&self) -> &[VisualLineLayout] {
        &self.lines
    }

    pub fn line_count(&self) -> usize {
        self.lines.len()
    }

    pub fn total_height(&self) -> f32 {
        self.total_height
    }

    pub fn reveal_state(&self) -> &RevealState {
        &self.reveal
    }

    pub fn revealed(&self) -> Vec<Range<usize>> {
        self.reveal.ranges().to_vec()
    }

    pub fn visual_line_at(&self, offset: usize) -> VisualLine {
        self.lines[self.line_index_at(offset)].range
    }

    pub fn visual_line_layout_at(&self, offset: usize) -> &VisualLineLayout {
        &self.lines[self.line_index_at(offset)]
    }

    pub fn visual_line_above(&self, line: VisualLine) -> Option<VisualLine> {
        let index = self.index_of(line)?;
        index.checked_sub(1).map(|above| self.lines[above].range)
    }

    pub fn visual_line_below(&self, line: VisualLine) -> Option<VisualLine> {
        let index = self.index_of(line)?;
        self.lines.get(index + 1).map(|below| below.range)
    }

    pub fn x_of(&self, offset: usize) -> f32 {
        let line = &self.lines[self.line_index_at(offset)];
        if line.is_collapsed {
            return 0.0;
        }
        match line.stops.binary_search_by_key(&offset, |stop| stop.offset) {
            Ok(idx) => line.stops[idx].x,
            Err(0) => line.stops.first().map_or(0.0, |stop| stop.x),
            Err(idx) => line.stops[idx - 1].x,
        }
    }

    pub fn offset_at_x(&self, line: VisualLine, x: f32) -> usize {
        let Some(index) = self.index_of(line) else {
            return line.start;
        };
        let layout_line = &self.lines[index];
        if layout_line.is_collapsed || x.is_nan() {
            return layout_line.range.start;
        }
        let Some(first) = layout_line.stops.first() else {
            return layout_line.range.start;
        };
        if x <= first.x {
            return first.offset;
        }
        if let Some(last) = layout_line.stops.last()
            && x >= last.x
        {
            return last.offset;
        }
        layout_line
            .stops
            .iter()
            .min_by(|a, b| (a.x - x).abs().total_cmp(&(b.x - x).abs()))
            .map_or(layout_line.range.start, |stop| stop.offset)
    }

    pub fn line_at_y(&self, y: f32) -> &VisualLineLayout {
        if y.is_nan() || y <= 0.0 {
            return &self.lines[0];
        }
        if y.is_infinite() {
            return &self.lines[self.lines.len() - 1];
        }
        let idx = self
            .lines
            .partition_point(|line| line.y + line.height <= y)
            .min(self.lines.len() - 1);
        &self.lines[idx]
    }

    pub fn offset_at_point(&self, x: f32, y: f32) -> usize {
        let line = self.line_at_y(y).range;
        self.offset_at_x(line, x)
    }

    pub fn run_at_point(&self, x: f32, y: f32) -> Option<(&VisualLineLayout, &InlineRun)> {
        if !x.is_finite() || !y.is_finite() {
            return None;
        }
        let line = self.line_at_y(y);
        if y < line.y || y > line.y + line.height {
            return None;
        }
        let run = line
            .runs
            .iter()
            .find(|run| run.width > 0.0 && x >= run.x && x <= run.x + run.width)?;
        Some((line, run))
    }

    pub fn click_offset_at_point(
        &self,
        text: &Content,
        document: &Document,
        x: f32,
        y: f32,
    ) -> usize {
        if let Some((line, run)) = self.run_at_point(x, y) {
            match &run.kind {
                RunKind::InlineBox(BoxKind::InlineMath { .. }) => {
                    let rel_x = ((x - run.x) / run.width.max(1.0)).clamp(0.0, 1.0);
                    let inner = find_inline_math_inner(document, &run.range)
                        .unwrap_or_else(|| fallback_inline_math_inner(text, &run.range));
                    return proportional_grapheme_in_range(text, inner, rel_x);
                }
                RunKind::InlineBox(BoxKind::DisplayMath { .. }) => {
                    let rel_x = ((x - run.x) / run.width.max(1.0)).clamp(0.0, 1.0);
                    let rel_y = ((y - line.y) / line.height.max(1.0)).clamp(0.0, 1.0);
                    if let Some((span, lines)) = find_display_math_content(document, &run.range) {
                        let non_empty: Vec<Range<usize>> = lines
                            .iter()
                            .filter_map(|l| {
                                let mut end = l.end;
                                while end > l.start
                                    && text
                                        .slice(end - 1..end)
                                        .is_ok_and(|ch| ch == "\n" || ch == "\r")
                                {
                                    end -= 1;
                                }
                                (l.start < end).then_some(l.start..end)
                            })
                            .collect();
                        if !non_empty.is_empty() {
                            let idx = ((non_empty.len() as f32) * rel_y)
                                .floor()
                                .clamp(0.0, (non_empty.len() - 1) as f32)
                                as usize;
                            return proportional_grapheme_in_range(
                                text,
                                non_empty[idx].clone(),
                                rel_x,
                            );
                        }
                        if span.start < span.end {
                            return proportional_grapheme_in_range(
                                text,
                                span.start..span.end,
                                rel_x,
                            );
                        }
                        return snap_to_grapheme_back(text, span.start);
                    }
                }
                RunKind::InlineBox(BoxKind::TaskPill { .. }) => {
                    let rel_x = ((x - run.x) / run.width.max(1.0)).clamp(0.0, 1.0);
                    return proportional_interior_grapheme_in_range(text, run.range.clone(), rel_x);
                }
                _ => {}
            }
        }
        self.offset_at_point(x, y)
    }

    pub fn viewport(&self) -> Viewport {
        let slice = self.viewport_lines();
        let first = slice.first().map_or(self.lines[0].range, |line| line.range);
        let last = slice.last().map_or(first, |line| line.range);
        Viewport { first, last }
    }

    pub fn viewport_lines(&self) -> &[VisualLineLayout] {
        let first_idx = self.first_visible_index.min(self.lines.len() - 1);
        let top_y = self.lines[first_idx].y;
        let bottom_y = top_y + self.viewport_height;

        let mut last_idx = first_idx;
        while last_idx + 1 < self.lines.len() && self.lines[last_idx + 1].y < bottom_y {
            last_idx += 1;
        }
        &self.lines[first_idx..=last_idx]
    }

    pub fn scroll_to_first_line(&mut self, first: VisualLine) -> bool {
        let Some(index) = self.index_of(first) else {
            return false;
        };
        self.first_visible_index = index;
        true
    }

    pub fn scroll_to_y(&mut self, y: f32) {
        if y.is_nan() || y <= 0.0 {
            self.first_visible_index = 0;
            return;
        }
        if y.is_infinite() {
            self.first_visible_index = self.lines.len() - 1;
            return;
        }
        let idx = self
            .lines
            .partition_point(|line| line.y + line.height <= y)
            .min(self.lines.len() - 1);
        self.first_visible_index = idx;
    }

    pub fn viewport_height(&self) -> f32 {
        self.viewport_height
    }

    pub fn set_viewport_height(&mut self, height: f32) {
        self.viewport_height = sanitize_non_negative(height);
    }

    fn line_index_at(&self, offset: usize) -> usize {
        self.lines
            .partition_point(|line| line.range.end <= offset)
            .min(self.lines.len() - 1)
    }

    fn index_of(&self, line: VisualLine) -> Option<usize> {
        self.lines
            .binary_search_by_key(&(line.start, line.end), |l| (l.range.start, l.range.end))
            .ok()
    }
}

enum GraphemeStarts {
    Single(usize),
    Many(Vec<usize>),
}

impl GraphemeStarts {
    #[inline]
    fn as_slice(&self) -> &[usize] {
        match self {
            Self::Single(x) => std::slice::from_ref(x),
            Self::Many(v) => v.as_slice(),
        }
    }
}

struct WrapUnit {
    range: Range<usize>,
    kind: RunKind,
    lead: f32,
    width: f32,
    trail: f32,
    ink: Option<(f32, f32)>,
    height: f32,
    is_whitespace: bool,
    grapheme_starts: GraphemeStarts,
}

fn measure_box_kind<S: TextShaper>(shaper: &S, box_kind: &BoxKind) -> BoxSize {
    match box_kind {
        BoxKind::InlineMath { tex } => match shaper.measure_math(tex, false) {
            MathMeasure::Box(size) => size,
            MathMeasure::Error(_) => shaper.measure_box(box_kind.as_shaper_kind()),
        },
        BoxKind::DisplayMath { tex } => match shaper.measure_math(tex, true) {
            MathMeasure::Box(size) => size,
            MathMeasure::Error(_) => shaper.measure_box(box_kind.as_shaper_kind()),
        },
        _ => shaper.measure_box(box_kind.as_shaper_kind()),
    }
}

fn collapsed_ends_on_line_boundary(text: &Content, end: usize, text_len: usize) -> bool {
    if end == text_len {
        return true;
    }
    end > 0 && text.slice(end - 1..end).is_ok_and(|s| s == "\n")
}

fn grapheme_boundaries_in(text: &Content, range: Range<usize>) -> Vec<usize> {
    let mut offsets = vec![range.start];
    let mut at = range.start;
    while at < range.end {
        match text.next_grapheme_boundary(at) {
            Ok(Some(next)) if next <= range.end => {
                offsets.push(next);
                at = next;
            }
            _ => {
                if at < range.end {
                    offsets.push(range.end);
                }
                break;
            }
        }
    }
    offsets
}

fn fill_ascii_rel_offsets(bytes: &[u8], out: &mut Vec<usize>) {
    out.clear();
    out.reserve(bytes.len() + 1);
    out.push(0);
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\r' && bytes.get(i + 1) == Some(&b'\n') {
            i += 2;
        } else {
            i += 1;
        }
        out.push(i);
    }
}

fn build_wrap_units<S: TextShaper>(
    text: &Content,
    logical_runs: &[LogicalRun],
    shaper: &S,
    base_height: f32,
    units: &mut Vec<WrapUnit>,
    rel_offsets: &mut Vec<usize>,
) {
    units.clear();
    let text_len = text.len_bytes();

    for run in logical_runs {
        if run.range.start >= run.range.end {
            continue;
        }

        match &run.kind {
            RunKind::Hidden => {
                let boundaries = grapheme_boundaries_in(text, run.range.clone());
                if boundaries.len() < 2 {
                    continue;
                }
                for pair in boundaries.windows(2) {
                    units.push(WrapUnit {
                        range: pair[0]..pair[1],
                        kind: RunKind::Hidden,
                        lead: 0.0,
                        width: 0.0,
                        trail: 0.0,
                        ink: None,
                        height: base_height,
                        is_whitespace: false,
                        grapheme_starts: GraphemeStarts::Single(pair[0]),
                    });
                }
            }
            RunKind::InlineBox(box_kind) => {
                let boundaries = grapheme_boundaries_in(text, run.range.clone());
                if boundaries.len() < 2 {
                    continue;
                }
                let size = run
                    .measured_box
                    .unwrap_or_else(|| measure_box_kind(shaper, box_kind));
                let width = sanitize_non_negative(size.width);
                let ink = match box_kind {
                    BoxKind::Checkbox { .. } => None,
                    _ => {
                        let inset = sanitize_non_negative(size.ink_inset).min(width * 0.5);
                        Some((inset, width - inset))
                    }
                };
                let height = sanitize_positive(size.height, base_height).max(base_height);
                let grapheme_starts = if boundaries.len() == 2 {
                    GraphemeStarts::Single(boundaries[0])
                } else {
                    GraphemeStarts::Many(boundaries[..boundaries.len() - 1].to_vec())
                };
                units.push(WrapUnit {
                    range: run.range.clone(),
                    kind: RunKind::InlineBox(box_kind.clone()),
                    lead: 0.0,
                    width,
                    trail: 0.0,
                    ink,
                    height,
                    is_whitespace: false,
                    grapheme_starts,
                });
            }
            RunKind::Text(style) => {
                let slice = text.slice(run.range.clone()).unwrap_or_default();
                if slice.is_ascii()
                    && (run.range.end == text_len || text.is_grapheme_boundary(run.range.end))
                {
                    fill_ascii_rel_offsets(slice.as_bytes(), rel_offsets);
                } else {
                    rel_offsets.clear();
                    for abs in grapheme_boundaries_in(text, run.range.clone()) {
                        rel_offsets.push(abs - run.range.start);
                    }
                }
                if rel_offsets.len() < 2 {
                    continue;
                }
                let raw_xs = shaper.shape_run(&slice, *style, rel_offsets);
                let line_h =
                    sanitize_positive(shaper.line_metrics(*style).line_height, base_height)
                        .max(base_height);
                let count = rel_offsets.len() - 1;
                let (lead, trail) = if run.pill_slot {
                    let mut raw_width = 0.0_f32;
                    let mut prev_x = 0.0_f32;
                    for idx in 0..count {
                        let next_raw = raw_xs.get(idx + 1).copied().unwrap_or(prev_x);
                        let next_x = sanitize_non_negative(next_raw).max(prev_x);
                        raw_width += (next_x - prev_x).max(0.0);
                        prev_x = next_x;
                    }
                    let slot_width = sanitize_non_negative(
                        shaper
                            .measure_box(InlineBoxKind::TaskPill { text: &slice })
                            .width,
                    );
                    let lead = ((slot_width - raw_width) * 0.5).max(0.0);
                    (lead, (slot_width - raw_width - lead).max(0.0))
                } else {
                    (0.0, 0.0)
                };
                let last_idx = count - 1;
                let base_offset = run.range.start;
                let slice_bytes = slice.as_bytes();
                units.reserve(count);

                let mut prev_x = 0.0_f32;
                for idx in 0..count {
                    let rel_s = rel_offsets[idx];
                    let rel_e = rel_offsets[idx + 1];
                    let is_whitespace =
                        rel_e == rel_s + 1 && matches!(slice_bytes.get(rel_s), Some(b' ' | b'\t'));
                    let next_raw = raw_xs.get(idx + 1).copied().unwrap_or(prev_x);
                    let next_x = sanitize_non_negative(next_raw).max(prev_x);
                    let glyph = (next_x - prev_x).max(0.0);
                    prev_x = next_x;
                    let unit_lead = if idx == 0 { lead } else { 0.0 };
                    let abs_s = base_offset + rel_s;
                    let abs_e = base_offset + rel_e;

                    units.push(WrapUnit {
                        range: abs_s..abs_e,
                        kind: RunKind::Text(*style),
                        lead: unit_lead,
                        width: glyph,
                        trail: if idx == last_idx { trail } else { 0.0 },
                        ink: (!is_whitespace).then_some((unit_lead, unit_lead + glyph)),
                        height: line_h,
                        is_whitespace,
                        grapheme_starts: GraphemeStarts::Single(abs_s),
                    });
                }
            }
        }
    }
}

struct LineWrapContext {
    logical_line: usize,
    line_range: Range<usize>,
    content_range: Range<usize>,
    base_height: f32,
    start_x: f32,
    block_style: LineBlockStyle,
    max_width: Option<f32>,
}

fn task_continuation_x(units: &[WrapUnit], start_x: f32, task_text_start: Option<usize>) -> f32 {
    let Some(text_start) = task_text_start else {
        return start_x;
    };
    let mut x = start_x;
    for unit in units {
        if unit.range.start < text_start || unit.is_whitespace {
            x += unit.lead + unit.width + unit.trail;
        } else {
            break;
        }
    }
    x
}

fn wrap_units_into_lines(
    units: &[WrapUnit],
    ctx: LineWrapContext,
    out: &mut Vec<VisualLineLayout>,
) {
    if units.is_empty() {
        out.push(VisualLineLayout {
            range: VisualLine::new(ctx.line_range.start, ctx.line_range.end),
            logical_line: ctx.logical_line,
            runs: Vec::new(),
            stops: vec![CaretStop {
                offset: ctx.line_range.start,
                x: ctx.start_x,
            }],
            y: 0.0,
            width: ctx.start_x,
            height: ctx.base_height,
            is_collapsed: false,
            block_style: ctx.block_style,
            strike: None,
        });
        return;
    }

    let continuation_x = task_continuation_x(units, ctx.start_x, ctx.block_style.task_text_start);
    let cont_start_x = ctx.max_width.map_or(continuation_x, |max_w| {
        continuation_x.min((max_w * 0.5).max(ctx.start_x))
    });

    let mut line_start_unit = 0usize;
    let mut line_start_x = ctx.start_x;
    let mut cur_x = line_start_x;
    let mut last_break_unit: Option<usize> = None;

    for i in 0..units.len() {
        let unit = &units[i];
        if let Some(max_w) = ctx.max_width {
            while cur_x > line_start_x && cur_x + unit.lead + unit.width + unit.trail > max_w {
                let split_at = match last_break_unit {
                    Some(brk) if brk > line_start_unit && brk <= i => brk,
                    _ => i,
                };
                emit_visual_line(
                    &units[line_start_unit..split_at],
                    &ctx,
                    line_start_x,
                    units[line_start_unit].range.start,
                    units[split_at - 1].range.end,
                    None,
                    out,
                );
                line_start_unit = split_at;
                line_start_x = cont_start_x;
                cur_x = line_start_x;
                last_break_unit = None;
                for (offset_idx, carried) in units[line_start_unit..i].iter().enumerate() {
                    cur_x += carried.lead + carried.width + carried.trail;
                    if carried.is_whitespace {
                        last_break_unit = Some(line_start_unit + offset_idx + 1);
                    }
                }
            }
        }
        cur_x += unit.lead + unit.width + unit.trail;
        if unit.is_whitespace {
            last_break_unit = Some(i + 1);
        }
    }

    emit_visual_line(
        &units[line_start_unit..],
        &ctx,
        line_start_x,
        units[line_start_unit].range.start,
        ctx.line_range.end,
        Some(ctx.content_range.end),
        out,
    );
}

fn emit_visual_line(
    slice: &[WrapUnit],
    ctx: &LineWrapContext,
    start_x: f32,
    start: usize,
    end: usize,
    end_stop_offset: Option<usize>,
    out: &mut Vec<VisualLineLayout>,
) {
    let mut runs: Vec<InlineRun> = Vec::new();
    let mut stops: Vec<CaretStop> = Vec::with_capacity(slice.len() + 1);
    let mut x = start_x;
    let mut boundary_x = x;
    let mut prev_trail = 0.0_f32;
    let mut height = ctx.base_height;

    let struck = ctx.block_style.is_done_task || ctx.block_style.is_cancelled_task;
    let strike_from = ctx.block_style.task_text_start.unwrap_or(0);
    let mut strike: Option<(f32, f32)> = None;

    for unit in slice {
        height = height.max(unit.height);
        if struck
            && unit.range.start >= strike_from
            && let Some((ink_start, ink_end)) = unit.ink
        {
            let span = (x + ink_start, x + ink_end);
            strike = Some(strike.map_or(span, |(s, e)| (s.min(span.0), e.max(span.1))));
        }
        x += unit.lead;
        for (idx, &offset) in unit.grapheme_starts.as_slice().iter().enumerate() {
            let stop_x = if idx == 0 && unit.lead <= 0.0 {
                boundary_x
            } else {
                x
            };
            stops.push(CaretStop { offset, x: stop_x });
        }

        let can_merge = !matches!(unit.kind, RunKind::InlineBox(_))
            && unit.lead <= 0.0
            && prev_trail <= 0.0
            && runs
                .last()
                .is_some_and(|prev| prev.kind == unit.kind && prev.range.end == unit.range.start);

        if can_merge {
            if let Some(prev) = runs.last_mut() {
                prev.range.end = unit.range.end;
                prev.width += unit.width;
            }
        } else {
            runs.push(InlineRun {
                range: unit.range.clone(),
                kind: unit.kind.clone(),
                x,
                width: unit.width,
            });
        }

        x += unit.width;
        boundary_x = x;
        x += unit.trail;
        prev_trail = unit.trail;
    }

    if let Some(offset) = end_stop_offset {
        stops.push(CaretStop {
            offset,
            x: boundary_x,
        });
    }

    out.push(VisualLineLayout {
        range: VisualLine::new(start, end),
        logical_line: ctx.logical_line,
        runs,
        stops,
        y: 0.0,
        width: x,
        height,
        is_collapsed: false,
        block_style: ctx.block_style,
        strike,
    });
}

fn blockquote_line_start_x<S: TextShaper>(
    text: &Content,
    line: usize,
    depth: u8,
    is_touched: bool,
    shaper: &S,
) -> f32 {
    if depth == 0 {
        return 0.0;
    }
    if is_touched {
        return BLOCKQUOTE_BAR_GUTTER;
    }
    let prefix_w = if let Some(prefix_range) = blockquote_prefix_range(text, line, depth)
        && let Ok(slice) = text.slice(prefix_range.clone())
        && !slice.is_empty()
    {
        let boundaries = grapheme_boundaries_in(text, prefix_range.clone());
        let rel: Vec<usize> = boundaries
            .iter()
            .map(|&abs| abs - prefix_range.start)
            .collect();
        shaper
            .shape_run(&slice, RunStyle::SyntaxRevealed, &rel)
            .last()
            .copied()
            .map(sanitize_non_negative)
            .unwrap_or(0.0)
    } else {
        let single = sanitize_non_negative(shaper.measure_grapheme(">", RunStyle::SyntaxRevealed))
            + sanitize_non_negative(shaper.measure_grapheme(" ", RunStyle::SyntaxRevealed));
        single * f32::from(depth)
    };
    BLOCKQUOTE_BAR_GUTTER + prefix_w
}

fn find_inline_math_inner(document: &Document, run_range: &Range<usize>) -> Option<Range<usize>> {
    let mut found = None;
    document.visit_blocks_in_range(run_range.clone(), |block| {
        if found.is_some() {
            return;
        }
        let offset = block.offset();
        for node in block.relative().nodes() {
            for inline in &node.inlines {
                if let Inline::Math { span, content, .. } = inline
                    && offset + span.start == run_range.start
                    && offset + span.end == run_range.end
                {
                    found = Some((offset + content.span.start)..(offset + content.span.end));
                    return;
                }
            }
        }
    });
    found
}

fn fallback_inline_math_inner(text: &Content, run_range: &Range<usize>) -> Range<usize> {
    let Ok(slice) = text.slice(run_range.clone()) else {
        return run_range.clone();
    };
    let delim = if slice.starts_with("$$") && slice.ends_with("$$") && slice.len() >= 4 {
        2
    } else if slice.starts_with('$') && slice.ends_with('$') && slice.len() >= 2 {
        1
    } else {
        0
    };
    (run_range.start + delim)..(run_range.end.saturating_sub(delim))
}

fn find_display_math_content(
    document: &Document,
    run_range: &Range<usize>,
) -> Option<(Span, Vec<LineSpan>)> {
    let mut found = None;
    document.visit_blocks_in_range(run_range.clone(), |block| {
        if found.is_some() {
            return;
        }
        let owned = block.to_owned_block();
        for node in owned.nodes() {
            if let BlockKind::DisplayMath { content, .. } = &node.kind
                && node.span.start < run_range.end
                && run_range.start < node.span.end
            {
                found = Some((content.span, content.lines.clone()));
                return;
            }
        }
    });
    found
}

pub(crate) fn layout_line_range<S: TextShaper>(
    text: &Content,
    decorations: &DocumentDecorations,
    reveal: &RevealState,
    shaper: &S,
    max_width: Option<f32>,
    logical_lines: Range<usize>,
    out: &mut Vec<VisualLineLayout>,
) {
    let line_end = logical_lines.end.min(text.line_count());
    let text_len = text.len_bytes();
    let mut logical_line = logical_lines.start;
    let mut units: Vec<WrapUnit> = Vec::new();
    let mut rel_offsets: Vec<usize> = Vec::new();

    while logical_line < line_end {
        let Ok(line_range) = text.line_range(logical_line) else {
            break;
        };

        if let Some(collapsed) = decorations.collapsed.get(&logical_line)
            && collapsed.range.start == line_range.start
            && collapsed_ends_on_line_boundary(text, collapsed.range.end, text_len)
        {
            let box_size = collapsed
                .measured_box
                .unwrap_or_else(|| measure_box_kind(shaper, &collapsed.box_kind));
            let width = sanitize_non_negative(box_size.width);
            let default_h = sanitize_positive(shaper.line_metrics(RunStyle::BODY).line_height, 1.0);
            let height = sanitize_positive(box_size.height, default_h);
            let range = VisualLine::new(collapsed.range.start, collapsed.range.end);
            out.push(VisualLineLayout {
                range,
                logical_line,
                runs: vec![InlineRun {
                    range: collapsed.range.clone(),
                    kind: RunKind::InlineBox(collapsed.box_kind.clone()),
                    x: 0.0,
                    width,
                }],
                stops: vec![CaretStop {
                    offset: range.start,
                    x: 0.0,
                }],
                y: 0.0,
                width,
                height,
                is_collapsed: true,
                block_style: decorations.block_style(logical_line),
                strike: None,
            });

            while logical_line < line_end
                && text
                    .line_range(logical_line)
                    .is_ok_and(|r| r.start < collapsed.range.end)
            {
                logical_line += 1;
            }
            continue;
        }

        let content_range = text
            .line_content_range(logical_line)
            .unwrap_or_else(|_| line_range.clone());
        let base_style = decorations.base_style(logical_line);
        let block_style = decorations.block_style(logical_line);
        let base_height = sanitize_positive(shaper.line_metrics(base_style).line_height, 1.0);
        let start_x = blockquote_line_start_x(
            text,
            logical_line,
            block_style.blockquote_depth,
            reveal.is_line_touched(logical_line),
            shaper,
        );

        if content_range.is_empty() {
            out.push(VisualLineLayout {
                range: VisualLine::new(line_range.start, line_range.end),
                logical_line,
                runs: Vec::new(),
                stops: vec![CaretStop {
                    offset: line_range.start,
                    x: start_x,
                }],
                y: 0.0,
                width: start_x,
                height: base_height,
                is_collapsed: false,
                block_style,
                strike: None,
            });
        } else {
            let logical_runs = decorations.runs_for_line(text, logical_line, content_range.clone());
            build_wrap_units(
                text,
                &logical_runs,
                shaper,
                base_height,
                &mut units,
                &mut rel_offsets,
            );
            wrap_units_into_lines(
                &units,
                LineWrapContext {
                    logical_line,
                    line_range,
                    content_range,
                    base_height,
                    start_x,
                    block_style,
                    max_width,
                },
                out,
            );
        }

        logical_line += 1;
    }
}

fn proportional_grapheme_in_range(text: &Content, range: Range<usize>, rel_x: f32) -> usize {
    if range.start >= range.end {
        return snap_to_grapheme_back(text, range.start);
    }
    let boundaries = grapheme_boundaries_in(text, range);
    if boundaries.is_empty() {
        return 0;
    }
    let last_idx = boundaries.len() - 1;
    let chosen = ((last_idx as f32) * rel_x.clamp(0.0, 1.0)).round() as usize;
    boundaries[chosen.min(last_idx)]
}

fn proportional_interior_grapheme_in_range(
    text: &Content,
    range: Range<usize>,
    rel_x: f32,
) -> usize {
    if range.start >= range.end {
        return snap_to_grapheme_back(text, range.start);
    }
    let boundaries = grapheme_boundaries_in(text, range);
    if boundaries.len() >= 3 {
        let interior = &boundaries[1..boundaries.len() - 1];
        let last_idx = interior.len() - 1;
        let chosen = ((last_idx as f32) * rel_x.clamp(0.0, 1.0)).round() as usize;
        interior[chosen.min(last_idx)]
    } else {
        boundaries.first().copied().unwrap_or(0)
    }
}
