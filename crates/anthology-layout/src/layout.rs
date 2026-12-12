use std::ops::Range;

use anthology_parse::Document;
use anthology_text::Content;

use crate::reveal::{CursorState, RevealState, compute_reveal};
use crate::runs::{DocumentDecorations, InlineRun, LogicalRun, RunKind};
use crate::shaper::{RunStyle, TextShaper, sanitize_non_negative, sanitize_positive};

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
    ) -> Self {
        let reveal = compute_reveal(text, document, cursor);
        let decorations = DocumentDecorations::build(text, document, &reveal);
        let max_width = config.max_width.filter(|w| w.is_finite() && *w > 0.0);
        let viewport_height = sanitize_non_negative(config.viewport_height);

        let mut lines: Vec<VisualLineLayout> = Vec::new();
        let line_count = text.line_count();
        let text_len = text.len_bytes();
        let mut logical_line = 0;

        while logical_line < line_count {
            let Ok(line_range) = text.line_range(logical_line) else {
                break;
            };

            if let Some(collapsed) = decorations.collapsed.get(&logical_line)
                && collapsed.range.start == line_range.start
                && collapsed_ends_on_line_boundary(text, collapsed.range.end, text_len)
            {
                let box_size = shaper.measure_box(collapsed.box_kind.as_shaper_kind());
                let width = sanitize_non_negative(box_size.width);
                let default_h =
                    sanitize_positive(shaper.line_metrics(RunStyle::Body).line_height, 1.0);
                let height = sanitize_positive(box_size.height, default_h);
                let range = VisualLine::new(collapsed.range.start, collapsed.range.end);
                lines.push(VisualLineLayout {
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
                });

                while logical_line < line_count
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
            let base_height = sanitize_positive(shaper.line_metrics(base_style).line_height, 1.0);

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
                });
            } else {
                let logical_runs =
                    decorations.runs_for_line(text, logical_line, content_range.clone());
                let units = build_wrap_units(text, &logical_runs, shaper, base_height);
                wrap_units_into_lines(
                    &units,
                    logical_line,
                    line_range,
                    content_range,
                    base_height,
                    max_width,
                    &mut lines,
                );
            }

            logical_line += 1;
        }

        if lines.is_empty() {
            let base_height =
                sanitize_positive(shaper.line_metrics(RunStyle::Body).line_height, 1.0);
            lines.push(VisualLineLayout {
                range: VisualLine::new(0, 0),
                logical_line: 0,
                runs: Vec::new(),
                stops: vec![CaretStop { offset: 0, x: 0.0 }],
                y: 0.0,
                width: 0.0,
                height: base_height,
                is_collapsed: false,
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
            viewport_height,
            first_visible_index: 0,
            total_height: y,
        }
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
            Err(0) => 0.0,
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

struct WrapUnit {
    range: Range<usize>,
    kind: RunKind,
    width: f32,
    height: f32,
    is_whitespace: bool,
    grapheme_starts: Vec<usize>,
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

fn build_wrap_units<S: TextShaper>(
    text: &Content,
    logical_runs: &[LogicalRun],
    shaper: &S,
    base_height: f32,
) -> Vec<WrapUnit> {
    let mut units = Vec::new();

    for run in logical_runs {
        if run.range.start >= run.range.end {
            continue;
        }
        let boundaries = grapheme_boundaries_in(text, run.range.clone());
        if boundaries.len() < 2 {
            continue;
        }

        match &run.kind {
            RunKind::Hidden => {
                for pair in boundaries.windows(2) {
                    units.push(WrapUnit {
                        range: pair[0]..pair[1],
                        kind: RunKind::Hidden,
                        width: 0.0,
                        height: base_height,
                        is_whitespace: false,
                        grapheme_starts: vec![pair[0]],
                    });
                }
            }
            RunKind::InlineBox(box_kind) => {
                let size = shaper.measure_box(box_kind.as_shaper_kind());
                let width = sanitize_non_negative(size.width);
                let height = sanitize_positive(size.height, base_height).max(base_height);
                let grapheme_starts = boundaries[..boundaries.len() - 1].to_vec();
                units.push(WrapUnit {
                    range: run.range.clone(),
                    kind: RunKind::InlineBox(box_kind.clone()),
                    width,
                    height,
                    is_whitespace: false,
                    grapheme_starts,
                });
            }
            RunKind::Text(style) => {
                let slice = text.slice(run.range.clone()).unwrap_or_default();
                let rel_offsets: Vec<usize> = boundaries
                    .iter()
                    .map(|&abs| abs - run.range.start)
                    .collect();
                let raw_xs = shaper.shape_run(&slice, *style, &rel_offsets);
                let line_h =
                    sanitize_positive(shaper.line_metrics(*style).line_height, base_height)
                        .max(base_height);

                let mut prev_x = 0.0_f32;
                for (idx, pair) in boundaries.windows(2).enumerate() {
                    let next_raw = raw_xs.get(idx + 1).copied().unwrap_or(prev_x);
                    let next_x = sanitize_non_negative(next_raw).max(prev_x);
                    let width = (next_x - prev_x).max(0.0);
                    prev_x = next_x;

                    let cluster = slice
                        .get(rel_offsets[idx]..rel_offsets[idx + 1])
                        .unwrap_or("");
                    let is_whitespace = cluster == " " || cluster == "\t";

                    units.push(WrapUnit {
                        range: pair[0]..pair[1],
                        kind: RunKind::Text(*style),
                        width,
                        height: line_h,
                        is_whitespace,
                        grapheme_starts: vec![pair[0]],
                    });
                }
            }
        }
    }

    units
}

fn wrap_units_into_lines(
    units: &[WrapUnit],
    logical_line: usize,
    line_range: Range<usize>,
    content_range: Range<usize>,
    base_height: f32,
    max_width: Option<f32>,
    out: &mut Vec<VisualLineLayout>,
) {
    if units.is_empty() {
        out.push(VisualLineLayout {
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
        });
        return;
    }

    let mut line_start_unit = 0usize;
    let mut cur_x = 0.0_f32;
    let mut last_break_unit: Option<usize> = None;

    for i in 0..units.len() {
        let unit = &units[i];
        if let Some(max_w) = max_width {
            while cur_x > 0.0 && cur_x + unit.width > max_w {
                let split_at = match last_break_unit {
                    Some(brk) if brk > line_start_unit && brk <= i => brk,
                    _ => i,
                };
                emit_visual_line(
                    &units[line_start_unit..split_at],
                    logical_line,
                    units[line_start_unit].range.start,
                    units[split_at - 1].range.end,
                    None,
                    base_height,
                    out,
                );
                line_start_unit = split_at;
                cur_x = 0.0;
                last_break_unit = None;
                for (offset_idx, carried) in units[line_start_unit..i].iter().enumerate() {
                    cur_x += carried.width;
                    if carried.is_whitespace {
                        last_break_unit = Some(line_start_unit + offset_idx + 1);
                    }
                }
            }
        }
        cur_x += unit.width;
        if unit.is_whitespace {
            last_break_unit = Some(i + 1);
        }
    }

    let trailing_break = (content_range.end < line_range.end).then_some(content_range.end);
    emit_visual_line(
        &units[line_start_unit..],
        logical_line,
        units[line_start_unit].range.start,
        line_range.end,
        trailing_break,
        base_height,
        out,
    );
}

fn emit_visual_line(
    slice: &[WrapUnit],
    logical_line: usize,
    start: usize,
    end: usize,
    trailing_break_offset: Option<usize>,
    base_height: f32,
    out: &mut Vec<VisualLineLayout>,
) {
    let mut runs: Vec<InlineRun> = Vec::new();
    let mut stops: Vec<CaretStop> = Vec::with_capacity(slice.len() + 1);
    let mut x = 0.0_f32;
    let mut height = base_height;

    for unit in slice {
        height = height.max(unit.height);
        for &offset in &unit.grapheme_starts {
            stops.push(CaretStop { offset, x });
        }

        let can_merge = !matches!(unit.kind, RunKind::InlineBox(_))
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
    }

    if let Some(break_offset) = trailing_break_offset {
        stops.push(CaretStop {
            offset: break_offset,
            x,
        });
    }

    out.push(VisualLineLayout {
        range: VisualLine::new(start, end),
        logical_line,
        runs,
        stops,
        y: 0.0,
        width: x,
        height,
        is_collapsed: false,
    });
}
