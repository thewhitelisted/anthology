use anthology_layout::{CaretShape, Layout, RunKind, RunStyle, TextShaper, VisualLineLayout};

use super::heading_hang_offset;

const LINE_END_SAMPLE: &str = "n";

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CaretRect {
    pub left: f32,
    pub top: f32,
    pub width: f32,
    pub height: f32,
}

pub fn caret_rect<S: TextShaper>(
    layout: &Layout,
    shaper: &S,
    head: usize,
    shape: CaretShape,
) -> CaretRect {
    let line = layout.visual_line_layout_at(head);
    let x = layout.x_of(head);
    let width = match shape {
        CaretShape::Bar => 2.0,
        CaretShape::Block | CaretShape::Underline => character_width(line, head, x)
            .filter(|width| *width > 0.0)
            .unwrap_or_else(|| shaper.measure_grapheme(LINE_END_SAMPLE, line_end_style(line))),
    };
    let (top, height) = match shape {
        CaretShape::Bar | CaretShape::Block => (line.y + 2.0, (line.height - 4.0).max(14.0)),
        CaretShape::Underline => (line.y + (line.height - 4.0).max(2.0), 2.0),
    };
    CaretRect {
        left: x - heading_hang_offset(line),
        top,
        width,
        height,
    }
}

fn character_width(line: &VisualLineLayout, head: usize, x: f32) -> Option<f32> {
    let run = line.runs.iter().find(|run| run.range.contains(&head))?;
    let next = line.stops.iter().find(|stop| stop.offset > head);
    let end = next
        .filter(|stop| stop.offset < run.range.end)
        .map_or(run.x + run.width, |stop| stop.x);
    Some(end - x)
}

fn line_end_style(line: &VisualLineLayout) -> RunStyle {
    let last = line.runs.iter().rev().find_map(|run| match run.kind {
        RunKind::Text(style) => Some(style),
        RunKind::Hidden | RunKind::InlineBox(_) => None,
    });
    last.unwrap_or(if line.block_style.in_fenced_code {
        RunStyle::CodeBlock
    } else {
        RunStyle::BODY
    })
}
