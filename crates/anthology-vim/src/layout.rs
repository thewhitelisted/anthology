use std::ops::Range;

use anthology_parse::{BlockKind, Document};
use anthology_text::Content;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct VisualLine {
    pub start: usize,
    pub end: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Viewport {
    pub first: VisualLine,
    pub last: VisualLine,
}

pub trait LayoutQuery {
    fn visual_line_at(&self, offset: usize) -> VisualLine;
    fn visual_line_above(&self, line: VisualLine) -> Option<VisualLine>;
    fn visual_line_below(&self, line: VisualLine) -> Option<VisualLine>;
    fn x_of(&self, offset: usize) -> f32;
    fn offset_at_x(&self, line: VisualLine, x: f32) -> usize;
    fn viewport(&self) -> Viewport;
    fn revealed(&self) -> Vec<Range<usize>>;
}

#[derive(Debug, Clone, PartialEq)]
pub enum LayoutViolation {
    FirstLineStartsLate {
        first: VisualLine,
    },
    AboveIsNotTheInverseOfBelow {
        line: VisualLine,
        above: Option<VisualLine>,
    },
    Gap {
        above: VisualLine,
        below: VisualLine,
    },
    EndlessLines {
        len: usize,
    },
    LastLineEndsEarly {
        last: VisualLine,
        len: usize,
    },
    EmptyOrReversedLine {
        line: VisualLine,
    },
    LastLineEmptiness {
        last: VisualLine,
    },
    EdgeInsideGrapheme {
        line: VisualLine,
    },
    LineBreakInsideLine {
        line: VisualLine,
        at: usize,
    },
    WrongLineAt {
        offset: usize,
        expected: VisualLine,
        found: VisualLine,
    },
    BadX {
        offset: usize,
        x: f32,
    },
    XDecreases {
        offset: usize,
        next: usize,
    },
    HitOutsideLine {
        line: VisualLine,
        x: f32,
        found: usize,
    },
    HitNotNearest {
        line: VisualLine,
        x: f32,
        found: usize,
        nearer: usize,
    },
    ViewportNotInLayout {
        viewport: Viewport,
    },
    RevealedRanges {
        revealed: Vec<Range<usize>>,
    },
}

fn grapheme_boundaries(text: &Content) -> Vec<usize> {
    let mut boundaries = vec![0];
    let mut at = 0;
    while let Some(next) = text
        .next_grapheme_boundary(at)
        .expect("a grapheme boundary is a char boundary")
    {
        boundaries.push(next);
        at = next;
    }
    boundaries
}

fn walk(layout: &dyn LayoutQuery, len: usize) -> Result<Vec<VisualLine>, LayoutViolation> {
    let first = layout.visual_line_at(0);
    if first.start != 0 {
        return Err(LayoutViolation::FirstLineStartsLate { first });
    }
    let above = layout.visual_line_above(first);
    if above.is_some() {
        return Err(LayoutViolation::AboveIsNotTheInverseOfBelow { line: first, above });
    }
    let mut lines = vec![first];
    let mut current = first;
    while let Some(below) = layout.visual_line_below(current) {
        if below.start != current.end {
            return Err(LayoutViolation::Gap {
                above: current,
                below,
            });
        }
        let above = layout.visual_line_above(below);
        if above != Some(current) {
            return Err(LayoutViolation::AboveIsNotTheInverseOfBelow { line: below, above });
        }
        if lines.len() > len {
            return Err(LayoutViolation::EndlessLines { len });
        }
        lines.push(below);
        current = below;
    }
    if current.end != len {
        return Err(LayoutViolation::LastLineEndsEarly { last: current, len });
    }
    Ok(lines)
}

fn inside_collapsible_block(text: &Content, document: &Document, line: VisualLine) -> bool {
    document.blocks().iter().any(|block| {
        block.nodes().iter().any(|node| {
            let collapsible = matches!(
                node.kind,
                BlockKind::DisplayMath { .. } | BlockKind::Frontmatter(_)
            );
            let first_line_start = text
                .line_column(node.span.start)
                .map(|(_, column)| node.span.start - column);
            collapsible
                && first_line_start.is_ok_and(|start| start <= line.start)
                && line.end <= node.span.end
        })
    })
}

fn check_shape(
    text: &Content,
    document: &Document,
    lines: &[VisualLine],
) -> Result<(), LayoutViolation> {
    let len = text.len_bytes();
    let whole = text.text();
    let ends_open = len == 0 || whole.ends_with('\n');
    for (index, &line) in lines.iter().enumerate() {
        let is_last = index + 1 == lines.len();
        if line.end < line.start || (!is_last && line.start == line.end) {
            return Err(LayoutViolation::EmptyOrReversedLine { line });
        }
        if is_last && (line.start == line.end) != ends_open {
            return Err(LayoutViolation::LastLineEmptiness { last: line });
        }
        if !text.is_grapheme_boundary(line.start) || !text.is_grapheme_boundary(line.end) {
            return Err(LayoutViolation::EdgeInsideGrapheme { line });
        }
        let inner_break = whole[line.start..line.end]
            .match_indices('\n')
            .map(|(at, _)| line.start + at)
            .find(|&at| at + 1 != line.end);
        if let Some(at) = inner_break
            && !inside_collapsible_block(text, document, line)
        {
            return Err(LayoutViolation::LineBreakInsideLine { line, at });
        }
    }
    Ok(())
}

fn stops_of(boundaries: &[usize], line: VisualLine, is_last: bool) -> Vec<usize> {
    boundaries
        .iter()
        .copied()
        .filter(|&at| (line.start <= at && at < line.end) || (is_last && at == line.end))
        .collect()
}

fn check_positions(
    layout: &dyn LayoutQuery,
    boundaries: &[usize],
    lines: &[VisualLine],
) -> Result<(), LayoutViolation> {
    for (index, &line) in lines.iter().enumerate() {
        let stops = stops_of(boundaries, line, index + 1 == lines.len());
        for &offset in &stops {
            let found = layout.visual_line_at(offset);
            if found != line {
                return Err(LayoutViolation::WrongLineAt {
                    offset,
                    expected: line,
                    found,
                });
            }
        }
        let xs: Vec<f32> = stops.iter().map(|&offset| layout.x_of(offset)).collect();
        for (&offset, &x) in stops.iter().zip(&xs) {
            if !x.is_finite() || x < 0.0 {
                return Err(LayoutViolation::BadX { offset, x });
            }
        }
        for (pair, x) in stops.windows(2).zip(xs.windows(2)) {
            if x[1] < x[0] {
                return Err(LayoutViolation::XDecreases {
                    offset: pair[0],
                    next: pair[1],
                });
            }
        }
        let mut samples = xs.clone();
        samples.extend(xs.windows(2).map(|x| (x[0] + x[1]) / 2.0));
        if let (Some(first), Some(last)) = (xs.first(), xs.last()) {
            samples.extend([first - 1.0, last + 1.0]);
        }
        for x in samples {
            let found = layout.offset_at_x(line, x);
            let Some(position) = stops.iter().position(|&stop| stop == found) else {
                return Err(LayoutViolation::HitOutsideLine { line, x, found });
            };
            let distance = (xs[position] - x).abs();
            if let Some(nearer) = stops
                .iter()
                .zip(&xs)
                .find(|(_, stop_x)| (*stop_x - x).abs() < distance)
                .map(|(&stop, _)| stop)
            {
                return Err(LayoutViolation::HitNotNearest {
                    line,
                    x,
                    found,
                    nearer,
                });
            }
        }
    }
    Ok(())
}

fn check_view(
    layout: &dyn LayoutQuery,
    text: &Content,
    lines: &[VisualLine],
) -> Result<(), LayoutViolation> {
    let viewport = layout.viewport();
    let first = lines.iter().position(|&line| line == viewport.first);
    let last = lines.iter().position(|&line| line == viewport.last);
    if !matches!((first, last), (Some(first), Some(last)) if first <= last) {
        return Err(LayoutViolation::ViewportNotInLayout { viewport });
    }
    let revealed = layout.revealed();
    let well_formed = revealed.iter().all(|range| {
        range.start < range.end
            && text.is_grapheme_boundary(range.start)
            && text.is_grapheme_boundary(range.end)
    }) && revealed.windows(2).all(|pair| pair[0].end <= pair[1].start);
    if !well_formed {
        return Err(LayoutViolation::RevealedRanges { revealed });
    }
    Ok(())
}

pub fn check_layout(
    layout: &dyn LayoutQuery,
    text: &Content,
    document: &Document,
) -> Result<(), LayoutViolation> {
    let lines = walk(layout, text.len_bytes())?;
    check_shape(text, document, &lines)?;
    check_positions(layout, &grapheme_boundaries(text), &lines)?;
    check_view(layout, text, &lines)
}
