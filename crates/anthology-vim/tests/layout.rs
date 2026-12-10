use std::ops::Range;

use anthology_parse::{BlockKind, Document, parse};
use anthology_text::{Content, Loaded, TextBuffer};
use anthology_vim::{LayoutQuery, LayoutViolation, Viewport, VisualLine, check_layout};
use proptest::prelude::*;

const PIECES: &[&str] = &[
    "a",
    "bc",
    " ",
    "e\u{301}",
    "\u{65e5}",
    "\n",
    "\r\n",
    "\n\n",
    "$$\nx\n$$\n",
    "[l](t)",
    "\u{1f1eb}\u{1f1f7}",
];

fn buffer(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn boundaries(text: &Content) -> Vec<usize> {
    let mut found = vec![0];
    while let Some(next) = text
        .next_grapheme_boundary(
            *found
                .last()
                .expect("the fake layout is built from valid positions"),
        )
        .expect("the fake layout is built from valid positions")
    {
        found.push(next);
    }
    found
}

#[derive(Clone)]
struct Fake {
    lines: Vec<VisualLine>,
    boundaries: Vec<usize>,
    collapsed: Vec<VisualLine>,
    hidden: Vec<Range<usize>>,
    revealed: Vec<Range<usize>>,
}

impl Fake {
    fn with_lines(text: &Content, lines: Vec<VisualLine>) -> Fake {
        Fake {
            lines,
            boundaries: boundaries(text),
            collapsed: Vec::new(),
            hidden: Vec::new(),
            revealed: Vec::new(),
        }
    }

    fn wrapped(text: &Content, document: &Document, width: usize) -> Fake {
        let blocks: Vec<Range<usize>> = document
            .blocks()
            .iter()
            .flat_map(|block| block.nodes().to_vec())
            .filter(|node| matches!(node.kind, BlockKind::DisplayMath { .. }))
            .map(|node| {
                let (_, column) = text
                    .line_column(node.span.start)
                    .expect("the fake layout is built from valid positions");
                node.span.start - column..node.span.end
            })
            .collect();
        let all = boundaries(text);
        let mut lines = Vec::new();
        let mut collapsed = Vec::new();
        let mut line = 0;
        while line < text.line_count() {
            let range = text
                .line_range(line)
                .expect("the fake layout is built from valid positions");
            if let Some(block) = blocks.iter().find(|block| block.start == range.start) {
                let visual = VisualLine {
                    start: block.start,
                    end: block.end,
                };
                lines.push(visual);
                collapsed.push(visual);
                while line < text.line_count()
                    && text
                        .line_range(line)
                        .expect("the fake layout is built from valid positions")
                        .start
                        < block.end
                {
                    line += 1;
                }
                continue;
            }
            let content = text
                .line_content_range(line)
                .expect("the fake layout is built from valid positions");
            let cuts: Vec<usize> = all
                .iter()
                .copied()
                .filter(|&at| content.start < at && at < content.end)
                .collect();
            let mut start = range.start;
            for (index, &cut) in cuts.iter().enumerate() {
                if (index + 1) % width == 0 {
                    lines.push(VisualLine { start, end: cut });
                    start = cut;
                }
            }
            lines.push(VisualLine {
                start,
                end: range.end,
            });
            line += 1;
        }
        let hidden = document
            .blocks()
            .iter()
            .flat_map(|block| block.nodes().to_vec())
            .flat_map(|node| node.inlines)
            .filter_map(|inline| match inline {
                anthology_parse::Inline::Link { label, span, .. } => Some(label.end..span.end),
                _ => None,
            })
            .collect();
        Fake {
            lines,
            boundaries: all,
            collapsed,
            hidden,
            revealed: Vec::new(),
        }
    }

    fn index_of(&self, line: VisualLine) -> Option<usize> {
        self.lines.iter().position(|&candidate| candidate == line)
    }
}

impl LayoutQuery for Fake {
    fn visual_line_at(&self, offset: usize) -> VisualLine {
        let last = *self
            .lines
            .last()
            .expect("the fake layout is built from valid positions");
        self.lines
            .iter()
            .copied()
            .find(|line| line.start <= offset && offset < line.end)
            .unwrap_or(last)
    }

    fn visual_line_above(&self, line: VisualLine) -> Option<VisualLine> {
        let index = self.index_of(line)?;
        index.checked_sub(1).map(|above| self.lines[above])
    }

    fn visual_line_below(&self, line: VisualLine) -> Option<VisualLine> {
        let index = self.index_of(line)?;
        self.lines.get(index + 1).copied()
    }

    fn x_of(&self, offset: usize) -> f32 {
        let line = self.visual_line_at(offset);
        if self.collapsed.contains(&line) {
            return 0.0;
        }
        self.boundaries
            .iter()
            .filter(|&&at| line.start < at && at <= offset)
            .filter(|&&at| {
                !self
                    .hidden
                    .iter()
                    .any(|hidden| hidden.start < at && at <= hidden.end)
            })
            .count() as f32
    }

    fn offset_at_x(&self, line: VisualLine, x: f32) -> usize {
        let is_last = self.index_of(line) == Some(self.lines.len() - 1);
        self.boundaries
            .iter()
            .copied()
            .filter(|&at| (line.start <= at && at < line.end) || (is_last && at == line.end))
            .min_by(|a, b| {
                (self.x_of(*a) - x)
                    .abs()
                    .total_cmp(&(self.x_of(*b) - x).abs())
            })
            .expect("the fake layout is built from valid positions")
    }

    fn viewport(&self) -> Viewport {
        Viewport {
            first: self.lines[0],
            last: self.lines[(self.lines.len() - 1).min(4)],
        }
    }

    fn revealed(&self) -> Vec<Range<usize>> {
        self.revealed.clone()
    }
}

type Expected = fn(&LayoutViolation) -> bool;

#[derive(Clone, Copy, Debug)]
enum Flaw {
    FirstLineLate,
    NoAbove,
    GapBelow,
    LastShort,
    LoopsForever,
    WrongLineAt,
    NegativeX,
    NanX,
    DecreasingX,
    HitAlwaysAtStart,
    HitPastTheLine,
    HitFarBetweenStops,
    HitFarLeftOfTheLine,
    HitFarRightOfTheLine,
    RevealedOnly(usize, usize),
    ViewportUpsideDown,
    OverlappingReveal,
}

struct Flawed {
    fake: Fake,
    flaw: Flaw,
}

impl LayoutQuery for Flawed {
    fn visual_line_at(&self, offset: usize) -> VisualLine {
        match self.flaw {
            Flaw::FirstLineLate if offset == 0 => self.fake.lines[1],
            Flaw::LoopsForever if offset == 0 => line(0, 1),
            Flaw::WrongLineAt if offset > 0 => self.fake.lines[0],
            _ => self.fake.visual_line_at(offset),
        }
    }

    fn visual_line_above(&self, line: VisualLine) -> Option<VisualLine> {
        match self.flaw {
            Flaw::NoAbove => None,
            Flaw::LoopsForever => line.start.checked_sub(1).map(|start| VisualLine {
                start,
                end: start + 1,
            }),
            Flaw::LastShort => self.fake.visual_line_above(VisualLine {
                start: line.start,
                end: self.fake.lines.iter().find(|l| l.start == line.start)?.end,
            }),
            _ => self.fake.visual_line_above(line),
        }
    }

    fn visual_line_below(&self, line: VisualLine) -> Option<VisualLine> {
        let below = self.fake.visual_line_below(line);
        match (self.flaw, below) {
            (Flaw::GapBelow, Some(below)) => Some(VisualLine {
                start: below.start + 1,
                end: below.end,
            }),
            (Flaw::LastShort, Some(below))
                if self.fake.index_of(below) == Some(self.fake.lines.len() - 1) =>
            {
                Some(VisualLine {
                    start: below.start,
                    end: below.end - 1,
                })
            }
            (Flaw::LoopsForever, _) => Some(VisualLine {
                start: line.end,
                end: line.end + 1,
            }),
            _ => below,
        }
    }

    fn x_of(&self, offset: usize) -> f32 {
        let x = self.fake.x_of(offset);
        match self.flaw {
            Flaw::NegativeX => -1.0 - x,
            Flaw::NanX => f32::NAN,
            Flaw::DecreasingX => 100.0 - x,
            _ => x,
        }
    }

    fn offset_at_x(&self, line: VisualLine, x: f32) -> usize {
        match self.flaw {
            Flaw::HitAlwaysAtStart => line.start,
            Flaw::HitPastTheLine => line.end,
            Flaw::HitFarBetweenStops | Flaw::HitFarLeftOfTheLine | Flaw::HitFarRightOfTheLine => {
                let nearest = self.fake.offset_at_x(line, x);
                let is_last = self.fake.index_of(line) == Some(self.fake.lines.len() - 1);
                let stops: Vec<usize> = self
                    .fake
                    .boundaries
                    .iter()
                    .copied()
                    .filter(|&at| {
                        (line.start <= at && at < line.end) || (is_last && at == line.end)
                    })
                    .collect();
                let xs: Vec<f32> = stops.iter().map(|&at| self.fake.x_of(at)).collect();
                let low = xs.iter().copied().fold(f32::INFINITY, f32::min);
                let high = xs.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let flawed_here = match self.flaw {
                    Flaw::HitFarBetweenStops => low < x && x < high && !xs.contains(&x),
                    Flaw::HitFarLeftOfTheLine => x < low,
                    _ => x > high,
                };
                if !flawed_here {
                    return nearest;
                }
                stops
                    .iter()
                    .zip(&xs)
                    .max_by(|a, b| (a.1 - x).abs().total_cmp(&(b.1 - x).abs()))
                    .map_or(nearest, |(&stop, _)| stop)
            }
            _ => self.fake.offset_at_x(line, x),
        }
    }

    fn viewport(&self) -> Viewport {
        match self.flaw {
            Flaw::ViewportUpsideDown => Viewport {
                first: self.fake.lines[1],
                last: self.fake.lines[0],
            },
            _ => self.fake.viewport(),
        }
    }

    fn revealed(&self) -> Vec<Range<usize>> {
        match self.flaw {
            Flaw::OverlappingReveal => vec![0..2, 1..3],
            Flaw::RevealedOnly(start, end) => only(start..end),
            _ => self.fake.revealed(),
        }
    }
}

fn only(range: Range<usize>) -> Vec<Range<usize>> {
    vec![range]
}

fn line(start: usize, end: usize) -> VisualLine {
    VisualLine { start, end }
}

#[test]
fn a_wrapping_layout_with_collapsed_math_and_hidden_link_syntax_keeps_every_law() {
    let text = "abcdef\n$$\nx\n$$\nsee [l](target) here\n\n\u{65e5}e\u{301}x\n";
    let content = buffer(text);
    let document = parse(text);
    let mut fake = Fake::wrapped(&content, &document, 3);
    fake.revealed = vec![0..1, 4..6];
    assert_eq!(fake.lines[..3], [line(0, 3), line(3, 7), line(7, 15)]);
    assert_eq!(fake.lines.last(), Some(&line(text.len(), text.len())));
    assert_eq!(check_layout(&fake, &content, &document), Ok(()));
}

#[test]
fn every_broken_law_is_reported() {
    let text = "abcdef ghij\nklm\nno\n";
    let content = buffer(text);
    let document = parse(text);
    let mut fake = Fake::wrapped(&content, &document, 4);
    fake.revealed = Vec::from_iter([0..1, 2..3]);
    assert_eq!(check_layout(&fake, &content, &document), Ok(()));
    let cases: &[(Flaw, Expected)] = &[
        (Flaw::FirstLineLate, |v| {
            matches!(v, LayoutViolation::FirstLineStartsLate { .. })
        }),
        (Flaw::NoAbove, |v| {
            matches!(v, LayoutViolation::AboveIsNotTheInverseOfBelow { .. })
        }),
        (Flaw::GapBelow, |v| matches!(v, LayoutViolation::Gap { .. })),
        (Flaw::LastShort, |v| {
            matches!(v, LayoutViolation::LastLineEndsEarly { .. })
        }),
        (Flaw::LoopsForever, |v| {
            matches!(v, LayoutViolation::EndlessLines { .. })
        }),
        (Flaw::WrongLineAt, |v| {
            matches!(v, LayoutViolation::WrongLineAt { .. })
        }),
        (Flaw::NegativeX, |v| {
            matches!(v, LayoutViolation::BadX { .. })
        }),
        (Flaw::NanX, |v| matches!(v, LayoutViolation::BadX { .. })),
        (Flaw::DecreasingX, |v| {
            matches!(v, LayoutViolation::XDecreases { .. })
        }),
        (Flaw::HitAlwaysAtStart, |v| {
            matches!(v, LayoutViolation::HitNotNearest { .. })
        }),
        (Flaw::HitPastTheLine, |v| {
            matches!(v, LayoutViolation::HitOutsideLine { .. })
        }),
        (Flaw::HitFarBetweenStops, |v| {
            matches!(v, LayoutViolation::HitNotNearest { .. })
        }),
        (Flaw::HitFarLeftOfTheLine, |v| {
            matches!(v, LayoutViolation::HitNotNearest { .. })
        }),
        (Flaw::HitFarRightOfTheLine, |v| {
            matches!(v, LayoutViolation::HitNotNearest { .. })
        }),
        (Flaw::ViewportUpsideDown, |v| {
            matches!(v, LayoutViolation::ViewportNotInLayout { .. })
        }),
        (Flaw::OverlappingReveal, |v| {
            matches!(v, LayoutViolation::RevealedRanges { .. })
        }),
    ];
    for (flaw, expected) in cases {
        let flawed = Flawed {
            fake: fake.clone(),
            flaw: *flaw,
        };
        let found = check_layout(&flawed, &content, &document);
        assert!(found.as_ref().is_err_and(expected), "{flaw:?}: {found:?}");
    }
}

#[test]
fn revealed_ranges_must_be_non_empty_and_on_grapheme_boundaries() {
    let text = "ae\u{301}b\n";
    let content = buffer(text);
    let document = parse(text);
    let fake = Fake::wrapped(&content, &document, 8);
    for (start, end, accepted) in [
        (1, 4, true),
        (0, 6, true),
        (1, 1, false),
        (4, 4, false),
        (2, 4, false),
        (1, 2, false),
    ] {
        let flawed = Flawed {
            fake: fake.clone(),
            flaw: Flaw::RevealedOnly(start, end),
        };
        let found = check_layout(&flawed, &content, &document);
        if accepted {
            assert_eq!(found, Ok(()), "{start}..{end}");
        } else {
            assert_eq!(
                found,
                Err(LayoutViolation::RevealedRanges {
                    revealed: only(start..end)
                }),
                "{start}..{end}"
            );
        }
    }
}

#[test]
fn lines_that_break_the_shape_rules_are_reported() {
    let check = |text: &str, lines: Vec<VisualLine>| {
        let content = buffer(text);
        check_layout(&Fake::with_lines(&content, lines), &content, &parse(text))
    };
    assert_eq!(
        check("e\u{301}x\n", vec![line(0, 1), line(1, 5), line(5, 5)]),
        Err(LayoutViolation::EdgeInsideGrapheme { line: line(0, 1) })
    );
    assert_eq!(
        check("a\r\nb", vec![line(0, 2), line(2, 4)]),
        Err(LayoutViolation::EdgeInsideGrapheme { line: line(0, 2) })
    );
    assert_eq!(
        check("a\nb\nc", vec![line(0, 4), line(4, 5)]),
        Err(LayoutViolation::LineBreakInsideLine {
            line: line(0, 4),
            at: 1
        })
    );
    assert_eq!(check("$$\nx\n$$\ny", vec![line(0, 8), line(8, 9)]), Ok(()));
    assert_eq!(
        check("> $$\n> x\n> $$\ny", vec![line(0, 14), line(14, 15)]),
        Ok(())
    );
    assert_eq!(
        check("ab", vec![line(0, 1), line(1, 1), line(1, 2)]),
        Err(LayoutViolation::EmptyOrReversedLine { line: line(1, 1) })
    );
    assert_eq!(
        check("ab", vec![line(0, 2), line(2, 1), line(1, 2)]),
        Err(LayoutViolation::EmptyOrReversedLine { line: line(2, 1) })
    );
    assert_eq!(
        check("a\n", vec![line(0, 2)]),
        Err(LayoutViolation::LastLineEmptiness { last: line(0, 2) })
    );
    assert_eq!(
        check("ab", vec![line(0, 2), line(2, 2)]),
        Err(LayoutViolation::LastLineEmptiness { last: line(2, 2) })
    );
    assert_eq!(check("", vec![line(0, 0)]), Ok(()));
    assert_eq!(check("\n", vec![line(0, 1), line(1, 1)]), Ok(()));
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 256, failure_persistence: None, ..ProptestConfig::default() })]

    #[test]
    fn a_monospace_wrapping_layout_satisfies_the_laws(
        pieces in prop::collection::vec(prop::sample::select(PIECES), 0..24),
        width in 1usize..6,
    ) {
        let text = pieces.concat();
        let content = buffer(&text);
        let document = parse(&text);
        let fake = Fake::wrapped(&content, &document, width);
        prop_assert_eq!(check_layout(&fake, &content, &document), Ok(()));
    }
}
