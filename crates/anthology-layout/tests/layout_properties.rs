use anthology_layout::{
    BoxSize, CaretShape, CursorState, InlineBoxKind, Layout, LayoutConfig, LineMetrics,
    MonospaceShaper, RunStyle, TextShaper, TokenClass, VisualLine,
};
use anthology_parse::{BlockKind, Document, parse};
use anthology_text::{Content, Loaded, Selection, SelectionKind, TextBuffer, VisualKind};
use proptest::prelude::*;

const PIECES: &[&str] = &[
    "a",
    "bc",
    "word",
    " ",
    "\t",
    "e\u{301}",
    "\u{65e5}",
    "\u{1f1eb}\u{1f1f7}",
    "\u{1f469}\u{200d}\u{1f52c}",
    "\n",
    "\r\n",
    "\n\n",
    "# ",
    "## Title\n",
    "$$\nx + y\n$$\n",
    "---\ntags: [a]\n---\n",
    "```rust\nfn f() {}\n```\n",
    "- [ ] task @due(2026-12-05) !high #t\n",
    "- [ ] x #t",
    "> quote\n",
    "[lbl](target)",
    "`code`",
    "$a+b$",
    "<https://example.com>",
    "\u{301}",
];

fn all_pills(_: &str) -> TokenClass {
    TokenClass::Pill
}

fn buffer(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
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

fn assert_c5_laws(layout: &Layout, text: &Content, document: &Document) {
    let len = text.len_bytes();
    let whole = text.text();
    let boundaries = grapheme_boundaries(text);

    let first = layout.visual_line_at(0);
    assert_eq!(first.start, 0, "first visual line must start at 0");
    assert_eq!(
        layout.visual_line_above(first),
        None,
        "first visual line has no line above"
    );

    let mut walked = vec![first];
    let mut current = first;
    while let Some(below) = layout.visual_line_below(current) {
        assert_eq!(
            below.start, current.end,
            "visual lines must be contiguous: {current:?} -> {below:?}"
        );
        assert_eq!(
            layout.visual_line_above(below),
            Some(current),
            "visual_line_above must invert visual_line_below"
        );
        assert!(walked.len() <= len + 1, "walked more lines than bytes + 1");
        walked.push(below);
        current = below;
    }
    assert_eq!(current.end, len, "last visual line must end at len_bytes");
    assert_eq!(walked.len(), layout.line_count());

    let ends_open = len == 0 || whole.ends_with('\n');
    for (index, &line) in walked.iter().enumerate() {
        let is_last = index + 1 == walked.len();
        assert!(line.start <= line.end, "reversed line {line:?}");
        if !is_last {
            assert!(line.start < line.end, "non-last line is empty: {line:?}");
        } else {
            assert_eq!(
                line.start == line.end,
                ends_open,
                "last line emptiness mismatch for {line:?} (ends_open={ends_open})"
            );
        }
        assert!(
            text.is_grapheme_boundary(line.start),
            "line.start {} is not a grapheme boundary",
            line.start
        );
        assert!(
            text.is_grapheme_boundary(line.end),
            "line.end {} is not a grapheme boundary",
            line.end
        );
        let inner_break = whole[line.start..line.end]
            .match_indices('\n')
            .map(|(at, _)| line.start + at)
            .find(|&at| at + 1 != line.end);
        if let Some(at) = inner_break {
            assert!(
                inside_collapsible_block(text, document, line),
                "internal line break at {at} inside non-collapsible line {line:?}"
            );
        }
    }

    for (index, &line) in walked.iter().enumerate() {
        let is_last = index + 1 == walked.len();
        let stops: Vec<usize> = boundaries
            .iter()
            .copied()
            .filter(|&at| (line.start <= at && at < line.end) || (is_last && at == line.end))
            .collect();
        assert!(
            !stops.is_empty(),
            "every visual line must have at least one stop"
        );

        for &offset in &stops {
            assert_eq!(
                layout.visual_line_at(offset),
                line,
                "visual_line_at({offset}) mismatch"
            );
        }

        let xs: Vec<f32> = stops.iter().map(|&offset| layout.x_of(offset)).collect();
        for (&offset, &x) in stops.iter().zip(&xs) {
            assert!(
                x.is_finite() && x >= 0.0,
                "bad x={x} at offset={offset} on line={line:?}"
            );
        }
        for (pair, x_pair) in stops.windows(2).zip(xs.windows(2)) {
            assert!(
                x_pair[1] >= x_pair[0],
                "x decreases from {} ({}) to {} ({})",
                pair[0],
                x_pair[0],
                pair[1],
                x_pair[1]
            );
        }

        let mut samples = xs.clone();
        samples.extend(xs.windows(2).map(|w| (w[0] + w[1]) / 2.0));
        if let (Some(&first_x), Some(&last_x)) = (xs.first(), xs.last()) {
            samples.extend([first_x - 1.0, last_x + 1.0, -50.0, last_x + 500.0]);
        }
        for sample_x in samples {
            let found = layout.offset_at_x(line, sample_x);
            let pos = stops.iter().position(|&s| s == found).unwrap_or_else(|| {
                panic!("offset_at_x({line:?}, {sample_x}) = {found} not in stops {stops:?}")
            });
            let dist = (xs[pos] - sample_x).abs();
            for (&other_stop, &other_x) in stops.iter().zip(&xs) {
                assert!(
                    (other_x - sample_x).abs() >= dist,
                    "offset_at_x({line:?}, {sample_x}) returned {found} (x={}, dist={dist}), \
                     but {other_stop} (x={other_x}, dist={}) is nearer",
                    xs[pos],
                    (other_x - sample_x).abs()
                );
            }
        }
    }

    let viewport = layout.viewport();
    let first_idx = walked.iter().position(|&l| l == viewport.first);
    let last_idx = walked.iter().position(|&l| l == viewport.last);
    assert!(
        matches!((first_idx, last_idx), (Some(f), Some(l)) if f <= l),
        "invalid viewport {viewport:?}"
    );

    let revealed = layout.revealed();
    for range in &revealed {
        assert!(
            range.start < range.end,
            "empty/reversed revealed range {range:?}"
        );
        assert!(
            text.is_grapheme_boundary(range.start),
            "revealed start {} is not a grapheme boundary",
            range.start
        );
        assert!(
            text.is_grapheme_boundary(range.end),
            "revealed end {} is not a grapheme boundary",
            range.end
        );
    }
    for pair in revealed.windows(2) {
        assert!(
            pair[0].end <= pair[1].start,
            "revealed ranges not sorted/disjoint: {:?} and {:?}",
            pair[0],
            pair[1]
        );
    }
}

#[test]
fn empty_and_trailing_newline_buffers_satisfy_c5() {
    let shaper = MonospaceShaper::default();
    for text in ["", "\n", "\r\n", "a", "a\n", "a\r\n", "a\r\nb"] {
        let buf = buffer(text);
        let doc = parse(text);
        let layout = Layout::build(
            &buf,
            &doc,
            CursorState::bar(0),
            &shaper,
            LayoutConfig {
                max_width: Some(16.0),
                viewport_height: 100.0,
            },
            all_pills,
        );
        assert_c5_laws(&layout, &buf, &doc);
    }
}

#[test]
fn soft_wrap_prefers_word_boundaries_and_assigns_wrap_point_to_line_below() {
    let text = "hello world again";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);

    let layout = Layout::build(
        &buf,
        &doc,
        CursorState::bar(0),
        &shaper,
        LayoutConfig {
            max_width: Some(70.0),
            viewport_height: 200.0,
        },
        all_pills,
    );
    assert_c5_laws(&layout, &buf, &doc);
    assert_eq!(layout.line_count(), 3);
    assert_eq!(layout.lines()[0].range, VisualLine::new(0, 6));
    assert_eq!(layout.lines()[1].range, VisualLine::new(6, 12));
    assert_eq!(layout.lines()[2].range, VisualLine::new(12, 17));

    assert_eq!(layout.visual_line_at(6), VisualLine::new(6, 12));
    assert_eq!(layout.x_of(6), 0.0);
}

#[test]
fn viewport_helpers_and_scroll_to_first_line() {
    let text = "line 0\nline 1\nline 2\nline 3\nline 4\nline 5";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(8.0, 20.0);

    let mut layout = Layout::build(
        &buf,
        &doc,
        CursorState::bar(0),
        &shaper,
        LayoutConfig {
            max_width: None,
            viewport_height: 50.0,
        },
        all_pills,
    );
    assert_c5_laws(&layout, &buf, &doc);
    assert_eq!(layout.viewport_lines().len(), 3);
    assert_eq!(layout.viewport().first, layout.lines()[0].range);
    assert_eq!(layout.viewport().last, layout.lines()[2].range);

    let target = layout.lines()[3].range;
    assert!(layout.scroll_to_first_line(target));
    assert_eq!(layout.viewport().first, target);
    assert_eq!(layout.viewport_lines().len(), 3);
    assert_eq!(layout.viewport().last, layout.lines()[5].range);

    assert!(!layout.scroll_to_first_line(VisualLine::new(1, 2)));
    assert_eq!(layout.viewport().first, target);

    let hit = layout.offset_at_point(16.0, 25.0);
    assert_eq!(hit, text.find("line 1").expect("line 1") + 2);
}

#[test]
fn non_finite_and_extreme_coordinates_clamp_cleanly() {
    let text = "abcd\nefgh";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(8.0, 20.0);

    let mut layout = Layout::build(
        &buf,
        &doc,
        CursorState::bar(0),
        &shaper,
        LayoutConfig {
            max_width: None,
            viewport_height: 20.0,
        },
        all_pills,
    );
    let first_line = layout.lines()[0].range;
    let last_line = layout.lines()[1].range;

    assert_eq!(layout.offset_at_x(first_line, f32::NAN), 0);
    assert_eq!(layout.offset_at_x(first_line, f32::NEG_INFINITY), 0);
    assert_eq!(layout.offset_at_x(first_line, f32::INFINITY), 4);
    assert_eq!(layout.offset_at_x(first_line, f32::MAX), 4);

    assert_eq!(layout.offset_at_x(last_line, f32::NAN), 5);
    assert_eq!(layout.offset_at_x(last_line, f32::NEG_INFINITY), 5);
    assert_eq!(layout.offset_at_x(last_line, f32::INFINITY), 9);
    assert_eq!(layout.offset_at_x(last_line, f32::MAX), 9);

    assert_eq!(layout.line_at_y(f32::NAN).range, first_line);
    assert_eq!(layout.line_at_y(f32::NEG_INFINITY).range, first_line);
    assert_eq!(layout.line_at_y(f32::INFINITY).range, last_line);
    assert_eq!(layout.line_at_y(f32::MAX).range, last_line);

    layout.scroll_to_y(f32::INFINITY);
    assert_eq!(layout.viewport().first, last_line);
    layout.scroll_to_y(f32::MAX);
    assert_eq!(layout.viewport().first, last_line);
    layout.scroll_to_y(f32::NEG_INFINITY);
    assert_eq!(layout.viewport().first, first_line);
    layout.scroll_to_y(f32::NAN);
    assert_eq!(layout.viewport().first, first_line);
}

struct InsetShaper {
    base: MonospaceShaper,
    inset: f32,
}

const PILL_GLYPH_W: f32 = 6.0;

impl TextShaper for InsetShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match (cluster, style) {
            ("" | "\n" | "\r\n", _) => 0.0,
            (_, RunStyle::PillToken) => PILL_GLYPH_W,
            _ => self.base.measure_grapheme(cluster, style),
        }
    }

    fn line_metrics(&self, style: RunStyle) -> LineMetrics {
        self.base.line_metrics(style)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::TaskPill { text } => BoxSize::new(
                text.chars().count() as f32 * PILL_GLYPH_W + 2.0 * self.inset,
                self.base.line_height,
            ),
            other => self.base.measure_box(other),
        }
    }
}

fn arb_markdown() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(PIECES), 0..24).prop_map(|parts| parts.concat())
}

#[derive(Debug, Clone, Copy)]
enum ModeSpec {
    Bar,
    Block,
    Exclusive,
    VisualChar,
    VisualLine,
    VisualBlock { to_line_end: bool },
}

fn arb_mode() -> impl Strategy<Value = ModeSpec> {
    prop_oneof![
        Just(ModeSpec::Bar),
        Just(ModeSpec::Block),
        Just(ModeSpec::Exclusive),
        Just(ModeSpec::VisualChar),
        Just(ModeSpec::VisualLine),
        Just(ModeSpec::VisualBlock { to_line_end: false }),
        Just(ModeSpec::VisualBlock { to_line_end: true }),
    ]
}

fn arb_max_width() -> impl Strategy<Value = Option<f32>> {
    prop_oneof![
        Just(None),
        Just(Some(8.0)),
        Just(Some(16.0)),
        Just(Some(24.0)),
        Just(Some(40.0)),
        Just(Some(96.0)),
    ]
}

proptest! {
    #![proptest_config(test_knobs::cases(256))]

    #[test]
    fn layout_always_satisfies_every_c5_law(
        text in arb_markdown(),
        anchor_idx in any::<usize>(),
        head_idx in any::<usize>(),
        mode in arb_mode(),
        max_width in arb_max_width(),
        inset in prop::sample::select(&[0.0_f32, 5.0][..]),
    ) {
        let buf = buffer(&text);
        let doc = parse(&text);
        let bounds = grapheme_boundaries(&buf);
        let anchor = bounds[anchor_idx % bounds.len()];
        let head = bounds[head_idx % bounds.len()];

        let cursor = match mode {
            ModeSpec::Bar => CursorState::bar(head),
            ModeSpec::Block => CursorState::block(head),
            ModeSpec::Exclusive => CursorState::new(
                Selection {
                    anchor,
                    head,
                    kind: SelectionKind::Exclusive,
                },
                CaretShape::Bar,
            ),
            ModeSpec::VisualChar => CursorState::new(
                Selection {
                    anchor,
                    head,
                    kind: SelectionKind::Visual(VisualKind::Char),
                },
                CaretShape::Block,
            ),
            ModeSpec::VisualLine => CursorState::new(
                Selection {
                    anchor,
                    head,
                    kind: SelectionKind::Visual(VisualKind::Line),
                },
                CaretShape::Block,
            ),
            ModeSpec::VisualBlock { to_line_end } => CursorState::new(
                Selection {
                    anchor,
                    head,
                    kind: SelectionKind::Visual(VisualKind::Block { to_line_end }),
                },
                CaretShape::Block,
            ),
        };

        let shaper = InsetShaper {
            base: MonospaceShaper::default(),
            inset,
        };
        let mut layout = Layout::build(
            &buf,
            &doc,
            cursor,
            &shaper,
            LayoutConfig {
                max_width,
                viewport_height: 60.0,
            }, all_pills);
        assert_c5_laws(&layout, &buf, &doc);

        let scroll_target = layout.lines()[anchor_idx % layout.line_count()].range;
        prop_assert!(layout.scroll_to_first_line(scroll_target));
        prop_assert_eq!(layout.viewport().first, scroll_target);
        assert_c5_laws(&layout, &buf, &doc);
    }

    #[test]
    fn arbitrary_utf8_layout_never_panics_and_satisfies_c5(
        text in ".*",
        head_idx in any::<usize>(),
        max_width in arb_max_width(),
    ) {
        let buf = buffer(&text);
        let doc = parse(&text);
        let bounds = grapheme_boundaries(&buf);
        let head = bounds[head_idx % bounds.len()];
        let shaper = MonospaceShaper::default();
        let layout = Layout::build(
            &buf,
            &doc,
            CursorState::bar(head),
            &shaper,
            LayoutConfig {
                max_width,
                viewport_height: 80.0,
            }, all_pills);
        assert_c5_laws(&layout, &buf, &doc);
    }
}
