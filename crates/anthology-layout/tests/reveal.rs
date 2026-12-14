use std::ops::Range;

use anthology_layout::{
    BoxKind, CaretShape, CursorState, Layout, LayoutConfig, MonospaceShaper, RunKind, RunStyle,
    compute_reveal,
};
use anthology_parse::parse;
use anthology_text::{Loaded, Selection, SelectionKind, TextBuffer, VisualKind};

fn buffer(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn single(start: usize, end: usize) -> Vec<Range<usize>> {
    vec![Range { start, end }]
}

#[test]
fn bar_caret_reveals_inline_link_only_strictly_inside() {
    let text = "See [label](target) here";
    let buf = buffer(text);
    let doc = parse(text);
    let link_start = text.find('[').expect("link start");
    let link_end = text.find(')').expect("link end") + 1;

    for offset in [0, link_start, link_end, text.len()] {
        let reveal = compute_reveal(&buf, &doc, CursorState::bar(offset));
        assert!(
            reveal.ranges().is_empty(),
            "bar caret at {offset} should not reveal link {link_start}..{link_end}, got {:?}",
            reveal.ranges()
        );
    }

    for offset in (link_start + 1)..link_end {
        let reveal = compute_reveal(&buf, &doc, CursorState::bar(offset));
        assert_eq!(
            reveal.ranges(),
            single(link_start, link_end),
            "bar caret at {offset} should reveal link"
        );
    }
}

#[test]
fn block_cursor_reveals_inline_link_on_delimiters_and_interior() {
    let text = "See [label](target) here";
    let buf = buffer(text);
    let doc = parse(text);
    let link_start = text.find('[').expect("link start");
    let link_end = text.find(')').expect("link end") + 1;

    for offset in link_start..link_end {
        let reveal = compute_reveal(&buf, &doc, CursorState::block(offset));
        assert_eq!(
            reveal.ranges(),
            single(link_start, link_end),
            "block cursor at {offset} should reveal link"
        );
    }

    for offset in [0, link_start - 1, link_end, text.len()] {
        let reveal = compute_reveal(&buf, &doc, CursorState::block(offset));
        assert!(
            reveal.ranges().is_empty(),
            "block cursor at {offset} should not reveal link, got {:?}",
            reveal.ranges()
        );
    }
}

#[test]
fn bar_vs_block_on_inline_code_and_math() {
    let text = "a `code` and $x+1$ b";
    let buf = buffer(text);
    let doc = parse(text);
    let code_start = text.find('`').expect("code start");
    let code_end = code_start + "`code`".len();
    let math_start = text.find('$').expect("math start");
    let math_end = math_start + "$x+1$".len();

    assert!(
        compute_reveal(&buf, &doc, CursorState::bar(code_start))
            .ranges()
            .is_empty()
    );
    assert!(
        compute_reveal(&buf, &doc, CursorState::bar(code_end))
            .ranges()
            .is_empty()
    );
    assert!(
        compute_reveal(&buf, &doc, CursorState::bar(math_start))
            .ranges()
            .is_empty()
    );
    assert!(
        compute_reveal(&buf, &doc, CursorState::bar(math_end))
            .ranges()
            .is_empty()
    );

    assert_eq!(
        compute_reveal(&buf, &doc, CursorState::bar(code_start + 1)).ranges(),
        single(code_start, code_end)
    );
    assert_eq!(
        compute_reveal(&buf, &doc, CursorState::bar(math_start + 1)).ranges(),
        single(math_start, math_end)
    );

    assert_eq!(
        compute_reveal(&buf, &doc, CursorState::block(code_start)).ranges(),
        single(code_start, code_end)
    );
    assert_eq!(
        compute_reveal(&buf, &doc, CursorState::block(math_start)).ranges(),
        single(math_start, math_end)
    );
}

#[test]
fn visual_selections_reveal_overlapping_spans() {
    let text = "a `one` b [two](u) c\n# Heading\nplain";
    let buf = buffer(text);
    let doc = parse(text);

    let one_start = text.find('`').expect("one");
    let one_end = one_start + "`one`".len();
    let two_start = text.find('[').expect("two");
    let two_end = text.find(')').expect("two end") + 1;

    let sel = Selection {
        anchor: one_start + 2,
        head: two_start + 2,
        kind: SelectionKind::Visual(VisualKind::Char),
    };
    let reveal = compute_reveal(&buf, &doc, CursorState::new(sel, CaretShape::Block));
    assert_eq!(reveal.ranges(), &[one_start..one_end, two_start..two_end]);

    let line1_start = text.find("# Heading").expect("heading");
    let vline = Selection {
        anchor: line1_start + 3,
        head: line1_start + 3,
        kind: SelectionKind::Visual(VisualKind::Line),
    };
    let reveal = compute_reveal(&buf, &doc, CursorState::new(vline, CaretShape::Block));
    assert_eq!(reveal.ranges(), single(line1_start, line1_start + 2));
}

#[test]
fn heading_prefix_hides_when_inactive_and_reveals_when_active() {
    let text = "## Title\nBody";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();

    let body_offset = text.find("Body").expect("body");
    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(body_offset),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(inactive.revealed().is_empty());
    let h_line = &inactive.lines()[0];
    assert_eq!(h_line.runs[0].kind, RunKind::Hidden);
    assert_eq!(h_line.runs[0].range, 0..3);
    assert_eq!(h_line.runs[0].width, 0.0);
    assert_eq!(h_line.runs[1].kind, RunKind::Text(RunStyle::Heading(2)));
    assert_eq!(h_line.runs[1].range, 3..8);
    assert_eq!(inactive.x_of(0), 0.0);
    assert_eq!(inactive.x_of(3), 0.0);
    assert_eq!(inactive.x_of(4), shaper.char_width);

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(5),
        &shaper,
        LayoutConfig::default(),
    );
    assert_eq!(active.revealed(), single(0, 3));
    let h_line = &active.lines()[0];
    assert_eq!(h_line.runs[0].kind, RunKind::Text(RunStyle::SyntaxRevealed));
    assert_eq!(h_line.runs[0].range, 0..3);
    assert!(h_line.runs[0].width > 0.0);
    assert_eq!(active.x_of(3), 3.0 * shaper.char_width);
}

#[test]
fn display_math_and_frontmatter_collapse_when_inactive_and_expand_when_entered() {
    let text = "---\ntags: [math]\n---\n\n$$\nx^2 + y^2\n$$\n\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();

    let after = text.find("After").expect("after");
    let collapsed = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(collapsed.revealed().is_empty());

    let fm_line = &collapsed.lines()[0];
    assert!(fm_line.is_collapsed);
    assert!(matches!(
        &fm_line.runs[0].kind,
        RunKind::InlineBox(BoxKind::Frontmatter { tags, .. }) if tags == &["math".to_owned()]
    ));

    let dm_start = text.find("$$").expect("display math");
    let dm_line = collapsed.visual_line_layout_at(dm_start);
    assert!(dm_line.is_collapsed);
    assert!(matches!(
        &dm_line.runs[0].kind,
        RunKind::InlineBox(BoxKind::DisplayMath { .. })
    ));

    let inside_dm = text.find("x^2").expect("x^2");
    let expanded_dm = Layout::build(
        &buf,
        &doc,
        CursorState::bar(inside_dm),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(expanded_dm.lines()[0].is_collapsed);
    assert!(!expanded_dm.visual_line_layout_at(inside_dm).is_collapsed);
    assert_eq!(
        expanded_dm.revealed(),
        single(dm_start, text.find("\n\nAfter").expect("after gap") + 1)
    );

    let inside_fm = text.find("tags").expect("tags");
    let expanded_fm = Layout::build(
        &buf,
        &doc,
        CursorState::bar(inside_fm),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(!expanded_fm.lines()[0].is_collapsed);
    assert_eq!(expanded_fm.lines()[0].range.start, 0);
    assert_eq!(expanded_fm.lines()[0].range.end, 4);
}

#[test]
fn fenced_code_reveals_opening_and_closing_fences_when_cursor_inside() {
    let text = "```rust\nlet x = 1;\n```\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();

    let after = text.find("After").expect("after");
    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(inactive.revealed().is_empty());
    assert_eq!(inactive.lines()[0].runs[0].kind, RunKind::Hidden);
    assert_eq!(inactive.lines()[2].runs[0].kind, RunKind::Hidden);

    let body = text.find("let x").expect("body");
    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(body),
        &shaper,
        LayoutConfig::default(),
    );
    let close_start = text.rfind("```").expect("closing fence");
    assert_eq!(active.revealed(), vec![0..7, close_start..close_start + 3]);
    assert_eq!(
        active.lines()[0].runs[0].kind,
        RunKind::Text(RunStyle::SyntaxRevealed)
    );
    assert_eq!(
        active.lines()[2].runs[0].kind,
        RunKind::Text(RunStyle::SyntaxRevealed)
    );
}

#[test]
fn task_line_renders_checkbox_and_pills_when_inactive_and_raw_when_active() {
    let text = "- [ ] Ship layout @due(2026-12-05) !high #m3\nNext";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();

    let next = text.find("Next").expect("next");
    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(next),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(inactive.revealed().is_empty());
    let task_line = &inactive.lines()[0];
    assert!(
        task_line
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    let pill_count = task_line
        .runs
        .iter()
        .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
        .count();
    assert_eq!(pill_count, 3, "expected @due, !high, and #m3 pills");

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(6),
        &shaper,
        LayoutConfig::default(),
    );
    let task_line_active = &active.lines()[0];
    assert!(
        !task_line_active
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(_)))
    );
    assert!(!active.revealed().is_empty());
}

#[test]
fn revealed_range_adjacent_to_combining_mark_stays_grapheme_aligned() {
    let text = "`a`\u{301}";
    let buf = buffer(text);
    let doc = parse(text);

    let reveal = compute_reveal(&buf, &doc, CursorState::bar(1));
    assert!(!reveal.ranges().is_empty());
    for range in reveal.ranges() {
        assert!(range.start < range.end);
        assert!(buf.is_grapheme_boundary(range.start));
        assert!(buf.is_grapheme_boundary(range.end));
    }
}

#[test]
fn blockquote_heading_hides_full_prefix_when_inactive() {
    let text = "> # Title\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let after = text.find("After").expect("after");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    let line0 = &inactive.lines()[0];
    assert_eq!(line0.runs.len(), 2);
    assert_eq!(line0.runs[0].kind, RunKind::Hidden);
    assert_eq!(line0.runs[0].range, 0..4);
    assert_eq!(line0.runs[0].width, 0.0);
    assert_eq!(line0.runs[1].kind, RunKind::Text(RunStyle::Heading(1)));
    assert_eq!(line0.runs[1].range, 4..9);

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(5),
        &shaper,
        LayoutConfig::default(),
    );
    assert_eq!(active.revealed(), single(0, 4));
    assert_eq!(
        active.lines()[0].runs[0].kind,
        RunKind::Text(RunStyle::SyntaxRevealed)
    );
    assert_eq!(active.lines()[0].runs[0].range, 0..4);
}

#[test]
fn blockquote_fenced_code_hides_full_opening_and_closing_fences() {
    let text = "> ```rust\n> let x = 1;\n> ```\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let after = text.find("After").expect("after");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    assert_eq!(inactive.lines()[0].runs.len(), 1);
    assert_eq!(inactive.lines()[0].runs[0].kind, RunKind::Hidden);
    assert_eq!(inactive.lines()[0].runs[0].range, 0..9);
    assert_eq!(inactive.lines()[2].runs.len(), 1);
    assert_eq!(inactive.lines()[2].runs[0].kind, RunKind::Hidden);
}

#[test]
fn nested_blockquote_hides_and_reveals_all_quote_prefixes() {
    let text = "> > quoted\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let after = text.find("After").expect("after");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    assert_eq!(inactive.lines()[0].runs[0].kind, RunKind::Hidden);
    assert_eq!(inactive.lines()[0].runs[0].range, 0..4);
    assert_eq!(inactive.lines()[0].runs[1].range, 4..10);

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(5),
        &shaper,
        LayoutConfig::default(),
    );
    assert_eq!(active.revealed(), single(0, 4));
    assert_eq!(
        active.lines()[0].runs[0].kind,
        RunKind::Text(RunStyle::SyntaxRevealed)
    );
    assert_eq!(active.lines()[0].runs[0].range, 0..4);
}

#[test]
fn nested_inline_code_inside_link_label_preserves_both_styles() {
    let text = "[a `code`](url)\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let after = text.find("After").expect("after");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    let runs: Vec<(Range<usize>, RunKind)> = inactive.lines()[0]
        .runs
        .iter()
        .map(|r| (r.range.clone(), r.kind.clone()))
        .collect();
    assert_eq!(
        runs,
        vec![
            (0..1, RunKind::Hidden),
            (1..3, RunKind::Text(RunStyle::LinkLabel)),
            (3..4, RunKind::Hidden),
            (4..8, RunKind::Text(RunStyle::Code)),
            (8..15, RunKind::Hidden),
        ]
    );
}

#[test]
fn nested_non_task_bullet_inside_task_item_is_not_treated_as_task() {
    let text = "- [ ] parent @due(2026-12-05)\n  - child @due(2026-12-06) #tag\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let after = text.find("After").expect("after");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
    );
    assert!(
        inactive.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
    );
    assert!(
        !inactive.lines()[1]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
    );

    let child_offset = text.find("child").expect("child");
    let child_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(child_offset),
        &shaper,
        LayoutConfig::default(),
    );
    let child_marker_start = text.find("- child").expect("child marker");
    assert_eq!(
        child_active.revealed(),
        single(child_marker_start, child_marker_start + 1)
    );
}

#[test]
fn visual_block_and_non_empty_exclusive_selections_reveal_overlapping_spans() {
    let text = "aa `one` zz\nbb `two` yy";
    let buf = buffer(text);
    let doc = parse(text);

    let one_start = text.find("`one`").expect("one");
    let one_end = one_start + "`one`".len();
    let two_start = text.find("`two`").expect("two");
    let two_end = two_start + "`two`".len();

    let vblock = Selection {
        anchor: one_start + 1,
        head: two_start + 2,
        kind: SelectionKind::Visual(VisualKind::Block { to_line_end: false }),
    };
    let reveal_block = compute_reveal(&buf, &doc, CursorState::new(vblock, CaretShape::Block));
    assert_eq!(
        reveal_block.ranges(),
        &[one_start..one_end, two_start..two_end]
    );

    let exclusive = Selection {
        anchor: 0,
        head: one_start + 1,
        kind: SelectionKind::Exclusive,
    };
    let reveal_excl = compute_reveal(&buf, &doc, CursorState::new(exclusive, CaretShape::Bar));
    assert_eq!(reveal_excl.ranges(), single(one_start, one_end));
}

#[test]
fn an_email_autolink_lays_out_like_a_uri_autolink() {
    let email = "See <a@b.cd> here";
    let uri = "See <hh:b.c> here";
    let shaper = MonospaceShaper::default();
    let kinds = |text: &str, cursor: CursorState| {
        let layout = Layout::build(
            &buffer(text),
            &parse(text),
            cursor,
            &shaper,
            LayoutConfig::default(),
        );
        let runs: Vec<(RunKind, Range<usize>)> = layout.lines()[0]
            .runs
            .iter()
            .map(|run| (run.kind.clone(), run.range.clone()))
            .collect();
        (runs, layout.revealed().to_vec())
    };
    for offset in 0..=email.len() {
        for cursor in [CursorState::bar(offset), CursorState::block(offset)] {
            assert_eq!(kinds(email, cursor), kinds(uri, cursor), "{cursor:?}");
        }
    }
    let (inactive, _) = kinds(email, CursorState::bar(0));
    assert!(inactive.contains(&(RunKind::Text(RunStyle::LinkLabel), 5..11)));
    assert!(inactive.contains(&(RunKind::Hidden, 4..5)));
}

#[test]
fn emphasis_delimiters_reveal_only_for_the_span_holding_the_caret() {
    let text = "a **bold** and _it_ ***x*** z";
    let shaper = MonospaceShaper::default();
    let kinds = |cursor: CursorState| {
        let layout = Layout::build(
            &buffer(text),
            &parse(text),
            cursor,
            &shaper,
            LayoutConfig::default(),
        );
        let mut kinds = vec![None; text.len()];
        for run in &layout.lines()[0].runs {
            for byte in run.range.clone() {
                kinds[byte] = Some(run.kind.clone());
            }
        }
        let kinds: Vec<RunKind> = kinds
            .into_iter()
            .map(|kind| kind.expect("every byte lies in a run"))
            .collect();
        (kinds, layout.revealed())
    };
    let strong = 2..10;
    let emphasis = 15..19;
    let nested = 20..27;
    let delimiters = [
        (strong.clone(), vec![2, 3, 8, 9]),
        (emphasis.clone(), vec![15, 18]),
        (nested.clone(), vec![20, 21, 22, 24, 25, 26]),
    ];
    let body = RunKind::Text(RunStyle::Body);
    let shown = RunKind::Text(RunStyle::SyntaxRevealed);
    for cursor in [CursorState::bar(0), CursorState::bar(text.len())] {
        let (kinds, revealed) = kinds(cursor);
        assert!(revealed.is_empty(), "{cursor:?}: {revealed:?}");
        for (_, bytes) in &delimiters {
            for &byte in bytes {
                assert_eq!(kinds[byte], RunKind::Hidden, "{cursor:?} byte {byte}");
            }
        }
        for byte in [4, 5, 6, 7, 16, 17, 23] {
            assert_eq!(kinds[byte], body, "{cursor:?} byte {byte}");
        }
    }
    for (inside, span) in [(5, &strong), (17, &emphasis), (23, &nested)] {
        let (kinds, revealed) = kinds(CursorState::bar(inside));
        assert!(
            revealed
                .iter()
                .all(|range| span.start <= range.start && range.end <= span.end),
            "caret {inside}: {revealed:?}"
        );
        assert!(revealed.contains(span), "caret {inside}: {revealed:?}");
        for (other, bytes) in &delimiters {
            let want = if other == span {
                &shown
            } else {
                &RunKind::Hidden
            };
            for &byte in bytes {
                assert_eq!(&kinds[byte], want, "caret {inside} byte {byte}");
            }
        }
    }
}
