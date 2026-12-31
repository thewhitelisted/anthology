use std::ops::Range;

use anthology_layout::{
    BoxKind, BoxSize, CaretShape, CursorState, Emphasis, InlineBoxKind, Layout, LayoutConfig,
    LineMetrics, MonospaceShaper, RunKind, RunStyle, TextShaper, TokenClass, compute_reveal,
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

fn all_pills(_: &str) -> TokenClass {
    TokenClass::Pill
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
        all_pills,
    );
    assert!(inactive.revealed().is_empty());
    let h_line = &inactive.lines()[0];
    assert_eq!(h_line.runs[0].kind, RunKind::Hidden);
    assert_eq!(h_line.runs[0].range, 0..3);
    assert_eq!(h_line.runs[0].width, 0.0);
    assert_eq!(
        h_line.runs[1].kind,
        RunKind::Text(RunStyle::Heading(2, Emphasis::NONE))
    );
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
        all_pills,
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
        all_pills,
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
        all_pills,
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
        all_pills,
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
        all_pills,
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
        all_pills,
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
fn task_line_renders_checkbox_and_pills_when_inactive_and_reveals_scoped_spans() {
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
        all_pills,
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

    let title_off = text.find("Ship").expect("title") + 2;
    let in_title = Layout::build(
        &buf,
        &doc,
        CursorState::bar(title_off),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert!(
        in_title.revealed().is_empty(),
        "caret in task title must not unrender checkbox or task pills"
    );
    assert!(
        in_title.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    assert_eq!(
        in_title.lines()[0]
            .runs
            .iter()
            .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count(),
        3
    );

    let in_checkbox = Layout::build(
        &buf,
        &doc,
        CursorState::bar(3),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(in_checkbox.revealed(), single(0, 5));
    assert!(
        !in_checkbox.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    assert_eq!(
        in_checkbox.lines()[0]
            .runs
            .iter()
            .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count(),
        3
    );

    let due_start = text.find("@due").expect("due");
    let due_end = due_start + "@due(2026-12-05)".len();
    let in_due = Layout::build(
        &buf,
        &doc,
        CursorState::bar(due_start + 5),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(in_due.revealed(), single(due_start, due_end));
    assert!(
        in_due.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    assert_eq!(
        in_due.lines()[0]
            .runs
            .iter()
            .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count(),
        2
    );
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
        all_pills,
    );
    let line0 = &inactive.lines()[0];
    assert_eq!(line0.runs.len(), 2);
    assert_eq!(line0.runs[0].kind, RunKind::Hidden);
    assert_eq!(line0.runs[0].range, 0..4);
    assert_eq!(line0.runs[0].width, 0.0);
    assert_eq!(
        line0.runs[1].kind,
        RunKind::Text(RunStyle::Heading(1, Emphasis::NONE))
    );
    assert_eq!(line0.runs[1].range, 4..9);

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(5),
        &shaper,
        LayoutConfig::default(),
        all_pills,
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
        all_pills,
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
        all_pills,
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
        all_pills,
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
        all_pills,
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
            (1..3, RunKind::Text(RunStyle::LinkLabel(Emphasis::NONE))),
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
        all_pills,
    );
    assert!(
        inactive.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
    );
    assert!(!inactive.lines()[1].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text.starts_with("@due")
        )
    }));
    assert!(inactive.lines()[1].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text == "#tag"
        )
    }));

    let child_offset = text.find("child").expect("child");
    let child_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(child_offset),
        &shaper,
        LayoutConfig::default(),
        all_pills,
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
fn click_inside_inline_and_display_math_maps_proportionally_into_tex() {
    let text = "Start $alpha + beta$ end\n\n$$\nx^2 + y^2\na + b = c\n$$\n\nTail";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let tail = text.find("Tail").expect("tail");
    let layout = Layout::build(
        &buf,
        &doc,
        CursorState::bar(tail),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );

    let inline_line = &layout.lines()[0];
    let math_run = inline_line
        .runs
        .iter()
        .find(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::InlineMath { .. })))
        .expect("inline math box");
    let inner_start = text.find("alpha").expect("alpha");
    let inner_end = inner_start + "alpha + beta".len();

    let left_off = layout.click_offset_at_point(&buf, &doc, math_run.x + 1.0, inline_line.y + 10.0);
    let mid_off = layout.click_offset_at_point(
        &buf,
        &doc,
        math_run.x + math_run.width * 0.5,
        inline_line.y + 10.0,
    );
    let right_off = layout.click_offset_at_point(
        &buf,
        &doc,
        math_run.x + math_run.width - 1.0,
        inline_line.y + 10.0,
    );

    assert!(buf.is_grapheme_boundary(left_off));
    assert!(buf.is_grapheme_boundary(mid_off));
    assert!(buf.is_grapheme_boundary(right_off));
    assert!(left_off >= inner_start && left_off < mid_off);
    assert!(mid_off < right_off && right_off <= inner_end);

    let revealed_inline = compute_reveal(&buf, &doc, CursorState::bar(mid_off));
    assert_eq!(revealed_inline.ranges(), vec![math_run.range.clone()]);

    let dm_start = text.find("$$").expect("display math");
    let dm_line = layout.visual_line_layout_at(dm_start);
    let dm_run = &dm_line.runs[0];
    let top_row = text.find("x^2 + y^2").expect("top row");
    let bot_row = text.find("a + b = c").expect("bottom row");

    let top_mid = layout.click_offset_at_point(
        &buf,
        &doc,
        dm_run.x + dm_run.width * 0.5,
        dm_line.y + dm_line.height * 0.25,
    );
    let bot_mid = layout.click_offset_at_point(
        &buf,
        &doc,
        dm_run.x + dm_run.width * 0.5,
        dm_line.y + dm_line.height * 0.75,
    );
    assert!(buf.is_grapheme_boundary(top_mid));
    assert!(buf.is_grapheme_boundary(bot_mid));
    assert!(top_mid > top_row && top_mid < top_row + "x^2 + y^2".len());
    assert!(bot_mid > bot_row && bot_mid < bot_row + "a + b = c".len());

    let expanded = Layout::build(
        &buf,
        &doc,
        CursorState::bar(bot_mid),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert!(!expanded.visual_line_layout_at(bot_mid).is_collapsed);
}

#[test]
fn blockquote_checkbox_and_list_text_keep_stable_x_when_toggling_active() {
    let text = "> Quoted text\n- [ ] Task text\n- Bullet text\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let after = text.find("After").expect("after");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );

    let quote_text = text.find("Quoted").expect("quoted");
    let quote_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(quote_text),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(inactive.x_of(quote_text), quote_active.x_of(quote_text));
    assert_eq!(inactive.lines()[0].block_style.blockquote_depth, 1);
    assert_eq!(quote_active.lines()[0].block_style.blockquote_depth, 1);

    let task_text = text.find("Task").expect("task");
    let task_checkbox_inside = text.find("[ ]").expect("checkbox") + 1;
    let task_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(task_checkbox_inside),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(inactive.x_of(task_text), task_active.x_of(task_text));

    let bullet_text = text.find("Bullet").expect("bullet");
    let bullet_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(bullet_text),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(inactive.x_of(bullet_text), bullet_active.x_of(bullet_text));
}

#[test]
fn thematic_break_and_fenced_code_expose_block_style_metadata() {
    let text = "Intro\n\n---\n\n```rust\nlet x = 1;\n```\nAfter";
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
        all_pills,
    );
    let hr_off = text.find("---").expect("hr");
    let hr_line = inactive.visual_line_layout_at(hr_off);
    assert!(hr_line.block_style.is_thematic_break);
    assert!(hr_line.runs.iter().all(|r| r.kind == RunKind::Hidden));

    let code_off = text.find("let x").expect("code");
    let code_line = inactive.visual_line_layout_at(code_off);
    assert!(code_line.block_style.in_fenced_code);

    let active_hr = Layout::build(
        &buf,
        &doc,
        CursorState::bar(hr_off + 1),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    let active_hr_line = active_hr.visual_line_layout_at(hr_off);
    assert!(active_hr_line.block_style.is_thematic_break);
    assert!(
        active_hr_line
            .runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::SyntaxRevealed))
    );
}

#[test]
fn click_inside_task_pill_maps_proportionally_into_token_and_reveals_only_that_pill() {
    let text = "- [ ] Ship @due(2026-12-05) !high #m3\nAfter";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let after = text.find("After").expect("after");

    let layout = Layout::build(
        &buf,
        &doc,
        CursorState::bar(after),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    let task_line = &layout.lines()[0];
    let due_run = task_line
        .runs
        .iter()
        .find(|r| {
            matches!(
                &r.kind,
                RunKind::InlineBox(BoxKind::TaskPill { text }) if text.starts_with("@due")
            )
        })
        .expect("due pill");

    let left_off = layout.click_offset_at_point(&buf, &doc, due_run.x + 1.0, task_line.y + 10.0);
    let mid_off = layout.click_offset_at_point(
        &buf,
        &doc,
        due_run.x + due_run.width * 0.5,
        task_line.y + 10.0,
    );
    let right_off = layout.click_offset_at_point(
        &buf,
        &doc,
        due_run.x + due_run.width - 1.0,
        task_line.y + 10.0,
    );

    assert!(buf.is_grapheme_boundary(left_off));
    assert!(buf.is_grapheme_boundary(mid_off));
    assert!(buf.is_grapheme_boundary(right_off));
    assert!(left_off > due_run.range.start && left_off < mid_off);
    assert!(mid_off < right_off && right_off < due_run.range.end);

    let revealed = Layout::build(
        &buf,
        &doc,
        CursorState::bar(mid_off),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(revealed.revealed(), vec![due_run.range.clone()]);
    assert!(
        revealed.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    assert_eq!(
        revealed.lines()[0]
            .runs
            .iter()
            .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count(),
        2
    );
}

struct SlotShaper;

const SLOT_CHAR_W: f32 = 10.0;
const SLOT_PILL_CHAR_W: f32 = 7.0;
const SLOT_PILL_INSET: f32 = 8.0;

impl TextShaper for SlotShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match (cluster, style) {
            ("" | "\n" | "\r\n", _) => 0.0,
            (_, RunStyle::PillToken) => SLOT_PILL_CHAR_W,
            _ => SLOT_CHAR_W,
        }
    }

    fn line_metrics(&self, _style: RunStyle) -> LineMetrics {
        LineMetrics::new(20.0, 16.0, 4.0)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::TaskPill { text } => {
                BoxSize::new(slot_width(text), 20.0).with_ink_inset(SLOT_PILL_INSET)
            }
            InlineBoxKind::Checkbox { .. } => BoxSize::new(5.0 * SLOT_CHAR_W, 20.0),
            InlineBoxKind::InlineMath { tex } => {
                BoxSize::new(tex.chars().count() as f32 * SLOT_CHAR_W, 20.0)
            }
            InlineBoxKind::DisplayMath { .. }
            | InlineBoxKind::Frontmatter { .. }
            | InlineBoxKind::Image { .. } => BoxSize::new(240.0, 40.0),
        }
    }
}

fn slot_width(token: &str) -> f32 {
    token.chars().count() as f32 * SLOT_PILL_CHAR_W + 2.0 * SLOT_PILL_INSET
}

const SLOT_TEXT: &str = "- [ ] Ship @due(2026-12-05) !med @sched(2026-12-03) !high #m3 @every(1w) done\nPara #tag here and #a\nAfter";

const SLOT_TOKENS: [(usize, &str); 8] = [
    (0, "@due(2026-12-05)"),
    (0, "!med"),
    (0, "@sched(2026-12-03)"),
    (0, "!high"),
    (0, "#m3"),
    (0, "@every(1w)"),
    (1, "#tag"),
    (1, "#a"),
];

fn slot_layout(cursor: CursorState) -> Layout {
    let buf = buffer(SLOT_TEXT);
    let doc = parse(SLOT_TEXT);
    Layout::build(
        &buf,
        &doc,
        cursor,
        &SlotShaper,
        LayoutConfig::default(),
        all_pills,
    )
}

fn token_start(line: usize, token: &str) -> usize {
    let line_start = SLOT_TEXT
        .split_inclusive('\n')
        .take(line)
        .map(str::len)
        .sum::<usize>();
    line_start + SLOT_TEXT[line_start..].find(token).expect("token")
}

fn stops_from(layout: &Layout, line: usize, from: usize) -> Vec<(usize, f32)> {
    layout.lines()[line]
        .stops
        .iter()
        .filter(|s| s.offset >= from)
        .map(|s| (s.offset, s.x))
        .collect()
}

fn inactive_slot(line: usize, token: &str) -> (f32, f32) {
    let inactive = slot_layout(CursorState::bar(SLOT_TEXT.len()));
    let start = token_start(line, token);
    let run = inactive.lines()[line]
        .runs
        .iter()
        .find(|r| r.range == (start..start + token.len()))
        .expect("pill run");
    (run.x, run.width)
}

#[test]
fn inactive_pill_slot_is_its_raw_pill_font_width_plus_two_insets() {
    let inactive = slot_layout(CursorState::bar(SLOT_TEXT.len()));
    for (line, token) in SLOT_TOKENS {
        let start = token_start(line, token);
        let run = inactive.lines()[line]
            .runs
            .iter()
            .find(|r| r.range == (start..start + token.len()))
            .expect("pill run");
        assert!(
            matches!(&run.kind, RunKind::InlineBox(BoxKind::TaskPill { text }) if text == token),
            "{token} renders as a pill: {:?}",
            run.kind
        );
        assert_eq!(run.width, slot_width(token), "{token} slot width");
        assert_ne!(
            run.width,
            token.chars().count() as f32 * SLOT_CHAR_W + 2.0 * SLOT_PILL_INSET,
            "{token} slot uses the pill font, not the body font"
        );
    }
}

fn token_ranges_on(line: usize) -> Vec<Range<usize>> {
    SLOT_TOKENS
        .iter()
        .filter(|(l, _)| *l == line)
        .map(|(l, t)| {
            let start = token_start(*l, t);
            start..start + t.len()
        })
        .collect()
}

fn plain_stops(layout: &Layout, line: usize) -> Vec<(usize, f32)> {
    let tokens = token_ranges_on(line);
    layout.lines()[line]
        .stops
        .iter()
        .filter(|s| !tokens.iter().any(|t| (t.start..=t.end).contains(&s.offset)))
        .map(|s| (s.offset, s.x))
        .collect()
}

fn plain_run_xs(layout: &Layout, line: usize) -> Vec<(usize, f32)> {
    let tokens = token_ranges_on(line);
    layout.lines()[line]
        .runs
        .iter()
        .filter(|r| {
            !tokens
                .iter()
                .any(|t| t.start <= r.range.start && r.range.end <= t.end)
        })
        .map(|r| (r.range.start, r.x))
        .collect()
}

#[test]
fn revealed_token_sits_where_the_label_was_with_equal_insets_and_never_moves_later_text() {
    let inactive = slot_layout(CursorState::bar(SLOT_TEXT.len()));
    for (line, token) in SLOT_TOKENS {
        let start = token_start(line, token);
        let end = start + token.len();
        let (slot_x, slot_w) = inactive_slot(line, token);
        for cursor in [CursorState::bar(start + 1), CursorState::block(start)] {
            let active = slot_layout(cursor);
            assert!(
                active.revealed().contains(&(start..end)),
                "{token} revealed by {cursor:?}: {:?}",
                active.revealed()
            );
            let raw_run = active.lines()[line]
                .runs
                .iter()
                .find(|r| r.range.start == start)
                .expect("raw run");
            assert_eq!(raw_run.kind, RunKind::Text(RunStyle::PillToken));
            assert_eq!(raw_run.range, start..end, "{token} raw run is its own slot");
            assert_eq!(raw_run.x - slot_x, SLOT_PILL_INSET, "{token} leading inset");
            let glyph_end = raw_run.x + token.chars().count() as f32 * SLOT_PILL_CHAR_W;
            assert_eq!(
                raw_run.x + raw_run.width,
                glyph_end,
                "{token} run ends at its glyphs"
            );
            assert_eq!(
                slot_x + slot_w - glyph_end,
                SLOT_PILL_INSET,
                "{token} trailing inset"
            );
            assert_eq!(
                active.x_of(start),
                slot_x + SLOT_PILL_INSET,
                "{token} start stop"
            );
            assert_eq!(active.x_of(end), glyph_end, "{token} end stop is flush");
            assert_eq!(
                plain_stops(&active, line),
                plain_stops(&inactive, line),
                "{token}: text outside the tokens keeps its x"
            );
            assert_eq!(plain_run_xs(&active, line), plain_run_xs(&inactive, line));
            assert_eq!(active.lines()[line].width, inactive.lines()[line].width);
        }
    }
}

#[test]
fn revealing_every_pill_on_a_task_line_at_once_never_moves_later_text() {
    let inactive = slot_layout(CursorState::bar(SLOT_TEXT.len()));
    let ship = SLOT_TEXT.find("Ship").expect("ship");
    let whole_line = Selection {
        anchor: ship,
        head: ship,
        kind: SelectionKind::Visual(VisualKind::Line),
    };
    let active = slot_layout(CursorState::new(whole_line, CaretShape::Block));
    let revealed = active.revealed();
    let mut first_line_tokens = 0;
    for (line, token) in SLOT_TOKENS.iter().filter(|(l, _)| *l == 0) {
        let start = token_start(*line, token);
        let end = start + token.len();
        if !revealed.contains(&(start..end)) {
            continue;
        }
        first_line_tokens += 1;
        let (slot_x, slot_w) = inactive_slot(*line, token);
        assert_eq!(
            active.x_of(start),
            slot_x + SLOT_PILL_INSET,
            "{token} start"
        );
        assert_eq!(
            active.x_of(end),
            slot_x + slot_w - SLOT_PILL_INSET,
            "{token} end"
        );
    }
    assert_eq!(first_line_tokens, 6, "revealed: {revealed:?}");
    let after_checkbox = |v: Vec<(usize, f32)>| -> Vec<(usize, f32)> {
        v.into_iter().filter(|(o, _)| *o >= ship).collect()
    };
    assert_eq!(
        after_checkbox(plain_stops(&active, 0)),
        after_checkbox(plain_stops(&inactive, 0))
    );
    assert_eq!(
        after_checkbox(plain_run_xs(&active, 0)),
        after_checkbox(plain_run_xs(&inactive, 0))
    );
    let done = SLOT_TEXT.find("done").expect("done");
    assert_eq!(stops_from(&active, 0, done), stops_from(&inactive, 0, done));
}

#[test]
fn caret_and_clicks_inside_a_revealed_raw_token_map_to_its_bytes() {
    for (line, token) in SLOT_TOKENS {
        let start = token_start(line, token);
        let end = start + token.len();
        let (slot_x, slot_w) = inactive_slot(line, token);
        let active = slot_layout(CursorState::bar(start + 1));
        let buf = buffer(SLOT_TEXT);
        let doc = parse(SLOT_TEXT);
        let visual = &active.lines()[line];
        let x0 = slot_x + SLOT_PILL_INSET;
        let y = visual.y + visual.height * 0.5;

        let in_slot: Vec<usize> = visual
            .stops
            .iter()
            .map(|s| s.offset)
            .filter(|o| (start..=end).contains(o))
            .collect();
        assert_eq!(in_slot, (start..=end).collect::<Vec<_>>(), "{token} stops");

        for (i, offset) in (start..end).enumerate() {
            let x = x0 + i as f32 * SLOT_PILL_CHAR_W;
            assert_eq!(active.x_of(offset), x, "{token} x of byte {offset}");
            assert_eq!(active.offset_at_point(x + 1.0, y), offset);
            assert_eq!(active.click_offset_at_point(&buf, &doc, x + 1.0, y), offset);
        }
        let glyph_end = x0 + token.chars().count() as f32 * SLOT_PILL_CHAR_W;
        assert_eq!(active.x_of(end), glyph_end, "{token} end stop");
        assert_eq!(slot_x + slot_w - glyph_end, SLOT_PILL_INSET);
        assert!(
            visual
                .stops
                .iter()
                .all(|s| s.x <= glyph_end || s.x >= slot_x + slot_w),
            "{token}: no caret stop inside the trailing inset"
        );
        let selection_x = (active.x_of(start), active.x_of(end));
        assert_eq!(
            selection_x,
            (slot_x + SLOT_PILL_INSET, slot_x + slot_w - SLOT_PILL_INSET),
            "{token}: selecting the token covers just its glyphs"
        );
    }
}

#[test]
fn a_revealed_token_at_the_end_of_the_buffer_ends_its_caret_flush_with_the_glyphs() {
    let text = "Before\n- [ ] Ship #m3";
    let m3 = text.find("#m3").expect("m3");
    let buf = buffer(text);
    let doc = parse(text);
    let build = |cursor: CursorState| {
        Layout::build(
            &buf,
            &doc,
            cursor,
            &SlotShaper,
            LayoutConfig::default(),
            all_pills,
        )
    };
    let inactive = build(CursorState::bar(0));
    let pill = inactive.lines()[1]
        .runs
        .iter()
        .find(|r| r.range.start == m3)
        .expect("pill");
    assert!(matches!(
        &pill.kind,
        RunKind::InlineBox(BoxKind::TaskPill { text }) if text == "#m3"
    ));
    let slot = (pill.x, pill.width);
    for cursor in [CursorState::bar(m3 + 1), CursorState::block(m3)] {
        let active = build(cursor);
        assert_eq!(active.x_of(m3), slot.0 + SLOT_PILL_INSET);
        assert_eq!(active.x_of(text.len()), slot.0 + slot.1 - SLOT_PILL_INSET);
        assert_eq!(active.lines()[1].width, inactive.lines()[1].width);
        assert_eq!(
            active.lines()[1].stops.last().map(|s| s.offset),
            Some(text.len())
        );
    }
}

fn strike_text_layout(text: &str, cursor: usize, max_width: Option<f32>) -> Layout {
    Layout::build(
        &buffer(text),
        &parse(text),
        CursorState::bar(cursor),
        &SlotShaper,
        LayoutConfig {
            max_width,
            viewport_height: 600.0,
        },
        all_pills,
    )
}

#[test]
fn strike_is_one_span_per_visual_line_from_the_first_character_after_the_checkbox_to_the_last() {
    for marker in ["[x]", "[-]"] {
        let text = format!("- {marker} Ship !high @due(2026-12-01) #m3\nAfter");
        let ship = text.find("Ship").expect("ship");
        let m3 = text.find("#m3").expect("m3");
        let inactive = strike_text_layout(&text, text.len(), None);
        let line = &inactive.lines()[0];
        let (pill_x, pill_w) = {
            let run = line
                .runs
                .iter()
                .find(|r| r.range.start == m3)
                .expect("m3 pill");
            (run.x, run.width)
        };
        let expected = (inactive.x_of(ship), pill_x + pill_w - SLOT_PILL_INSET);
        assert_eq!(line.strike, Some(expected), "{marker} inactive");
        assert!(
            expected.0 >= 6.0 * SLOT_CHAR_W,
            "{marker} strike starts after the checkbox"
        );
        assert_eq!(inactive.lines()[1].strike, None);

        for cursor in [ship + 1, m3 + 1, 3] {
            let active = strike_text_layout(&text, cursor, None);
            assert_eq!(
                active.lines()[0].strike,
                Some(expected),
                "{marker} cursor {cursor}"
            );
        }

        let tail = format!("- {marker} Ship it   \nAfter");
        let layout = strike_text_layout(&tail, tail.len(), None);
        let it_end = tail.find("it").expect("it") + 2;
        assert_eq!(
            layout.lines()[0].strike,
            Some((
                layout.x_of(tail.find("Ship").expect("ship")),
                layout.x_of(it_end)
            ))
        );
    }

    let open = "- [ ] Ship !high #m3\nAfter";
    assert_eq!(
        strike_text_layout(open, open.len(), None).lines()[0].strike,
        None
    );
    let plain = "Plain words #m3\n";
    assert_eq!(
        strike_text_layout(plain, plain.len(), None).lines()[0].strike,
        None
    );
}

#[test]
fn a_wrapped_struck_task_gets_one_strike_span_on_each_visual_line() {
    let text = "- [x] alpha beta gamma delta epsilon zeta\nAfter";
    let layout = strike_text_layout(text, text.len(), Some(160.0));
    let task_lines: Vec<_> = layout
        .lines()
        .iter()
        .filter(|l| l.logical_line == 0)
        .collect();
    assert!(
        task_lines.len() >= 3,
        "wraps into {} lines",
        task_lines.len()
    );
    for (i, line) in task_lines.iter().enumerate() {
        let words: Vec<usize> = line
            .stops
            .iter()
            .map(|s| s.offset)
            .filter(|&o| {
                o >= 5 && o < line.range.end && !matches!(text.as_bytes()[o], b' ' | b'\n')
            })
            .collect();
        let first = *words.first().expect("a word on the line");
        let last = *words.last().expect("a word on the line");
        let first_x = line
            .stops
            .iter()
            .find(|s| s.offset == first)
            .expect("stop")
            .x;
        let last_x = line
            .stops
            .iter()
            .find(|s| s.offset == last)
            .expect("stop")
            .x;
        let (x0, x1) = line.strike.expect("struck line");
        assert_eq!(x0, first_x, "line {i} start");
        assert_eq!(x1, last_x + SLOT_CHAR_W, "line {i} end");
    }
}

#[test]
fn done_and_cancelled_task_lines_are_marked_and_lay_out_exactly_like_open_ones() {
    let open = "- [ ] Ship !high @due(2026-12-01) #m3 tail\nAfter";
    let shaper = SlotShaper;
    let layout_of = |text: &str, cursor: usize| {
        Layout::build(
            &buffer(text),
            &parse(text),
            CursorState::bar(cursor),
            &shaper,
            LayoutConfig::default(),
            all_pills,
        )
    };
    let geometry = |layout: &Layout| {
        let line = &layout.lines()[0];
        (
            line.runs
                .iter()
                .map(|r| (r.range.clone(), r.x, r.width))
                .collect::<Vec<_>>(),
            line.stops
                .iter()
                .map(|s| (s.offset, s.x))
                .collect::<Vec<_>>(),
            line.width,
        )
    };
    for (marker, done, cancelled) in [
        ("[ ]", false, false),
        ("[x]", true, false),
        ("[-]", false, true),
    ] {
        let text = open.replacen("[ ]", marker, 1);
        for cursor in [text.len(), text.find("Ship").expect("ship") + 1, 3] {
            let layout = layout_of(&text, cursor);
            let style = layout.lines()[0].block_style;
            assert_eq!(style.is_done_task, done, "{marker} done flag");
            assert_eq!(
                style.is_cancelled_task, cancelled,
                "{marker} cancelled flag"
            );
            assert!(!layout.lines()[1].block_style.is_done_task);
            assert_eq!(
                geometry(&layout),
                geometry(&layout_of(open, cursor)),
                "{marker} geometry with cursor at {cursor}"
            );
        }
    }
}

#[test]
fn setext_underline_and_standalone_thematic_break_expose_distinct_styles() {
    let text = "Setext Heading 2\n----------------\n\n----------------\nAfter";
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
        all_pills,
    );
    let setext_under_off = text.find("----------------").expect("setext underline");
    let hr_off = text.rfind("----------------").expect("standalone hr");

    let setext_line = inactive.visual_line_layout_at(setext_under_off);
    assert!(setext_line.block_style.is_heading);
    assert!(setext_line.block_style.is_setext_underline);
    assert!(!setext_line.block_style.is_thematic_break);
    assert!(setext_line.runs.iter().all(|r| r.kind == RunKind::Hidden));

    let hr_line = inactive.visual_line_layout_at(hr_off);
    assert!(hr_line.block_style.is_thematic_break);
    assert!(!hr_line.block_style.is_setext_underline);
    assert!(hr_line.runs.iter().all(|r| r.kind == RunKind::Hidden));

    let active_setext = Layout::build(
        &buf,
        &doc,
        CursorState::bar(setext_under_off + 2),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert!(
        active_setext
            .visual_line_layout_at(setext_under_off)
            .runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::SyntaxRevealed))
    );
}

#[test]
fn hashtag_renders_as_pill_in_paragraphs_bullets_and_headings_and_reveals_on_enter() {
    let text = "Note with #rust and @due(2026-12-05)\n- Bullet #ml\n## Heading #arch\nAfter";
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
        all_pills,
    );

    assert!(inactive.lines()[0].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text == "#rust"
        )
    }));
    assert!(!inactive.lines()[0].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text.starts_with("@due")
        )
    }));
    assert!(inactive.lines()[1].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text == "#ml"
        )
    }));
    assert!(inactive.lines()[2].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text == "#arch"
        )
    }));

    let rust_start = text.find("#rust").expect("#rust");
    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(rust_start + 2),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );
    assert_eq!(active.revealed(), single(rust_start, rust_start + 5));
    assert!(!active.lines()[0].runs.iter().any(|r| {
        matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::TaskPill { text }) if text == "#rust"
        )
    }));
}

#[test]
fn non_math_block_types_keep_identical_line_height_active_vs_inactive() {
    let text = "\
# H1 #tag
### H3 #tag
> Quoted line
- Bullet item
- [ ] Task item @due(2026-12-05)
---
Setext Heading
--------------
Paragraph with `code` and [link](a.md) and #tag
```rust
let x = 1;
```
Tail
";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::new(8.0, 20.0);
    let tail = text.find("Tail").expect("tail");
    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(tail),
        &shaper,
        LayoutConfig::default(),
        all_pills,
    );

    for probe in [
        "H1",
        "H3",
        "Quoted",
        "Bullet",
        "Task",
        "---",
        "--------------",
        "code",
        "link",
        "#tag",
        "let x",
    ] {
        let off = text.find(probe).expect("probe");
        let inactive_h = inactive.visual_line_layout_at(off).height;
        let active = Layout::build(
            &buf,
            &doc,
            CursorState::bar(off + 1),
            &shaper,
            LayoutConfig::default(),
            all_pills,
        );
        let active_h = active.visual_line_layout_at(off).height;
        assert!(
            (active_h - inactive_h).abs() < 1e-3,
            "line height changed for {probe}: inactive={inactive_h}, active={active_h}"
        );
    }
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
            all_pills,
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
    assert!(inactive.contains(&(RunKind::Text(RunStyle::LinkLabel(Emphasis::NONE)), 5..11)));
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
            all_pills,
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
    let styled = |emphasis| RunKind::Text(RunStyle::Body(emphasis));
    let shown = RunKind::Text(RunStyle::SyntaxRevealed);
    let content = [
        (vec![4, 5, 6, 7], styled(Emphasis::BOLD)),
        (vec![16, 17], styled(Emphasis::ITALIC)),
        (vec![23], styled(Emphasis::BOLD_ITALIC)),
        (vec![0, 1, 10, 14, 19, 27, 28], styled(Emphasis::NONE)),
    ];
    for cursor in [
        CursorState::bar(0),
        CursorState::bar(text.len()),
        CursorState::bar(5),
        CursorState::bar(17),
        CursorState::bar(23),
    ] {
        let (kinds, revealed) = kinds(cursor);
        if cursor.selection.head == 0 || cursor.selection.head == text.len() {
            assert!(revealed.is_empty(), "{cursor:?}: {revealed:?}");
            for (_, bytes) in &delimiters {
                for &byte in bytes {
                    assert_eq!(kinds[byte], RunKind::Hidden, "{cursor:?} byte {byte}");
                }
            }
        }
        for (bytes, want) in &content {
            for &byte in bytes {
                assert_eq!(&kinds[byte], want, "{cursor:?} byte {byte}");
            }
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

#[test]
fn underline_caret_reveals_inline_spans_on_opening_and_closing_delimiters_like_block_caret() {
    let text = "a *em* `code` $x$ [lnk](url) z";
    let buf = buffer(text);
    let doc = parse(text);

    for token in ["*em*", "`code`", "$x$", "[lnk](url)"] {
        let start = text.find(token).expect("token start");
        let end = start + token.len();
        let closing = end - 1;

        let bar_open = compute_reveal(&buf, &doc, CursorState::bar(start));
        assert!(
            !bar_open.ranges().contains(&(start..end)),
            "bar caret on opening delimiter of {token} must not reveal"
        );

        for offset in [start, closing] {
            let block = compute_reveal(&buf, &doc, CursorState::block(offset));
            let underline = compute_reveal(&buf, &doc, CursorState::underline(offset));
            assert_eq!(
                underline.ranges(),
                block.ranges(),
                "underline caret at {offset} on {token} must match block caret"
            );
            assert!(
                underline.ranges().contains(&(start..end)),
                "underline caret at {offset} on {token} must reveal {start}..{end}"
            );
        }

        let underline_after = compute_reveal(&buf, &doc, CursorState::underline(end));
        assert!(
            !underline_after.ranges().contains(&(start..end)),
            "underline caret past closing delimiter of {token} must not reveal"
        );
    }
}

#[test]
fn blockquote_prefix_hiding_does_not_swallow_continuation_gt() {
    let text = "> - *a\n>       > b*\n\noutside";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let outside = text.find("outside").expect("outside");
    let line1_start = text.find(">       > b*").expect("line 1");
    let inner_gt = line1_start + ">       ".len();
    assert_eq!(&text[inner_gt..inner_gt + 1], ">");

    let inactive = Layout::build(
        &buf,
        &doc,
        CursorState::bar(outside),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    let line1 = inactive.visual_line_layout_at(line1_start);
    let outer_run = line1
        .runs
        .iter()
        .find(|r| r.range.start <= line1_start && line1_start < r.range.end)
        .expect("outer > run");
    assert_eq!(outer_run.kind, RunKind::Hidden);
    let inner_run = line1
        .runs
        .iter()
        .find(|r| r.range.start <= inner_gt && inner_gt < r.range.end)
        .expect("inner > run");
    assert!(
        matches!(inner_run.kind, RunKind::Text(_)),
        "continuation '>' must not be hidden, got {:?}",
        inner_run.kind
    );

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(inner_gt),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    let active_line1 = active.visual_line_layout_at(line1_start);
    let active_inner_run = active_line1
        .runs
        .iter()
        .find(|r| r.range.start <= inner_gt && inner_gt < r.range.end)
        .expect("active inner > run");
    assert_ne!(
        active_inner_run.kind,
        RunKind::Text(RunStyle::SyntaxRevealed),
        "continuation '>' must not be styled as revealed quote prefix"
    );

    let plain_quote = "> - a\n>       > b\n\noutside";
    let plain_buf = buffer(plain_quote);
    let plain_doc = parse(plain_quote);
    let plain_line1 = plain_quote.find(">       > b").expect("plain line 1");
    let plain_inner_gt = plain_line1 + ">       ".len();
    let plain_active = Layout::build(
        &plain_buf,
        &plain_doc,
        CursorState::bar(plain_inner_gt),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    assert_eq!(plain_active.revealed(), vec![plain_line1..plain_line1 + 2]);

    let nested = "> > inner\n\noutside";
    let nested_buf = buffer(nested);
    let nested_doc = parse(nested);
    let nested_inactive = Layout::build(
        &nested_buf,
        &nested_doc,
        CursorState::bar(nested.len()),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    let nested_line = nested_inactive.visual_line_layout_at(0);
    let hidden_end = nested_line
        .runs
        .iter()
        .find(|r| r.kind == RunKind::Hidden)
        .map(|r| r.range.end);
    assert_eq!(hidden_end, Some(4));
}

#[test]
fn transient_empty_nested_list_item_suppresses_setext_heading_while_caret_on_line() {
    let text = "- a\n  - ";
    let buf = buffer(text);
    let doc = parse(text);
    let shaper = MonospaceShaper::default();
    let dash_off = text.rfind('-').expect("nested dash");

    let active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(text.len()),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    let line0 = active.visual_line_layout_at(0);
    let line1 = active.visual_line_layout_at(dash_off);
    assert!(!line0.block_style.is_heading);
    assert!(!line1.block_style.is_heading);
    assert!(!line1.block_style.is_setext_underline);
    let a_off = text.find('a').expect("a");
    let a_run = line0
        .runs
        .iter()
        .find(|r| r.range.start <= a_off && a_off < r.range.end)
        .expect("a run");
    assert_eq!(a_run.kind, RunKind::Text(RunStyle::BODY));
    let dash_run = line1
        .runs
        .iter()
        .find(|r| r.range.start <= dash_off && dash_off < r.range.end)
        .expect("dash run");
    assert_eq!(dash_run.kind, RunKind::Text(RunStyle::SyntaxRevealed));

    let away = Layout::build(
        &buf,
        &doc,
        CursorState::bar(a_off),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    assert!(away.visual_line_layout_at(0).block_style.is_heading);
    assert!(
        away.visual_line_layout_at(dash_off)
            .block_style
            .is_setext_underline
    );

    let real_setext = "- a\n  ---";
    let real_buf = buffer(real_setext);
    let real_doc = parse(real_setext);
    let real_active = Layout::build(
        &real_buf,
        &real_doc,
        CursorState::bar(real_setext.len()),
        &shaper,
        LayoutConfig::default(),
        |_| TokenClass::Plain,
    );
    assert!(real_active.visual_line_layout_at(0).block_style.is_heading);
    assert!(
        real_active
            .visual_line_layout_at(real_setext.len() - 1)
            .block_style
            .is_setext_underline
    );
}
