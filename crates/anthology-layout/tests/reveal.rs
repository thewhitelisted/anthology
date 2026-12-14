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
    );

    let quote_text = text.find("Quoted").expect("quoted");
    let quote_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(quote_text),
        &shaper,
        LayoutConfig::default(),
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
    );
    assert_eq!(inactive.x_of(task_text), task_active.x_of(task_text));

    let bullet_text = text.find("Bullet").expect("bullet");
    let bullet_active = Layout::build(
        &buf,
        &doc,
        CursorState::bar(bullet_text),
        &shaper,
        LayoutConfig::default(),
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

#[test]
fn task_pill_width_never_exceeds_raw_revealed_width() {
    let text = "- [ ] Ship @due(2026-12-05) !high #m3\nAfter";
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
    );

    for token in ["@due(2026-12-05)", "!high", "#m3"] {
        let start = text.find(token).expect("token");
        let pill_run = inactive.lines()[0]
            .runs
            .iter()
            .find(|r| r.range.start == start)
            .expect("pill run");
        let active = Layout::build(
            &buf,
            &doc,
            CursorState::bar(start + 1),
            &shaper,
            LayoutConfig::default(),
        );
        let raw_run = active.lines()[0]
            .runs
            .iter()
            .find(|r| r.range.start == start)
            .expect("raw run");
        assert!(
            pill_run.width <= raw_run.width,
            "pill {token} width {} must not exceed raw width {}",
            pill_run.width,
            raw_run.width
        );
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
        );
        let active_h = active.visual_line_layout_at(off).height;
        assert!(
            (active_h - inactive_h).abs() < 1e-3,
            "line height changed for {probe}: inactive={inactive_h}, active={active_h}"
        );
    }
}
