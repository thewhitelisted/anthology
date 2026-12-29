use std::ops::Range;

use anthology_app::pill::{PillState, pill_label, pill_state, token_class};
use anthology_app::shaper::pill_box_size;
use anthology_app::{EditorState, EditorTheme, TaskTone, VimLayoutAdapter};
use anthology_layout::{
    BoxKind, BoxSize, CursorState, Emphasis, InlineBoxKind, Layout, LayoutConfig, LineMetrics,
    RunKind, RunStyle, TextShaper,
};
use anthology_parse::parse;
use anthology_text::{Loaded, TextBuffer};
use anthology_vim::check_layout;
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 14);
const BODY_W: f32 = 10.0;
const PILL_W: f32 = 7.0;

struct FormattingShaper;

impl TextShaper for FormattingShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match (cluster, style) {
            ("" | "\n" | "\r\n", _) => 0.0,
            (_, RunStyle::PillToken | RunStyle::InvalidToken) => PILL_W,
            _ => BODY_W,
        }
    }

    fn line_metrics(&self, _style: RunStyle) -> LineMetrics {
        LineMetrics::new(20.0, 16.0, 4.0)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::TaskPill { text } => {
                pill_box_size(text, TODAY, |label| label.chars().count() as f32 * PILL_W)
            }
            InlineBoxKind::Checkbox { .. } => BoxSize::new(5.0 * BODY_W, 20.0),
            _ => BoxSize::new(100.0, 20.0),
        }
    }
}

const INVALID: [&str; 19] = [
    "@due(2026-02-30)",
    "@due(2026-12-5)",
    "@due()",
    "@sched(fri)",
    "@sched(2026-13-01)",
    "@sched(dec 5)",
    "@every(0w)",
    "@every(02w)",
    "@every(1x)",
    "@every(1w1d)",
    "@every(w)",
    "@every(2)",
    "@every(-1w)",
    "@every()",
    "@after(1x)",
    "@after(99999999999999999999d)",
    "@done(2026-02-30)",
    "@done(today)",
    "@done()",
];

fn find(text: &str, needle: &str) -> usize {
    text.find(needle)
        .unwrap_or_else(|| panic!("{needle:?} is in {text:?}"))
}

fn layout_with(text: &str, set: impl FnOnce(&mut EditorState), width: Option<f32>) -> Layout {
    let mut editor = EditorState::from_text(text);
    set(&mut editor);
    let config = LayoutConfig {
        max_width: width,
        ..LayoutConfig::default()
    };
    editor
        .build_layout(&FormattingShaper, config)
        .expect("layout")
}

fn layout_at(text: &str, caret: usize) -> Layout {
    layout_with(text, |editor| editor.set_caret(caret), None)
}

fn runs_over(layout: &Layout, range: &Range<usize>) -> Vec<RunKind> {
    layout
        .lines()
        .iter()
        .flat_map(|line| line.runs.iter())
        .filter(|run| run.range.start < range.end && run.range.end > range.start)
        .map(|run| run.kind.clone())
        .collect()
}

fn covering_run(layout: &Layout, range: &Range<usize>) -> Option<RunKind> {
    layout
        .lines()
        .iter()
        .flat_map(|line| line.runs.iter())
        .find(|run| run.range == *range)
        .map(|run| run.kind.clone())
}

fn has_invalid(layout: &Layout) -> bool {
    layout
        .lines()
        .iter()
        .flat_map(|line| line.runs.iter())
        .any(|run| run.kind == RunKind::Text(RunStyle::InvalidToken))
}

fn has_pill(layout: &Layout) -> bool {
    layout
        .lines()
        .iter()
        .flat_map(|line| line.runs.iter())
        .any(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
}

#[test]
fn every_invalid_form_is_raw_danger_text_over_exactly_its_glyphs_never_a_pill() {
    for token in INVALID {
        let text = format!("- [ ] fix {token} tail\nnext\n");
        let start = find(&text, token);
        let range = start..start + token.len();
        let layout = layout_at(&text, text.len());
        assert_eq!(
            covering_run(&layout, &range),
            Some(RunKind::Text(RunStyle::InvalidToken)),
            "{token}"
        );
        assert_eq!(
            runs_over(&layout, &range),
            [RunKind::Text(RunStyle::InvalidToken)],
            "{token}"
        );
        assert!(!has_pill(&layout), "{token}");
        assert_eq!(
            layout.x_of(range.end) - layout.x_of(range.start),
            token.chars().count() as f32 * PILL_W,
            "{token} keeps its raw width"
        );
        assert_eq!(
            covering_run(&layout, &(range.end..range.end + 5)),
            Some(RunKind::Text(RunStyle::BODY)),
            "{token}: the text after it is plain"
        );
    }
}

#[test]
fn invalid_tokens_stay_flagged_with_the_caret_on_the_line_inside_or_selecting_them() {
    for token in INVALID {
        let text = format!("- [ ] fix {token} tail\nnext\n");
        let start = find(&text, token);
        let range = start..start + token.len();
        let next = find(&text, "next");
        let end = start + token.len();
        let selections = [
            (next, next),
            (0, 0),
            (7, 7),
            (start, start),
            (start + 1, start + 1),
            (end - 1, end - 1),
            (end, end),
            (start, end),
            (end, start + 1),
            (0, next + 2),
        ];
        for (anchor, head) in selections {
            let set = |e: &mut EditorState| {
                if anchor == head {
                    e.set_caret(head);
                } else {
                    e.set_selection(anchor, head);
                }
            };
            let layout = layout_with(&text, set, None);
            assert_eq!(
                runs_over(&layout, &range),
                [RunKind::Text(RunStyle::InvalidToken)],
                "{token} selection {anchor}..{head}"
            );
        }
    }
}

#[test]
fn half_typed_tokens_are_never_flagged() {
    for partial in [
        "@",
        "@d",
        "@due",
        "@due(",
        "@due(2026",
        "@due(2026-02-30",
        "@every(0",
        "@done(x",
    ] {
        let text = format!("- [ ] fix {partial}");
        for caret in [text.len(), 0] {
            let layout = layout_at(&text, caret);
            assert!(!has_invalid(&layout), "{partial:?} caret {caret}");
            assert!(!has_pill(&layout), "{partial:?} caret {caret}");
        }
        let split = format!("- [ ] fix {partial}\n)\n");
        assert!(!has_invalid(&layout_at(&split, 0)), "{partial:?} split");
    }
}

#[test]
fn unknown_names_are_plain_body_text_wherever_the_caret_is() {
    for token in [
        "@foo(x)",
        "@foo()",
        "@schedule(2026-12-03)",
        "@x(2026-02-30)",
    ] {
        let text = format!("- [ ] fix {token} tail\nnext\n");
        let start = find(&text, token);
        for caret in [text.len(), 0, start + 1] {
            let layout = layout_at(&text, caret);
            assert!(!has_invalid(&layout), "{token} caret {caret}");
            assert!(!has_pill(&layout), "{token} caret {caret}");
            assert_eq!(
                runs_over(&layout, &(start..start + token.len())),
                [RunKind::Text(RunStyle::BODY)],
                "{token} caret {caret}"
            );
        }
    }
}

#[test]
fn tokens_outside_task_items_are_prose_even_when_invalid() {
    for text in [
        "Plain @due(2026-02-30) text\n",
        "- bullet @every(0w)\n",
        "> quote @done(x)\n",
    ] {
        let layout = layout_at(text, text.len());
        assert!(!has_invalid(&layout), "{text:?}");
        assert!(!has_pill(&layout), "{text:?}");
    }
}

#[test]
fn a_valid_done_token_is_a_quiet_check_pill_that_reveals_per_token() {
    let text =
        "- [x] shipped @done(2026-12-14) @done(2026-12-01) @done(2027-12-14) @due(2026-12-20)\n";
    for (token, label) in [
        ("@done(2026-12-14)", "✓ Today"),
        ("@done(2026-12-01)", "✓ Tue Dec 1"),
        ("@done(2027-12-14)", "✓ Tue Dec 14, 2027"),
    ] {
        let start = find(text, token);
        let range = start..start + token.len();
        let rest = layout_at(text, text.len());
        assert_eq!(
            covering_run(&rest, &range),
            Some(RunKind::InlineBox(BoxKind::TaskPill {
                text: token.to_owned()
            })),
            "{token}"
        );
        assert_eq!(pill_label(token, TODAY).text, label);
        assert_eq!(pill_label(token, TODAY).icon, None);
        for tone in [TaskTone::Active, TaskTone::Done, TaskTone::Cancelled] {
            assert_eq!(pill_state(token, TODAY, tone), PillState::Done, "{token}");
        }
        let inside = layout_at(text, start + 1);
        assert_eq!(inside.revealed(), vec![range.clone()], "{token}");
        assert_eq!(
            covering_run(&inside, &range),
            Some(RunKind::Text(RunStyle::PillToken)),
            "{token}"
        );
        let pills_left = inside
            .lines()
            .iter()
            .flat_map(|line| line.runs.iter())
            .filter(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count();
        assert_eq!(pills_left, 3, "{token}: the other tokens stay pills");
    }
}

#[test]
fn an_invalid_done_token_gets_the_danger_treatment_on_its_done_line() {
    let text = "- [x] shipped @done(2026-02-30) @done(2026-12-01)\n";
    let start = find(text, "@done(2026-02-30)");
    let layout = layout_at(text, text.len());
    assert_eq!(
        covering_run(&layout, &(start..start + 17)),
        Some(RunKind::Text(RunStyle::InvalidToken))
    );
    let theme = EditorTheme::default();
    assert_eq!(
        theme.text_color(RunStyle::InvalidToken, TaskTone::Done),
        theme.danger
    );
}

#[test]
fn the_done_line_strike_runs_unbroken_across_an_invalid_token() {
    for (text, width) in [
        ("- [x] fixed @due(2026-02-30) tail\n", None),
        ("- [x] fixed @every(0w)\n", None),
        ("- [-] gone @done(x) @due(2026-12-20) end\n", None),
        (
            "- [x] a long done line wraps @due(2026-02-30) and keeps going @every(0w) past the edge\n",
            Some(220.0),
        ),
    ] {
        let layout = layout_with(text, |e| e.set_caret(text.len()), width);
        let text_start = find(text, "] ") + 2;
        for line in layout.lines() {
            let inked: Vec<_> = line
                .runs
                .iter()
                .filter(|run| run.range.start >= text_start && run.width > 0.0)
                .collect();
            if inked.is_empty() {
                continue;
            }
            let (x0, x1) = line
                .strike
                .expect("every visual line of task text is struck");
            for run in line
                .runs
                .iter()
                .filter(|run| run.kind == RunKind::Text(RunStyle::InvalidToken))
            {
                assert!(
                    x0 <= run.x && run.x + run.width <= x1,
                    "{text:?}: the strike spans the invalid token {:?}",
                    run.range
                );
            }
            let ink_start = (line.range.start.max(text_start)..line.range.end)
                .find(|&at| text.as_bytes()[at] != b' ')
                .expect("the line has ink");
            assert_eq!(x0, layout.x_of(ink_start), "{text:?} {:?}", line.range);
        }
        let last = text.trim_end().len();
        let line = layout.visual_line_layout_at(last);
        if matches!(line.runs.last().map(|r| &r.kind), Some(RunKind::Text(_))) {
            assert_eq!(
                line.strike.expect("struck").1,
                layout.x_of(last),
                "{text:?}"
            );
        }
    }
}

#[test]
fn every_grapheme_of_an_invalid_or_unknown_token_is_a_caret_stop_and_clicks_land_on_it() {
    let text = "- [ ] fix @due(2026-02-30) @foo(x) tail\n";
    let mut editor = EditorState::from_text(text);
    editor.set_caret(text.len());
    let layout = editor
        .build_layout(&FormattingShaper, LayoutConfig::default())
        .expect("layout");
    let line_y = layout.lines()[0].y + 10.0;
    for (token, step) in [("@due(2026-02-30)", PILL_W), ("@foo(x)", BODY_W)] {
        let start = find(text, token);
        for i in 0..=token.len() {
            assert_eq!(
                layout.x_of(start + i) - layout.x_of(start),
                i as f32 * step,
                "{token} stop {i}"
            );
        }
        for i in 0..token.len() {
            let x = layout.x_of(start + i) + step * 0.25;
            assert_eq!(
                editor.hit_test_point(&layout, x, line_y),
                start + i,
                "{token} click {i}"
            );
        }
    }
}

#[test]
fn check_layout_holds_with_invalid_unknown_and_done_tokens_at_every_caret_and_width() {
    let text = "- [ ] Draft @due(2026-02-30) @sched(fri) @foo(x) @every(0w) !high #ml\n- [x] done @done(2026-12-13) @done(2026-02-30) @after(1x)\n- [-] gone @sched(2027-01-02) @every(02w) @due(\nprose @due(2026-02-30) after\n";
    let buf = match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buf) => buf,
        Loaded::ReadOnly(_) => panic!("fixture is UTF-8"),
    };
    let doc = parse(&buf.text());
    let mut stops = vec![0];
    let mut at = 0;
    while let Some(next) = buf.next_grapheme_boundary(at).expect("boundary") {
        stops.push(next);
        at = next;
    }
    for max_width in [None, Some(150.0), Some(320.0)] {
        let config = LayoutConfig {
            max_width,
            ..LayoutConfig::default()
        };
        for &caret in &stops {
            for cursor in [CursorState::bar(caret), CursorState::block(caret)] {
                let layout =
                    Layout::build(&buf, &doc, cursor, &FormattingShaper, config, token_class);
                assert_eq!(
                    check_layout(&VimLayoutAdapter::new(&layout), &buf, &doc),
                    Ok(()),
                    "{cursor:?} width {max_width:?}"
                );
            }
        }
    }
}

#[test]
fn invalid_tokens_paint_in_danger_with_a_wavy_danger_underline_on_every_line_tone() {
    let theme = EditorTheme::default();
    for tone in [TaskTone::Active, TaskTone::Done, TaskTone::Cancelled] {
        assert_eq!(theme.text_color(RunStyle::InvalidToken, tone), theme.danger);
        let underline = theme
            .text_underline(RunStyle::InvalidToken, tone)
            .expect("underlined");
        assert_eq!((underline.color, underline.wavy), (theme.danger, true));
        let link = theme
            .text_underline(RunStyle::LinkLabel(Emphasis::NONE), tone)
            .expect("links stay underlined");
        assert!(!link.wavy);
        for plain in [
            RunStyle::BODY,
            RunStyle::PillToken,
            RunStyle::SyntaxRevealed,
        ] {
            assert_eq!(theme.text_underline(plain, tone), None, "{plain:?}");
        }
    }
    assert_eq!(
        theme.text_color(RunStyle::BODY, TaskTone::Done),
        theme.text_secondary
    );
    assert_eq!(
        theme.font_for_style(RunStyle::InvalidToken),
        theme.font_for_style(RunStyle::PillToken)
    );
    assert_eq!(
        theme.font_size_for_style(RunStyle::InvalidToken),
        theme.font_size_for_style(RunStyle::PillToken)
    );
}

#[test]
fn the_done_pill_has_no_outline_or_fill_and_muted_text() {
    let theme = EditorTheme::default();
    let none = gpui::Hsla::transparent_black();
    let look = theme.pill_look(PillState::Done);
    assert_eq!(
        (look.fill, look.border, look.text, look.dashed),
        (none, none, theme.text_muted, false)
    );
}
