use anthology_app::pill::{PillState, pill_label, pill_state, token_class};
use anthology_app::shaper::{
    PILL_MARGIN_X, PILL_PADDING_X, pill_box_size, pill_box_width, pill_footprint_width,
    pill_geometry, pill_label_width,
};
use anthology_app::{EditorState, EditorTheme, TaskTone, VimLayoutAdapter};
use anthology_layout::{
    BoxKind, BoxSize, CursorState, InlineBoxKind, InlineRun, Layout, LayoutConfig, LineMetrics,
    RunKind, RunStyle, TextShaper,
};
use anthology_parse::parse;
use anthology_text::{Loaded, TextBuffer};
use anthology_vim::check_layout;
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 13);
const BODY_W: f32 = 10.0;
const PILL_W: f32 = 7.0;

struct FormattingShaper {
    today: Date,
    label_char_w: f32,
}

impl TextShaper for FormattingShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match (cluster, style) {
            ("" | "\n" | "\r\n", _) => 0.0,
            (_, RunStyle::PillToken) => PILL_W,
            _ => BODY_W,
        }
    }

    fn line_metrics(&self, _style: RunStyle) -> LineMetrics {
        LineMetrics::new(20.0, 16.0, 4.0)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        let width = match kind {
            InlineBoxKind::TaskPill { text } => {
                return pill_box_size(text, self.today, |label| {
                    label.chars().count() as f32 * self.label_char_w
                });
            }
            InlineBoxKind::Checkbox { .. } => 5.0 * BODY_W,
            _ => 100.0,
        };
        BoxSize::new(width, 20.0)
    }
}

fn label_w(text: &str) -> f32 {
    text.chars().count() as f32 * PILL_W
}

fn shaper() -> FormattingShaper {
    FormattingShaper {
        today: TODAY,
        label_char_w: PILL_W,
    }
}

fn pills(layout: &Layout, line: usize) -> Vec<(String, InlineRun)> {
    layout.lines()[line]
        .runs
        .iter()
        .filter_map(|run| match &run.kind {
            RunKind::InlineBox(BoxKind::TaskPill { text }) => Some((text.clone(), run.clone())),
            _ => None,
        })
        .collect()
}

fn layout_at(text: &str, caret: usize, shaper: &FormattingShaper) -> Layout {
    let mut editor = EditorState::from_text(text);
    editor.set_caret(caret);
    editor
        .build_layout(shaper, LayoutConfig::default())
        .expect("layout")
}

const LINE: &str = "- [ ] x @sched(2026-12-13) @due(2026-12-14) @due(2026-12-05) @sched(2027-12-05) @every(2w) @after(1w) !high !med !low #a @done(2026-12-01) tail\nAfter\n";

const TOKENS: [&str; 11] = [
    "@sched(2026-12-13)",
    "@due(2026-12-14)",
    "@due(2026-12-05)",
    "@sched(2027-12-05)",
    "@every(2w)",
    "@after(1w)",
    "!high",
    "!med",
    "!low",
    "#a",
    "@done(2026-12-01)",
];

#[test]
fn every_pill_slot_is_its_formatted_label_plus_uniform_padding_and_margins() {
    let layout = layout_at(LINE, LINE.len(), &shaper());
    let found = pills(&layout, 0);
    let names: Vec<&str> = found.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, TOKENS);
    let expected_label_widths = [
        9.0 + 4.0 + 5.0 * PILL_W,
        9.0 + 4.0 + 12.0 * PILL_W,
        9.0 + 4.0 + 13.0 * PILL_W,
        9.0 + 4.0 + 15.0 * PILL_W,
        9.0 + 4.0 + 8.0 * PILL_W,
        9.0 + 4.0 + 8.0 * PILL_W,
        6.0 * PILL_W,
        3.0 * PILL_W,
        3.0 * PILL_W,
        2.0 * PILL_W,
        11.0 * PILL_W,
    ];
    for ((name, run), expected) in found.iter().zip(expected_label_widths) {
        let label = pill_label(name, TODAY);
        assert_eq!(
            pill_label_width(&label, label_w(&label.text)),
            expected,
            "{name}"
        );
        assert_eq!(run.width, pill_footprint_width(expected), "{name} slot");
        let g = pill_geometry(run.x, run.width);
        assert_eq!(g.label_x - g.box_x, PILL_PADDING_X, "{name} left padding");
        assert_eq!(
            g.box_x + g.box_w - (g.label_x + expected),
            PILL_PADDING_X,
            "{name} right padding"
        );
    }
    for pair in found.windows(2) {
        let (left, right) = (&pair[0].1, &pair[1].1);
        let gap = pill_geometry(right.x, right.width).box_x
            - (pill_geometry(left.x, left.width).box_x + pill_geometry(left.x, left.width).box_w);
        assert_eq!(gap, 2.0 * PILL_MARGIN_X + BODY_W, "{} gap", pair[1].0);
    }
}

#[test]
fn dated_pills_are_narrower_than_their_raw_tokens() {
    for token in [
        "@sched(2026-12-13)",
        "@sched(2026-12-14)",
        "@sched(2026-12-05)",
        "@due(2026-12-13)",
    ] {
        let slot = pill_box_width(token, TODAY, label_w);
        assert!(slot < label_w(token), "{token}: {slot}");
    }
}

#[test]
fn revealing_a_token_moves_later_text_by_its_overflow_and_nothing_else() {
    let shaper = shaper();
    let inactive = layout_at(LINE, LINE.len(), &shaper);
    let tail = LINE.find(" tail").expect("tail");
    let after = LINE.find("After").expect("after");
    for (name, run) in pills(&inactive, 0) {
        let caret = run.range.start + 1;
        let active = layout_at(LINE, caret, &shaper);
        assert_eq!(active.revealed(), vec![run.range.clone()], "{name}");
        let raw = label_w(&name);
        let overflow = (raw - run.width).max(0.0);
        assert_eq!(
            active.x_of(tail + 1) - inactive.x_of(tail + 1),
            overflow,
            "{name} shifts later text by its overflow"
        );
        assert_eq!(
            active.x_of(run.range.start),
            inactive
                .x_of(run.range.start)
                .max(run.x + (run.width - raw) * 0.5),
            "{name} raw text start"
        );
        let before = run.range.start - 1;
        assert_eq!(
            active.x_of(before),
            inactive.x_of(before),
            "{name} earlier text"
        );
        assert_eq!(
            active.x_of(after),
            inactive.x_of(after),
            "{name} next line x"
        );
        assert_eq!(
            active.visual_line_layout_at(after).y,
            inactive.visual_line_layout_at(after).y,
            "{name} next line y"
        );
        for (other, other_run) in pills(&active, 0) {
            let was = pills(&inactive, 0)
                .into_iter()
                .find(|(n, _)| *n == other)
                .expect("same pill");
            assert_eq!(other_run.width, was.1.width, "{other} keeps its width");
        }
    }
}

#[test]
fn local_midnight_rollover_relabels_and_recolours_dated_pills() {
    let text = "- [ ] x @due(2026-12-13) @sched(2026-12-14) tail\n";
    let before = layout_at(text, text.len(), &shaper());
    let next_day = TODAY.tomorrow().expect("tomorrow");
    let after = layout_at(
        text,
        text.len(),
        &FormattingShaper {
            today: next_day,
            label_char_w: PILL_W,
        },
    );
    let widths = |layout: &Layout| -> Vec<f32> {
        pills(layout, 0).iter().map(|(_, run)| run.width).collect()
    };
    assert_eq!(
        widths(&before),
        [
            pill_footprint_width(13.0 + 9.0 * PILL_W),
            pill_footprint_width(13.0 + 8.0 * PILL_W)
        ]
    );
    assert_eq!(
        widths(&after),
        [
            pill_footprint_width(13.0 + 14.0 * PILL_W),
            pill_footprint_width(13.0 + 5.0 * PILL_W)
        ]
    );
    assert_eq!(
        pill_label("@due(2026-12-13)", next_day).text,
        "Due Sun Dec 13"
    );
    assert_eq!(pill_label("@sched(2026-12-14)", next_day).text, "Today");
    assert_eq!(
        pill_state("@due(2026-12-13)", TODAY, TaskTone::Active),
        PillState::Today
    );
    assert_eq!(
        pill_state("@due(2026-12-13)", next_day, TaskTone::Active),
        PillState::Overdue
    );
    assert_eq!(
        pill_state("@sched(2026-12-14)", next_day, TaskTone::Active),
        PillState::Today
    );
}

#[test]
fn clicking_a_formatted_pill_reveals_that_token_only() {
    let shaper = shaper();
    let inactive = layout_at(LINE, LINE.len(), &shaper);
    let mut editor = EditorState::from_text(LINE);
    editor.set_caret(LINE.len());
    let line_y = inactive.lines()[0].y + 10.0;
    for (name, run) in pills(&inactive, 0) {
        for fraction in [0.05, 0.5, 0.95] {
            let clicked = editor.hit_test_point(&inactive, run.x + run.width * fraction, line_y);
            assert!(
                clicked > run.range.start && clicked < run.range.end,
                "{name} at {fraction}: {clicked}"
            );
            let revealed = layout_at(LINE, clicked, &shaper);
            assert_eq!(revealed.revealed(), vec![run.range.clone()], "{name}");
        }
        assert_eq!(inactive.x_of(run.range.start), run.x, "{name} start stop");
        assert_eq!(
            inactive.x_of(run.range.end),
            run.x + run.width,
            "{name} end stop"
        );
    }
}

#[test]
fn check_layout_holds_with_formatted_pills_at_every_caret_stop_and_wrap_width() {
    let shaper = shaper();
    let text = "- [ ] Draft spec @sched(2026-12-13) @due(2026-12-01) @every(1w) !high #ml\n- [x] done @due(2026-12-01) !low #home\n- [-] gone @sched(2027-01-02) !med\nprose #tag after\n";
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
    for max_width in [None, Some(180.0), Some(400.0)] {
        let config = LayoutConfig {
            max_width,
            ..LayoutConfig::default()
        };
        for &caret in &stops {
            for cursor in [CursorState::bar(caret), CursorState::block(caret)] {
                let layout = Layout::build(&buf, &doc, cursor, &shaper, config, token_class);
                let adapter = VimLayoutAdapter::new(&layout);
                assert_eq!(
                    check_layout(&adapter, &buf, &doc),
                    Ok(()),
                    "{cursor:?} width {max_width:?}"
                );
            }
        }
    }
}

#[test]
fn struck_lines_strike_across_formatted_pills_without_overrunning_them() {
    let text = "- [x] done @sched(2026-12-05)\n";
    let token = "@sched(2026-12-05)";
    let raw_w = token.chars().count() as f32 * PILL_W;
    let narrow = shaper();
    let wide = FormattingShaper {
        today: TODAY,
        label_char_w: 4.0 * PILL_W,
    };
    for (name, shaper, label_wider) in [("raw wider", &narrow, false), ("label wider", &wide, true)]
    {
        let layout = layout_at(text, text.len(), shaper);
        let line = &layout.lines()[0];
        let (_, pill) = pills(&layout, 0).pop().expect("pill");
        let label = pill_label(token, TODAY);
        let label_text_w = label.text.chars().count() as f32 * shaper.label_char_w;
        let visible_w = pill_label_width(&label, label_text_w) + 2.0 * PILL_PADDING_X;
        assert_eq!(label_wider, visible_w > raw_w, "{name}");
        let (x0, x1) = line.strike.expect("struck");
        assert_eq!(x0, layout.x_of(text.find("done").expect("done")), "{name}");
        let g = pill_geometry(pill.x, pill.width);
        assert_eq!(
            x1,
            g.box_x + g.box_w,
            "{name} ends at the pill's visible edge"
        );
        assert_eq!(x1, pill.x + PILL_MARGIN_X + visible_w, "{name}");
        assert_eq!(x1, pill.x + pill.width - PILL_MARGIN_X, "{name}");
    }
}

fn token_colour(tokens: &serde_json::Value, name: &str) -> gpui::Hsla {
    let value = tokens["color"][name]["light"]
        .as_str()
        .unwrap_or_else(|| panic!("token {name}"));
    if let Some(hex) = value.strip_prefix('#') {
        return gpui::rgb(u32::from_str_radix(hex, 16).expect("hex")).into();
    }
    let inner = value
        .strip_prefix("rgba(")
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or_else(|| panic!("colour {value}"));
    let parts: Vec<&str> = inner.split(',').collect();
    let channel = |i: usize| -> u32 { parts[i].trim().parse().expect("channel") };
    let alpha: f32 = parts[3].trim().parse().expect("alpha");
    let packed = (channel(0) << 24)
        | (channel(1) << 16)
        | (channel(2) << 8)
        | (alpha * 255.0).round() as u32;
    gpui::rgba(packed).into()
}

#[test]
fn pill_colours_come_from_tokens_json() {
    let tokens: serde_json::Value =
        serde_json::from_str(include_str!("../tokens.json")).expect("tokens.json");
    let theme = EditorTheme::default();
    for (name, colour) in [
        ("pill-border", theme.pill_border),
        ("pill-text", theme.pill_text),
        ("tag-bg", theme.tag_bg),
        ("danger", theme.danger),
        ("danger-soft", theme.danger_soft),
        ("danger-line", theme.danger_line),
        ("warning", theme.warning),
        ("warning-line", theme.warning_line),
        ("accent", theme.accent),
        ("accent-soft", theme.accent_soft),
        ("accent-line", theme.accent_line),
        ("text-3", theme.text_muted),
    ] {
        assert_eq!(colour, token_colour(&tokens, name), "{name}");
    }
}

#[test]
fn each_state_maps_to_its_design_colours() {
    let theme = EditorTheme::default();
    let none = gpui::Hsla::transparent_black();
    let rest = theme.pill_look(PillState::Rest);
    assert_eq!(
        (rest.fill, rest.border, rest.text, rest.dashed),
        (none, theme.pill_border, theme.pill_text, false)
    );
    let overdue = theme.pill_look(PillState::Overdue);
    assert_eq!(
        (overdue.fill, overdue.border, overdue.text, overdue.dashed),
        (theme.danger_soft, theme.danger_line, theme.danger, false)
    );
    let today = theme.pill_look(PillState::Today);
    assert_eq!(
        (today.fill, today.border, today.text, today.dashed),
        (none, theme.accent_line, theme.accent, false)
    );
    let high = theme.pill_look(PillState::High);
    assert_eq!(
        (high.fill, high.border, high.text, high.dashed),
        (none, theme.warning_line, theme.warning, false)
    );
    let low = theme.pill_look(PillState::Low);
    assert_eq!(
        (low.fill, low.border, low.text, low.dashed),
        (none, theme.pill_border, theme.pill_text, true)
    );
    let tag = theme.pill_look(PillState::Tag);
    assert_eq!(
        (tag.fill, tag.border, tag.text, tag.dashed),
        (theme.tag_bg, theme.tag_bg, theme.pill_text, false)
    );
}
