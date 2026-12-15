use std::ops::Range;

use anthology_app::pill::token_class;
use anthology_app::shaper::pill_box_size;
use anthology_app::{EditorState, VimLayoutAdapter};
use anthology_layout::{
    BoxKind, BoxSize, CursorState, Emphasis, InlineBoxKind, Layout, LayoutConfig, LineMetrics,
    RunKind, RunStyle, TextShaper,
};
use anthology_parse::{BlockKind, Inline, parse};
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

fn find(text: &str, needle: &str) -> usize {
    text.find(needle)
        .unwrap_or_else(|| panic!("{needle:?} is in {text:?}"))
}

fn layout_at(text: &str, caret: usize) -> Layout {
    let mut editor = EditorState::from_text(text);
    editor.set_caret(caret);
    editor
        .build_layout(&FormattingShaper, LayoutConfig::default())
        .expect("layout")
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

fn styled(kind: &RunKind) -> bool {
    matches!(
        kind,
        RunKind::InlineBox(BoxKind::TaskPill { .. })
            | RunKind::Text(RunStyle::PillToken | RunStyle::InvalidToken)
    )
}

const OFF_LINE: [(&str, &str); 12] = [
    ("- [ ] task\n  @due(2026-12-15) more\n", "@due(2026-12-15)"),
    ("- [ ] task\n@due(2026-12-15) more\n", "@due(2026-12-15)"),
    ("- [ ] task\n  @due(2026-02-30) more\n", "@due(2026-02-30)"),
    ("- [ ] task\n@every(0w) more\n", "@every(0w)"),
    ("- [ ] task\n  !high more\n", "!high"),
    ("- [ ] task\n!low more\n", "!low"),
    ("- [x] task\n  @done(2026-12-13)\n", "@done(2026-12-13)"),
    (
        "- [ ] task\n  still the task\n  @sched(2026-12-20)\n",
        "@sched(2026-12-20)",
    ),
    ("> - [ ] quoted\n> @due(2026-12-15)\n", "@due(2026-12-15)"),
    (
        "> - [ ] quoted\n@due(2026-12-15) lazy\n",
        "@due(2026-12-15)",
    ),
    ("1. [ ] ordered\n   @due(2026-12-15)\n", "@due(2026-12-15)"),
    (
        "- [ ] parent\n  - [ ] child\n    @due(2026-12-15)\n",
        "@due(2026-12-15)",
    ),
];

#[test]
fn tokens_on_a_tasks_continuation_lines_are_plain_text_at_every_caret() {
    for (text, token) in OFF_LINE {
        let start = find(text, token);
        let range = start..start + token.len();
        for caret in [0, start, start + 1, start + token.len(), text.len()] {
            let layout = layout_at(text, caret);
            let kinds = runs_over(&layout, &range);
            assert!(
                !kinds.iter().any(styled),
                "{text:?} caret {caret}: {kinds:?}"
            );
            assert!(
                kinds.iter().all(|kind| matches!(
                    kind,
                    RunKind::Text(RunStyle::BODY | RunStyle::BlockQuote(Emphasis::NONE))
                )),
                "{text:?} caret {caret}: {kinds:?}"
            );
            assert!(
                layout
                    .revealed()
                    .iter()
                    .all(|r| r.end <= range.start || r.start >= range.end),
                "{text:?} caret {caret}: a plain token never reveals"
            );
            assert_eq!(
                layout.x_of(range.end) - layout.x_of(range.start),
                token.chars().count() as f32 * BODY_W,
                "{text:?} caret {caret}: body width"
            );
        }
    }
}

#[test]
fn the_tasks_own_line_keeps_its_pills_and_flags_beside_a_continuation() {
    let text = "- [ ] task @due(2026-12-15) @every(0w) !high\n  @due(2026-12-16) !low #tag\n";
    let layout = layout_at(text, text.len());
    for token in ["@due(2026-12-15)", "!high"] {
        let start = find(text, token);
        assert_eq!(
            runs_over(&layout, &(start..start + token.len())),
            [RunKind::InlineBox(BoxKind::TaskPill {
                text: token.to_owned()
            })],
            "{token}"
        );
    }
    let bad = find(text, "@every(0w)");
    assert_eq!(
        runs_over(&layout, &(bad..bad + 10)),
        [RunKind::Text(RunStyle::InvalidToken)]
    );
    for token in ["@due(2026-12-16)", "!low"] {
        let start = find(text, token);
        assert!(
            !runs_over(&layout, &(start..start + token.len()))
                .iter()
                .any(styled),
            "{token}"
        );
    }
    let tag = find(text, "#tag");
    assert_eq!(
        runs_over(&layout, &(tag..tag + 4)),
        [RunKind::InlineBox(BoxKind::TaskPill {
            text: "#tag".to_owned()
        })],
        "tags are pills on every line"
    );
}

#[test]
fn a_nested_tasks_own_line_counts_for_that_task() {
    let text = "- [ ] parent\n  - [ ] child @due(2026-12-15)\n  - bullet @due(2026-12-16)\n";
    let layout = layout_at(text, 0);
    let child = find(text, "@due(2026-12-15)");
    assert_eq!(
        runs_over(&layout, &(child..child + 16)),
        [RunKind::InlineBox(BoxKind::TaskPill {
            text: "@due(2026-12-15)".to_owned()
        })]
    );
    let bullet = find(text, "@due(2026-12-16)");
    assert!(
        !runs_over(&layout, &(bullet..bullet + 16))
            .iter()
            .any(styled)
    );
}

fn checkbox_lines(text: &str) -> Vec<Range<usize>> {
    let mut lines = Vec::new();
    for block in parse(text).blocks() {
        for idx in block.preorder() {
            if let BlockKind::ListItem(item) = &block[idx].kind
                && let Some(task) = item.task
            {
                let at = task.checkbox.start;
                let start = text[..at].rfind('\n').map_or(0, |n| n + 1);
                let end = text[at..].find('\n').map_or(text.len(), |n| at + n);
                lines.push(start..end);
            }
        }
    }
    lines
}

fn token_spans(text: &str) -> Vec<Range<usize>> {
    let mut spans = Vec::new();
    for block in parse(text).blocks() {
        for idx in block.preorder() {
            for inline in &block[idx].inlines {
                if let Inline::TaskToken { span, .. } | Inline::Priority { span, .. } = inline {
                    spans.push(span.start..span.end);
                }
            }
        }
    }
    spans
}

#[test]
fn a_token_is_styled_exactly_when_it_lies_on_a_task_checkbox_line() {
    let firsts = [
        "- [ ] a",
        "- [x] a",
        "> - [ ] a",
        "1. [-] a",
        "- b",
        "plain",
    ];
    let seconds = ["", "  ", "   ", "> ", "  - [ ] c ", "  - c "];
    let tokens = ["@due(2026-12-15)", "@due(2026-02-30)", "!high", "@foo(x)"];
    let mut checked = 0;
    for first in firsts {
        for second in seconds {
            for (t1, t2) in [(0, 1), (1, 2), (2, 0), (3, 1)] {
                let text = format!("{first} {}\n{second}{} end\n", tokens[t1], tokens[t2]);
                let on_task_line = checkbox_lines(&text);
                let layout = layout_at(&text, text.len());
                for span in token_spans(&text) {
                    let raw = &text[span.clone()];
                    let counts = on_task_line
                        .iter()
                        .any(|line| line.start <= span.start && span.end <= line.end)
                        && raw != "@foo(x)";
                    let kinds = runs_over(&layout, &span);
                    assert_eq!(
                        kinds.iter().any(styled),
                        counts,
                        "{text:?} token {raw:?}: {kinds:?}"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 150, "the grid covers {checked} tokens");
}

#[test]
fn check_layout_holds_with_continuation_tokens_at_every_caret_and_width() {
    let text = "- [ ] task @due(2026-12-15)\n  @due(2026-12-16) !high more\n@every(0w) lazy\n- [x] done\n  @done(2026-02-30)\n";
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
    for max_width in [None, Some(120.0), Some(260.0)] {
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
