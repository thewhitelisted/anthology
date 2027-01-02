use std::ops::Range;

use anthology_app::pill::token_class;
use anthology_app::shaper::pill_box_size;
use anthology_app::{
    EditorState, EditorTheme, MouseSelection, Press, TaskTone, VimHost, VimLayoutAdapter,
};
use anthology_layout::{
    BoxKind, BoxSize, CursorState, Emphasis, InlineBoxKind, Layout, LayoutConfig, LineMetrics,
    RunKind, RunStyle, TextShaper,
};
use anthology_parse::parse;
use anthology_text::{Loaded, SelectUnit, TextBuffer};
use anthology_vim::check_layout;
use gpui::{FontStyle, FontWeight};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 14);
const SYNTAX_W: f32 = 6.0;
const PILL_W: f32 = 7.0;
const CODE_W: f32 = 8.0;
const LINE_H: f32 = 20.0;

const NONE: Emphasis = Emphasis::NONE;
const BOLD: Emphasis = Emphasis::BOLD;
const ITALIC: Emphasis = Emphasis::ITALIC;
const BOTH: Emphasis = Emphasis::BOLD_ITALIC;

fn emphasis_w(emphasis: Emphasis) -> f32 {
    match (emphasis.bold, emphasis.italic) {
        (false, false) => 10.0,
        (false, true) => 9.0,
        (true, false) => 12.0,
        (true, true) => 11.0,
    }
}

fn style_w(style: RunStyle) -> f32 {
    match style {
        RunStyle::Body(e) | RunStyle::LinkLabel(e) | RunStyle::BlockQuote(e) => emphasis_w(e),
        RunStyle::Heading(_, e) => emphasis_w(e) * 2.0,
        RunStyle::SyntaxRevealed | RunStyle::ListMarker => SYNTAX_W,
        RunStyle::PillToken | RunStyle::InvalidToken => PILL_W,
        RunStyle::Code | RunStyle::CodeBlock | RunStyle::MathSource | RunStyle::MathError => CODE_W,
        RunStyle::Frontmatter | RunStyle::CollapsedSummary => CODE_W,
    }
}

struct EmphasisShaper;

impl TextShaper for EmphasisShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match cluster {
            "" | "\n" | "\r\n" => 0.0,
            _ => style_w(style),
        }
    }

    fn line_metrics(&self, _style: RunStyle) -> LineMetrics {
        LineMetrics::new(LINE_H, 16.0, 4.0)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::TaskPill { text } => {
                pill_box_size(text, TODAY, |label| label.chars().count() as f32 * PILL_W)
            }
            InlineBoxKind::Checkbox { .. } => BoxSize::new(50.0, LINE_H),
            _ => BoxSize::new(40.0, LINE_H),
        }
    }
}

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
    let layout = editor
        .build_layout(&EmphasisShaper, config)
        .expect("layout");
    let content = editor.content().expect("editable");
    assert_eq!(
        check_layout(&VimLayoutAdapter::new(&layout), content, editor.document()),
        Ok(()),
        "{text:?}"
    );
    layout
}

fn layout_at(text: &str, caret: usize) -> Layout {
    layout_with(text, |editor| editor.set_caret(caret), None)
}

fn byte_kinds(layout: &Layout, len: usize) -> Vec<Option<RunKind>> {
    let mut kinds = vec![None; len];
    for run in layout.lines().iter().flat_map(|line| line.runs.iter()) {
        for byte in run.range.clone() {
            kinds[byte] = Some(run.kind.clone());
        }
    }
    kinds
}

fn kinds_over(layout: &Layout, range: &Range<usize>) -> Vec<RunKind> {
    layout
        .lines()
        .iter()
        .flat_map(|line| line.runs.iter())
        .filter(|run| run.range.start < range.end && run.range.end > range.start)
        .map(|run| run.kind.clone())
        .collect()
}

fn body(emphasis: Emphasis) -> RunKind {
    RunKind::Text(RunStyle::Body(emphasis))
}

fn expect_bytes_from(
    text: &str,
    layout: &Layout,
    mut from: usize,
    want: &[(&str, RunKind)],
    context: &str,
) {
    let kinds = byte_kinds(layout, text.len());
    for (needle, kind) in want {
        let start = from + find(&text[from..], needle);
        for (byte, got) in kinds.iter().enumerate().skip(start).take(needle.len()) {
            assert_eq!(
                got.as_ref(),
                Some(kind),
                "{context}: byte {byte} of {needle:?}"
            );
        }
        from = start + needle.len();
    }
}

fn expect_bytes(text: &str, layout: &Layout, want: &[(&str, RunKind)], context: &str) {
    expect_bytes_from(text, layout, 0, want, &format!("{context} {text:?}"));
}

#[test]
fn every_marker_form_and_nesting_styles_its_content_and_hides_its_markers() {
    let hidden = RunKind::Hidden;
    let cases: Vec<(&str, Vec<(&str, RunKind)>)> = vec![
        (
            "a **bold** z",
            vec![
                ("a ", body(NONE)),
                ("**", hidden.clone()),
                ("bold", body(BOLD)),
                ("**", hidden.clone()),
                (" z", body(NONE)),
            ],
        ),
        (
            "a __bold__ z",
            vec![
                ("__", hidden.clone()),
                ("bold", body(BOLD)),
                ("__", hidden.clone()),
            ],
        ),
        (
            "a *it* z",
            vec![
                ("*", hidden.clone()),
                ("it", body(ITALIC)),
                ("*", hidden.clone()),
            ],
        ),
        (
            "a _it_ z",
            vec![
                ("_", hidden.clone()),
                ("it", body(ITALIC)),
                ("_", hidden.clone()),
            ],
        ),
        (
            "a ***both*** z",
            vec![
                ("***", hidden.clone()),
                ("both", body(BOTH)),
                ("***", hidden.clone()),
            ],
        ),
        (
            "a ___both___ z",
            vec![
                ("___", hidden.clone()),
                ("both", body(BOTH)),
                ("___", hidden.clone()),
            ],
        ),
        (
            "**bold *both* bold**",
            vec![
                ("**", hidden.clone()),
                ("bold ", body(BOLD)),
                ("*", hidden.clone()),
                ("both", body(BOTH)),
                ("*", hidden.clone()),
                (" bold", body(BOLD)),
                ("**", hidden.clone()),
            ],
        ),
        (
            "*it **both** it*",
            vec![
                ("it ", body(ITALIC)),
                ("both", body(BOTH)),
                (" it", body(ITALIC)),
            ],
        ),
        (
            "_it __both__ it_",
            vec![
                ("it ", body(ITALIC)),
                ("both", body(BOTH)),
                (" it", body(ITALIC)),
            ],
        ),
        ("***a** b*", vec![("a", body(BOTH)), (" b", body(ITALIC))]),
        (
            "foo*bar*baz and snake_case_name",
            vec![
                ("foo", body(NONE)),
                ("bar", body(ITALIC)),
                ("baz and snake_case_name", body(NONE)),
            ],
        ),
        (
            "\\*not\\* and ** lone",
            vec![("\\*not\\* and ** lone", body(NONE))],
        ),
        (
            "# Head *it* **b**",
            vec![
                ("Head ", RunKind::Text(RunStyle::Heading(1, NONE))),
                ("it", RunKind::Text(RunStyle::Heading(1, ITALIC))),
                ("b", RunKind::Text(RunStyle::Heading(1, BOLD))),
            ],
        ),
        (
            "> quote **b** _i_",
            vec![
                ("quote ", RunKind::Text(RunStyle::BlockQuote(NONE))),
                ("b", RunKind::Text(RunStyle::BlockQuote(BOLD))),
                ("i", RunKind::Text(RunStyle::BlockQuote(ITALIC))),
            ],
        ),
        (
            "- item **b** *i*",
            vec![("b", body(BOLD)), ("i", body(ITALIC))],
        ),
    ];
    for (text, want) in cases {
        let doc = format!("{text}\nother\n");
        let away = doc.len();
        let layout = layout_at(&doc, away);
        assert!(layout.revealed().is_empty(), "{text:?}");
        expect_bytes(&doc, &layout, &want, "caret away");
    }
}

#[test]
fn emphasis_spanning_soft_breaks_styles_every_line_including_marker_free_ones() {
    let text = "*one\nmiddle line\nend* after\n";
    let layout = layout_at(text, text.len());
    expect_bytes(
        text,
        &layout,
        &[
            ("one", body(ITALIC)),
            ("middle line", body(ITALIC)),
            ("end", body(ITALIC)),
            (" after", body(NONE)),
        ],
        "soft breaks",
    );
}

fn quote(emphasis: Emphasis) -> RunKind {
    RunKind::Text(RunStyle::BlockQuote(emphasis))
}

type Continuation = (
    &'static str,
    &'static str,
    &'static str,
    fn(Emphasis) -> RunKind,
);

const CONTINUATIONS: [Continuation; 7] = [
    ("- *a\n  b*\n", "- a\n  b\n", "  ", body),
    ("> - *a\n>   b*\n", "> - a\n>   b\n", "  ", quote),
    ("- *a\nb*\n", "- a\nb\n", "", body),
    ("- *a\n b*\n", "- a\n b\n", " ", body),
    ("> *a\n  b*\n", "> a\n  b\n", "  ", quote),
    ("- *a\n\tb*\n", "- a\n\tb\n", "\t", body),
    ("> - **a\n> \t b**\n", "> - a\n> \t b\n", "\t ", quote),
];

#[test]
fn continuation_line_indent_and_quote_prefix_never_take_the_emphasis() {
    let mut wrong = Vec::new();
    for (text, _, indent, style) in CONTINUATIONS {
        let layout = layout_at(text, text.len());
        let second = find(text, "\n") + 1;
        let b = find(text, "b");
        let emphasis = if text.contains("**") { BOLD } else { ITALIC };
        let kinds = byte_kinds(&layout, text.len());
        let want = (second..b - indent.len())
            .map(|_| RunKind::Hidden)
            .chain((b - indent.len()..b).map(|_| style(NONE)))
            .chain([style(emphasis)]);
        let got: Vec<Option<RunKind>> = kinds[second..=b].to_vec();
        let want: Vec<Option<RunKind>> = want.map(Some).collect();
        if got != want {
            wrong.push((text, got));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

#[test]
fn continuation_text_starts_at_the_same_x_as_an_unstyled_continuation() {
    let mut wrong = Vec::new();
    for (text, plain, _, _) in CONTINUATIONS {
        let styled = layout_at(text, text.len()).x_of(find(text, "b"));
        let unstyled = layout_at(plain, plain.len()).x_of(find(plain, "b"));
        if styled != unstyled {
            wrong.push((text, styled, unstyled));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

#[test]
fn a_quote_mark_that_is_continuation_text_keeps_the_emphasis() {
    let text = "- *a\n      > b*\n";
    let layout = layout_at(text, text.len());
    expect_bytes_from(
        text,
        &layout,
        find(text, "\n") + 1,
        &[("      ", body(NONE)), ("> b", body(ITALIC))],
        text,
    );
}

#[test]
fn emphasis_inside_a_link_label_applies_to_the_label_only() {
    let text = "see [plain *it* **b**](notes/a.md) and **[whole](b.md)** end\n";
    let link = |e| RunKind::Text(RunStyle::LinkLabel(e));
    let away = layout_at(text, text.len());
    expect_bytes(
        text,
        &away,
        &[
            ("[", RunKind::Hidden),
            ("plain ", link(NONE)),
            ("it", link(ITALIC)),
            (" ", link(NONE)),
            ("b", link(BOLD)),
            ("](notes/a.md)", RunKind::Hidden),
            ("**", RunKind::Hidden),
            ("[", RunKind::Hidden),
            ("whole", link(BOLD)),
            ("](b.md)", RunKind::Hidden),
            ("**", RunKind::Hidden),
            (" end", body(NONE)),
        ],
        "caret away",
    );
    let inside = layout_at(text, find(text, "whole") + 2);
    expect_bytes(
        text,
        &inside,
        &[
            (" and ", body(NONE)),
            ("**", RunKind::Text(RunStyle::SyntaxRevealed)),
            ("[", RunKind::Text(RunStyle::SyntaxRevealed)),
            ("whole", link(BOLD)),
            ("](b.md)", RunKind::Text(RunStyle::SyntaxRevealed)),
            ("**", RunKind::Text(RunStyle::SyntaxRevealed)),
        ],
        "caret in the bold link",
    );
}

#[test]
fn pills_invalid_tokens_code_and_math_inside_emphasis_keep_their_own_look() {
    let text =
        "- [ ] **due @due(2026-12-15) !high #tag `code` $x^2$ bad @due(2026-02-30) end**\nnext\n";
    let pill = |token: &str| {
        RunKind::InlineBox(BoxKind::TaskPill {
            text: token.to_owned(),
        })
    };
    let away = layout_at(text, find(text, "next"));
    expect_bytes(
        text,
        &away,
        &[
            ("due ", body(BOLD)),
            ("@due(2026-12-15)", pill("@due(2026-12-15)")),
            (" ", body(BOLD)),
            ("!high", pill("!high")),
            (" ", body(BOLD)),
            ("#tag", pill("#tag")),
            (" ", body(BOLD)),
            ("`", RunKind::Hidden),
            ("code", RunKind::Text(RunStyle::Code)),
            ("`", RunKind::Hidden),
            (" ", body(BOLD)),
            (
                "$x^2$",
                RunKind::InlineBox(BoxKind::InlineMath {
                    tex: "x^2".to_owned(),
                }),
            ),
            (" bad ", body(BOLD)),
            ("@due(2026-02-30)", RunKind::Text(RunStyle::InvalidToken)),
            (" end", body(BOLD)),
        ],
        "caret away",
    );
    for (token, kind) in [
        ("@due(2026-12-15)", RunStyle::PillToken),
        ("!high", RunStyle::PillToken),
        ("#tag", RunStyle::PillToken),
        ("@due(2026-02-30)", RunStyle::InvalidToken),
    ] {
        let start = find(text, token);
        let inside = layout_at(text, start + 1);
        assert_eq!(
            kinds_over(&inside, &(start..start + token.len())),
            [RunKind::Text(kind)],
            "{token} revealed inside bold"
        );
        assert_eq!(
            inside.x_of(start + token.len()) - inside.x_of(start),
            token.chars().count() as f32 * PILL_W,
            "{token} keeps the pill font width"
        );
    }
    let math = find(text, "x^2");
    let inside = layout_at(text, math + 1);
    assert_eq!(
        kinds_over(&inside, &(math..math + 3)),
        [RunKind::Text(RunStyle::MathSource)]
    );
    let code = find(text, "code");
    let inside = layout_at(text, code + 1);
    assert_eq!(
        kinds_over(&inside, &(code..code + 4)),
        [RunKind::Text(RunStyle::Code)]
    );
}

#[test]
fn markers_reveal_per_span_and_shift_later_text_by_only_their_own_width() {
    let text = "x **bold *both* bold** y *it* z\nother\n";
    let outer = find(text, "**bold");
    let inner = find(text, "*both*");
    let italic = find(text, "*it*");
    let z = find(text, " z") + 1;
    let away = layout_at(text, find(text, "other"));
    let same_line_outside = layout_at(text, 1);
    for layout in [&away, &same_line_outside] {
        assert!(layout.revealed().is_empty());
    }
    assert_eq!(away.x_of(z), same_line_outside.x_of(z));
    let marker_runs =
        |layout: &Layout, start: usize, len: usize| kinds_over(layout, &(start..start + len));
    let shown = RunKind::Text(RunStyle::SyntaxRevealed);
    let cases = [
        (find(text, "bold") + 1, vec![(outer, 2)], 4),
        (inner + 2, vec![(outer, 2), (inner, 1)], 6),
        (italic + 1, vec![(italic, 1)], 2),
    ];
    for (caret, open_markers, revealed_markers) in cases {
        let layout = layout_at(text, caret);
        for &(start, len) in &open_markers {
            assert_eq!(
                marker_runs(&layout, start, len),
                std::slice::from_ref(&shown),
                "caret {caret} marker at {start}"
            );
        }
        for (start, len) in [(outer, 2), (inner, 1), (italic, 1)] {
            if !open_markers.iter().any(|m| m.0 == start) {
                assert_eq!(
                    marker_runs(&layout, start, len),
                    [RunKind::Hidden],
                    "caret {caret} keeps {start} hidden"
                );
            }
        }
        expect_bytes(
            text,
            &layout,
            &[
                ("bold ", body(BOLD)),
                ("both", body(BOTH)),
                (" bold", body(BOLD)),
                ("it", body(ITALIC)),
            ],
            "content keeps its styling while revealed",
        );
        assert_eq!(
            layout.x_of(z) - away.x_of(z),
            revealed_markers as f32 * SYNTAX_W,
            "caret {caret}: only the revealed markers add width"
        );
    }
}

#[test]
fn block_caret_reveals_from_the_opening_marker_and_bar_caret_does_not() {
    let text = "a **b** c\n";
    let open = find(text, "**");
    let bar = layout_with(text, |e| e.set_caret(open), None);
    assert!(bar.revealed().is_empty());
    let mut editor = EditorState::from_text(text);
    editor.set_caret(open);
    let content = editor.content().expect("editable");
    let doc = editor.document();
    let block = Layout::build(
        content,
        doc,
        CursorState::block(open),
        &EmphasisShaper,
        LayoutConfig::default(),
        token_class,
    );
    assert_eq!(block.revealed(), vec![open..open + 5]);
    assert_eq!(
        kinds_over(&block, &(open + 2..open + 3)),
        [body(BOLD)],
        "block reveal keeps the bold"
    );
}

#[test]
fn caret_stops_step_by_each_styled_runs_own_glyph_width_and_clicks_land_on_them() {
    let text = "a **bb** _cc_ ***dd*** [*ee*](x.md) f\n";
    let mut editor = EditorState::from_text(text);
    editor.set_caret(text.len());
    let layout = editor
        .build_layout(&EmphasisShaper, LayoutConfig::default())
        .expect("layout");
    let y = layout.lines()[0].y + LINE_H * 0.5;
    for (needle, step) in [
        ("bb", emphasis_w(BOLD)),
        ("cc", emphasis_w(ITALIC)),
        ("dd", emphasis_w(BOTH)),
        ("ee", emphasis_w(ITALIC)),
        ("a ", emphasis_w(NONE)),
    ] {
        let start = find(text, needle);
        for i in 0..=needle.len() {
            assert_eq!(
                layout.x_of(start + i) - layout.x_of(start),
                i as f32 * step,
                "{needle} stop {i}"
            );
        }
        for i in 0..needle.len() {
            for (fraction, want) in [(0.2, start + i), (0.45, start + i), (0.55, start + i + 1)] {
                let x = layout.x_of(start + i) + step * fraction;
                let hit = editor.hit_test_point(&layout, x, y);
                assert_eq!(
                    layout.x_of(hit),
                    layout.x_of(want),
                    "{needle} click {i} at {fraction} lands on {hit}"
                );
                if want > start && want < start + needle.len() {
                    assert_eq!(hit, want, "{needle} click {i} at {fraction}");
                }
            }
        }
    }
}

#[test]
fn wrapped_styled_text_breaks_at_spaces_and_keeps_every_rows_style_and_width() {
    let text = "**bold words that run on and on** then *italic words that also keep going* done\n";
    for width in [90.0, 130.0, 210.0] {
        let layout = layout_with(text, |e| e.set_caret(text.len()), Some(width));
        assert!(layout.lines().len() > 2, "width {width} wraps");
        for line in layout.lines() {
            let units = line.runs.iter().map(|run| run.range.len()).sum::<usize>();
            assert!(
                line.width <= width || units == 1,
                "width {width}: row {:?} is {} wide",
                line.range,
                line.width
            );
            for run in &line.runs {
                if let RunKind::Text(style) = run.kind {
                    assert_eq!(
                        run.width,
                        run.range.len() as f32 * style_w(style),
                        "width {width}: run {:?}",
                        run.range
                    );
                }
            }
        }
        expect_bytes(
            text,
            &layout,
            &[
                ("bold words that run on and on", body(BOLD)),
                (" then ", body(NONE)),
                ("italic words that also keep going", body(ITALIC)),
                (" done", body(NONE)),
            ],
            "wrapped",
        );
        for line in layout.lines().iter().filter(|l| !l.range.is_empty()) {
            if line.range.end < text.len() - 1 {
                let last = line.range.end - 1;
                assert!(
                    text.as_bytes()[last] == b' ' || text.as_bytes()[last] == b'*',
                    "width {width}: row {:?} breaks after a space",
                    line.range
                );
            }
        }
    }
}

struct Clicker {
    state: EditorState,
    vim: VimHost,
    mouse: MouseSelection,
    width: Option<f32>,
}

impl Clicker {
    fn new(text: &str, width: Option<f32>) -> Self {
        Self {
            state: EditorState::from_text(text),
            vim: VimHost::new(),
            mouse: MouseSelection::default(),
            width,
        }
    }

    fn layout(&self) -> Layout {
        let config = LayoutConfig {
            max_width: self.width,
            ..LayoutConfig::default()
        };
        let layout = self
            .state
            .build_layout(&EmphasisShaper, config)
            .expect("layout");
        let content = self.state.content().expect("editable");
        assert_eq!(
            check_layout(
                &VimLayoutAdapter::new(&layout),
                content,
                self.state.document()
            ),
            Ok(())
        );
        layout
    }

    fn point(&self, offset: usize) -> (f32, f32) {
        let layout = self.layout();
        let line = layout.visual_line_layout_at(offset);
        let run = line
            .runs
            .iter()
            .find(|run| run.range.contains(&offset) && run.width > 0.0)
            .expect("a visible run holds the offset");
        let RunKind::Text(style) = run.kind else {
            panic!("offset {offset} is in text");
        };
        (
            layout.x_of(offset) + style_w(style) * 0.3,
            line.y + line.height * 0.5,
        )
    }

    fn clicks(&mut self, offset: usize, count: usize) {
        let (x, y) = self.point(offset);
        for n in 1..=count {
            let layout = self.layout();
            self.mouse.press(
                Press {
                    x,
                    y,
                    click_count: n,
                    shift: false,
                    alt: false,
                },
                &mut self.state,
                &mut self.vim,
                &layout,
            );
        }
    }

    fn selected(&self) -> String {
        let content = self.state.content().expect("editable");
        self.state
            .selection()
            .ranges(content)
            .expect("aligned")
            .into_iter()
            .map(|range| content.slice(range).expect("in bounds"))
            .collect()
    }
}

#[test]
fn double_and_triple_click_select_words_and_lines_across_styled_runs() {
    let text = "plain **bold *both* tail** _ital_ end\nnext line\n";
    for (needle, inner, want) in [
        ("bold", 1, "bold"),
        ("both", 2, "both"),
        ("tail", 3, "tail"),
        ("ital", 0, "ital"),
        ("end", 1, "end"),
        ("plain", 4, "plain"),
    ] {
        let mut c = Clicker::new(text, None);
        c.clicks(find(text, needle) + inner, 2);
        assert_eq!(c.selected(), want, "double-click {needle}");
        assert_eq!(c.mouse.unit(), Some(SelectUnit::Word));
    }
    for width in [None, Some(110.0)] {
        let mut c = Clicker::new(text, width);
        c.clicks(find(text, "both") + 1, 3);
        assert_eq!(
            c.selected(),
            "plain **bold *both* tail** _ital_ end\n",
            "{width:?}"
        );
        assert_eq!(c.mouse.unit(), Some(SelectUnit::Line));
    }
}

#[test]
fn check_layout_holds_across_emphasis_at_every_caret_shape_and_wrap_width() {
    let text = "# Head *it*\n**bold *both* bold** and __b__ _i_ ***x***\n- [ ] **task @due(2026-12-15) @due(2026-02-30) `c`** *$x$*\n> quote **[link *e*](a.md)** tail\n*soft\nbreak* end\ncafé *naïve* 日本**語** 🎉 *é́*\n";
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
    for max_width in [None, Some(70.0), Some(150.0), Some(320.0)] {
        let config = LayoutConfig {
            max_width,
            ..LayoutConfig::default()
        };
        for &caret in &stops {
            for cursor in [CursorState::bar(caret), CursorState::block(caret)] {
                let layout =
                    Layout::build(&buf, &doc, cursor, &EmphasisShaper, config, token_class);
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
fn the_theme_picks_the_body_fonts_real_weight_and_slant_for_each_emphasis() {
    let theme = EditorTheme::default();
    for (style, weight, slant) in [
        (RunStyle::Body(NONE), FontWeight::NORMAL, FontStyle::Normal),
        (RunStyle::Body(BOLD), FontWeight::BOLD, FontStyle::Normal),
        (
            RunStyle::Body(ITALIC),
            FontWeight::NORMAL,
            FontStyle::Italic,
        ),
        (RunStyle::Body(BOTH), FontWeight::BOLD, FontStyle::Italic),
        (
            RunStyle::LinkLabel(BOTH),
            FontWeight::BOLD,
            FontStyle::Italic,
        ),
        (
            RunStyle::BlockQuote(ITALIC),
            FontWeight::NORMAL,
            FontStyle::Italic,
        ),
        (
            RunStyle::Heading(2, NONE),
            FontWeight::SEMIBOLD,
            FontStyle::Normal,
        ),
        (
            RunStyle::Heading(2, BOLD),
            FontWeight::BOLD,
            FontStyle::Normal,
        ),
        (
            RunStyle::Heading(2, ITALIC),
            FontWeight::SEMIBOLD,
            FontStyle::Italic,
        ),
    ] {
        let font = theme.font_for_style(style);
        assert_eq!(font.family.as_ref(), theme.body_font_family, "{style:?}");
        assert_eq!((font.weight, font.style), (weight, slant), "{style:?}");
        assert_eq!(
            theme.font_size_for_style(style),
            theme.font_size_for_style(style.with_emphasis(NONE)),
            "{style:?}"
        );
        assert_eq!(
            theme.text_color(style, TaskTone::Active),
            theme.text_color(
                match style {
                    RunStyle::Body(_) => RunStyle::BODY,
                    RunStyle::LinkLabel(_) => RunStyle::LinkLabel(NONE),
                    RunStyle::BlockQuote(_) => RunStyle::BlockQuote(NONE),
                    RunStyle::Heading(level, _) => RunStyle::Heading(level, NONE),
                    other => other,
                },
                TaskTone::Active
            ),
            "{style:?} keeps its colour"
        );
    }
    for plain in [
        RunStyle::Code,
        RunStyle::SyntaxRevealed,
        RunStyle::PillToken,
        RunStyle::InvalidToken,
        RunStyle::MathSource,
    ] {
        assert_eq!(plain.with_emphasis(BOTH), plain, "{plain:?}");
    }
}

#[test]
fn the_showcase_fixture_renders_its_emphasis_and_continuation_cases() {
    let text = include_str!("../../../tests/fixtures/showcase.md");
    let layout = layout_at(text, 0);
    let check = |anchor: &str, want: &[(&str, RunKind)]| {
        expect_bytes_from(text, &layout, find(text, anchor), want, anchor);
    };
    let pill = |token: &str| {
        RunKind::InlineBox(BoxKind::TaskPill {
            text: token.to_owned(),
        })
    };
    check(
        "Deep nesting",
        &[
            ("bold italic", body(BOTH)),
            (" then bold", body(BOLD)),
            ("bold ", body(BOLD)),
            ("both ", body(BOTH)),
            ("still both", body(BOTH)),
            (" both", body(BOTH)),
            (" bold", body(BOLD)),
            ("all three", body(BOTH)),
        ],
    );
    check(
        "Inside emphasis",
        &[
            ("bold around ", body(BOLD)),
            ("#tag", pill("#tag")),
            ("code", RunKind::Text(RunStyle::Code)),
            ("@due(2026-12-15) prose", body(BOLD)),
            ("italic around ", body(ITALIC)),
            ("#m3", pill("#m3")),
        ],
    );
    check(
        "Link labels",
        &[
            ("plain ", RunKind::Text(RunStyle::LinkLabel(NONE))),
            ("italic", RunKind::Text(RunStyle::LinkLabel(ITALIC))),
            ("bold", RunKind::Text(RunStyle::LinkLabel(BOLD))),
            ("bold link", RunKind::Text(RunStyle::LinkLabel(BOLD))),
        ],
    );
    check(
        "Italic that runs",
        &[
            ("Italic that runs across", body(ITALIC)),
            ("a soft line break", body(ITALIC)),
            (" and back to plain.", body(NONE)),
        ],
    );
    check(
        "Bold task around",
        &[
            ("Bold task around a pill ", body(BOLD)),
            ("@due(2026-12-15)", pill("@due(2026-12-15)")),
            ("!high", pill("!high")),
            ("@every(0w)", RunKind::Text(RunStyle::InvalidToken)),
            (" token", body(BOLD)),
            (" stays bold", body(NONE)),
        ],
    );
    check(
        "Italic task with",
        &[
            ("@sched(2026-12-28)", pill("@sched(2026-12-28)")),
            ("@due(2026-02-30)", RunKind::Text(RunStyle::InvalidToken)),
            (" inside", body(ITALIC)),
        ],
    );
    check(
        "Task whose continuation",
        &[
            (
                "@due(2026-12-15) !high and @every(0w) stay plain",
                body(NONE),
            ),
            ("@due(2026-02-30) !low on this lazy line", body(NONE)),
        ],
    );
}
