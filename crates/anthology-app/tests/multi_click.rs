use std::ops::Range;

use anthology_app::shaper::pill_box_size;
use anthology_app::{
    EditorState, MouseSelection, Press, PressOutcome, TaskCommand, VimHost, VimLayoutAdapter,
};
use anthology_layout::{
    BoxKind, BoxSize, InlineBoxKind, InlineRun, Layout, LayoutConfig, LineMetrics, RunKind,
    RunStyle, TextShaper,
};
use anthology_text::{SelectUnit, Selection, SelectionKind, VisualKind};
use anthology_vim::{Input, Key, KeyCode, Mode, Modifiers, check_layout};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 13);
const BODY_W: f32 = 10.0;
const PILL_W: f32 = 7.0;
const LINE_H: f32 = 20.0;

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
        LineMetrics::new(LINE_H, 16.0, 4.0)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::TaskPill { text } => {
                pill_box_size(text, TODAY, |label| label.chars().count() as f32 * PILL_W)
            }
            InlineBoxKind::Checkbox { .. } => BoxSize::new(5.0 * BODY_W, LINE_H),
            _ => BoxSize::new(100.0, LINE_H),
        }
    }
}

struct Harness {
    state: EditorState,
    vim: VimHost,
    mouse: MouseSelection,
    config: LayoutConfig,
}

impl Harness {
    fn new(text: &str) -> Self {
        Self {
            state: EditorState::from_text(text),
            vim: VimHost::new(),
            mouse: MouseSelection::default(),
            config: LayoutConfig {
                max_width: None,
                viewport_height: 400.0,
            },
        }
    }

    fn vim(text: &str) -> Self {
        let mut harness = Self::new(text);
        harness.vim.set_enabled(true, &mut harness.state);
        harness
    }

    fn wrapped(text: &str, width: f32) -> Self {
        let mut harness = Self::new(text);
        harness.config.max_width = Some(width);
        harness
    }

    fn layout(&self) -> Layout {
        let layout = self
            .state
            .build_layout(&FormattingShaper, self.config)
            .expect("editable text has a layout");
        if let Some(content) = self.state.content() {
            check_layout(
                &VimLayoutAdapter::new(&layout),
                content,
                self.state.document(),
            )
            .expect("layout laws hold after every mouse step");
        }
        layout
    }

    fn press(&mut self, (x, y): (f32, f32), click_count: usize, shift: bool) -> PressOutcome {
        let layout = self.layout();
        self.mouse.press(
            Press {
                x,
                y,
                click_count,
                shift,
                alt: false,
            },
            &mut self.state,
            &mut self.vim,
            &layout,
        )
    }

    fn clicks(&mut self, point: (f32, f32), count: usize) {
        for n in 1..=count {
            assert_eq!(self.press(point, n, false), PressOutcome::Selected);
        }
    }

    fn drag(&mut self, (x, y): (f32, f32)) -> bool {
        let layout = self.layout();
        self.mouse.drag(x, y, &mut self.state, &self.vim, &layout)
    }

    fn at(&self, offset: usize, fraction: f32) -> (f32, f32) {
        let layout = self.layout();
        let line = layout.visual_line_layout_at(offset);
        let run = line
            .runs
            .iter()
            .find(|run| run.range.contains(&offset) && run.width > 0.0)
            .unwrap_or_else(|| panic!("a visible run holds offset {offset}"));
        let x = match run.kind {
            RunKind::Text(_) => {
                let left = layout.x_of(offset);
                let step = match run.kind {
                    RunKind::Text(RunStyle::PillToken | RunStyle::InvalidToken) => PILL_W,
                    _ => BODY_W,
                };
                left + step * fraction
            }
            _ => run.x + run.width * fraction,
        };
        (x, line.y + line.height * 0.5)
    }

    fn line_point(&self, offset: usize, x: f32) -> (f32, f32) {
        let layout = self.layout();
        let line = layout.visual_line_layout_at(offset);
        (x, line.y + line.height * 0.5)
    }

    fn selected(&self) -> String {
        let content = self.state.content().expect("editable");
        let ranges = self
            .state
            .selection()
            .ranges(content)
            .expect("grapheme-aligned");
        ranges
            .into_iter()
            .map(|range| content.slice(range).expect("in bounds"))
            .collect()
    }

    fn key(&mut self, ch: char) {
        let layout = self.layout();
        let key = Key::char(ch).expect("valid key");
        self.vim
            .step(Input::Key(key), &mut self.state, &layout, &[]);
    }

    fn named(&mut self, code: KeyCode) {
        let layout = self.layout();
        let key = Key::new(code, Modifiers::NONE).expect("valid key");
        self.vim
            .step(Input::Key(key), &mut self.state, &layout, &[]);
    }

    fn text(&mut self, text: &str) {
        let layout = self.layout();
        self.vim
            .step(Input::Text(text.to_owned()), &mut self.state, &layout, &[]);
    }
}

fn exclusive(anchor: usize, head: usize) -> Selection {
    Selection {
        anchor,
        head,
        kind: SelectionKind::Exclusive,
    }
}

fn pill_runs(layout: &Layout, line: usize) -> Vec<InlineRun> {
    layout.lines()[line]
        .runs
        .iter()
        .filter(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
        .cloned()
        .collect()
}

fn find(text: &str, needle: &str) -> usize {
    text.find(needle)
        .unwrap_or_else(|| panic!("{needle:?} is in {text:?}"))
}

#[test]
fn double_click_selects_the_word_under_the_pointer() {
    let text = "say foo_bar, task2 now";
    for (needle, inner, want) in [
        ("foo_bar", 0, "foo_bar"),
        ("foo_bar", 6, "foo_bar"),
        ("task2", 4, "task2"),
        (", ", 0, ","),
        (", ", 1, " "),
        ("say", 0, "say"),
        ("now", 2, "now"),
    ] {
        for fraction in [0.1, 0.9] {
            let mut h = Harness::new(text);
            let at = find(text, needle) + inner;
            h.clicks(h.at(at, fraction), 2);
            assert_eq!(h.selected(), want, "{needle}+{inner} at {fraction}");
            assert_eq!(h.state.selection().kind, SelectionKind::Exclusive);
            assert_eq!(h.mouse.unit(), Some(SelectUnit::Word));
        }
    }
}

#[test]
fn double_click_on_the_right_half_of_a_word_end_keeps_that_word() {
    let text = "foo bar";
    let mut h = Harness::new(text);
    h.clicks(h.at(2, 0.95), 2);
    assert_eq!(h.state.selection(), exclusive(0, 3));
}

#[test]
fn double_click_past_the_line_end_or_on_an_empty_line() {
    let text = "alpha beta\n\ngamma";
    let mut h = Harness::new(text);
    h.clicks(h.line_point(0, 500.0), 2);
    assert_eq!(h.selected(), "beta");

    let mut h = Harness::new(text);
    h.clicks(h.line_point(11, 40.0), 2);
    assert_eq!(h.state.selection(), exclusive(11, 11));

    let mut h = Harness::new(text);
    h.clicks(h.line_point(12, -20.0), 2);
    assert_eq!(h.selected(), "gamma");
}

#[test]
fn double_click_keeps_its_first_press_target_when_the_first_press_reveals_syntax() {
    let text = "x **bold** and";
    let mut h = Harness::new(text);
    let point = h.at(find(text, "bold") + 1, 0.5);
    assert_eq!(h.press(point, 1, false), PressOutcome::Selected);
    let revealed = h.layout();
    assert!(
        !revealed.revealed().is_empty(),
        "the first press reveals the span"
    );
    assert_eq!(h.press(point, 2, false), PressOutcome::Selected);
    assert_eq!(h.selected(), "bold");
}

#[test]
fn triple_click_selects_the_whole_logical_line_even_when_wrapped() {
    let text = "first line\none two three four five six seven\nlast";
    let mut h = Harness::wrapped(text, 120.0);
    let second = find(text, "one");
    let layout = h.layout();
    let visual_rows = layout
        .lines()
        .iter()
        .filter(|line| line.logical_line == 1)
        .count();
    assert!(
        visual_rows > 1,
        "the middle line wraps into {visual_rows} rows"
    );
    let in_last_row = find(text, "seven") + 2;
    h.clicks(h.at(in_last_row, 0.5), 3);
    assert_eq!(h.selected(), "one two three four five six seven\n");
    assert_eq!(h.state.selection(), exclusive(second, find(text, "last")));
    assert_eq!(h.mouse.unit(), Some(SelectUnit::Line));

    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "last"), 0.5), 3);
    assert_eq!(h.selected(), "last");
}

#[test]
fn triple_click_drag_extends_by_whole_lines() {
    let text = "aa aa\nbb bb\ncc cc\ndd dd\n";
    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "bb") + 1, 0.5), 3);
    assert!(h.drag(h.at(find(text, "dd") + 3, 0.5)));
    assert_eq!(h.state.selection(), exclusive(6, 24));
    assert!(h.drag(h.at(1, 0.5)));
    assert_eq!(h.state.selection(), exclusive(12, 0));
    assert!(h.drag(h.at(7, 0.5)));
    assert_eq!(h.state.selection(), exclusive(6, 12));
}

#[test]
fn double_click_drag_extends_by_whole_words_both_ways() {
    let text = "one two three four";
    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "two") + 1, 0.5), 2);
    assert!(h.drag(h.at(find(text, "four") + 1, 0.5)));
    assert_eq!(h.state.selection(), exclusive(4, 18));
    assert!(h.drag(h.at(find(text, "three") + 2, 0.5)));
    assert_eq!(h.state.selection(), exclusive(4, 13));
    assert!(h.drag(h.at(1, 0.5)));
    assert_eq!(h.state.selection(), exclusive(7, 0));
    assert!(h.drag(h.at(3, 0.5)));
    assert_eq!(h.state.selection(), exclusive(7, 3));
}

#[test]
fn a_single_click_drag_still_extends_by_characters() {
    let text = "one two three";
    let mut h = Harness::new(text);
    h.clicks(h.at(5, 0.1), 1);
    assert!(!h.drag(h.at(9, 0.1)));
    assert_eq!(h.mouse.unit(), None);
}

#[test]
fn shift_click_after_a_double_click_extends_by_words() {
    let text = "one two three four";
    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "two"), 0.5), 2);
    assert_eq!(
        h.press(h.at(find(text, "four") + 1, 0.5), 1, true),
        PressOutcome::Selected
    );
    assert_eq!(h.state.selection(), exclusive(4, 18));
    assert_eq!(h.press(h.at(1, 0.5), 1, true), PressOutcome::Selected);
    assert_eq!(h.state.selection(), exclusive(7, 0));
    assert_eq!(h.mouse.unit(), Some(SelectUnit::Word));
}

#[test]
fn shift_click_after_a_triple_click_extends_by_lines() {
    let text = "aa\nbb\ncc\n";
    let mut h = Harness::new(text);
    h.clicks(h.at(3, 0.5), 3);
    h.press(h.at(7, 0.5), 1, true);
    assert_eq!(h.state.selection(), exclusive(3, 9));
}

#[test]
fn shift_click_extends_by_characters_after_a_single_click_or_a_keyboard_move() {
    let text = "one two three four";
    let mut h = Harness::new(text);
    h.clicks(h.at(5, 0.1), 1);
    h.press(h.at(9, 0.1), 1, true);
    assert_eq!(h.state.selection(), exclusive(5, 9));

    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "two"), 0.5), 2);
    h.state.move_right(true);
    h.press(h.at(find(text, "four") + 2, 0.1), 1, true);
    assert_eq!(h.state.selection(), exclusive(4, 16));
    assert_eq!(h.mouse.unit(), None);
}

#[test]
fn shift_double_click_without_a_word_selection_extends_by_words_from_the_anchor() {
    let text = "one two three four";
    let mut h = Harness::new(text);
    h.clicks(h.at(5, 0.1), 1);
    h.press(h.at(find(text, "four") + 1, 0.5), 2, true);
    assert_eq!(h.state.selection(), exclusive(5, 18));
}

const TASK: &str = "- [ ] Ship @sched(2026-12-13) @due(2026-12-05) @every(2w) @after(1w) !high #ml tail\n- [x] Done @done(2026-12-01) #old\n";

#[test]
fn double_click_on_a_pill_reveals_it_and_selects_the_whole_raw_token() {
    let tokens = [
        (0, "@sched(2026-12-13)"),
        (0, "@due(2026-12-05)"),
        (0, "@every(2w)"),
        (0, "@after(1w)"),
        (0, "!high"),
        (0, "#ml"),
        (1, "@done(2026-12-01)"),
        (1, "#old"),
    ];
    for (line, token) in tokens {
        let mut h = Harness::new(TASK);
        h.state.set_caret(TASK.len());
        let start = find(TASK, token);
        let layout = h.layout();
        let pills_before = pill_runs(&layout, line);
        let run = pills_before
            .iter()
            .find(|run| run.range.start == start)
            .unwrap_or_else(|| panic!("{token} is a pill"))
            .clone();
        let point = (
            run.x + run.width * 0.3,
            layout.lines()[line].y + LINE_H * 0.5,
        );
        h.clicks(point, 2);
        assert_eq!(h.selected(), token);
        assert_eq!(h.state.selection(), exclusive(start, start + token.len()));
        let after = h.layout();
        assert_eq!(
            after.revealed(),
            vec![start..start + token.len()],
            "{token}"
        );
        assert_eq!(
            pill_runs(&after, line).len(),
            pills_before.len() - 1,
            "{token}: every other pill stays a pill"
        );
    }
}

#[test]
fn double_click_inside_an_invalid_or_unknown_token_selects_a_word_like_text() {
    let text = "- [ ] fix @due(2026-02-30) @every(0w) @foo(bar) tail\n";
    for (token, inner, want) in [
        ("@due(2026-02-30)", 1, "due"),
        ("@due(2026-02-30)", 5, "2026"),
        ("@due(2026-02-30)", 11, "02"),
        ("@every(0w)", 2, "every"),
        ("@every(0w)", 7, "0w"),
        ("@foo(bar)", 2, "foo"),
        ("@foo(bar)", 6, "bar"),
    ] {
        for fraction in [0.2, 0.8] {
            let mut h = Harness::new(text);
            h.state.set_caret(text.len());
            let start = find(text, token);
            let layout = h.layout();
            assert!(pill_runs(&layout, 0).is_empty(), "{token}");
            h.clicks(h.at(start + inner, fraction), 2);
            assert_eq!(h.selected(), want, "{token}+{inner} at {fraction}");
            assert_eq!(h.mouse.unit(), Some(SelectUnit::Word));
        }
    }
}

#[test]
fn single_clicks_inside_an_invalid_token_place_the_caret_by_character() {
    let text = "- [ ] fix @due(2026-02-30) tail\n";
    let start = find(text, "@due");
    for i in 0..16 {
        let mut h = Harness::new(text);
        h.state.set_caret(text.len());
        h.clicks(h.at(start + i, 0.3), 1);
        assert_eq!(h.state.selection(), exclusive(start + i, start + i), "{i}");
        let mut h = Harness::new(text);
        h.state.set_caret(text.len());
        h.clicks(h.at(start + i, 0.7), 1);
        assert_eq!(
            h.state.selection(),
            exclusive(start + i + 1, start + i + 1),
            "{i} right half"
        );
    }
}

#[test]
fn pill_hits_use_the_formatted_pill_footprint() {
    let mut h = Harness::new(TASK);
    h.state.set_caret(TASK.len());
    let layout = h.layout();
    let token = "@sched(2026-12-13)";
    let start = find(TASK, token);
    let run = pill_runs(&layout, 0)
        .into_iter()
        .find(|run| run.range.start == start)
        .expect("sched pill");
    let raw_width = token.chars().count() as f32 * BODY_W;
    assert!(
        run.width < raw_width,
        "the formatted pill is narrower than its raw text"
    );
    let y = layout.lines()[0].y + LINE_H * 0.5;

    let mut inside = Harness::new(TASK);
    inside.state.set_caret(TASK.len());
    inside.clicks((run.x + run.width - 0.5, y), 2);
    assert_eq!(inside.selected(), token);

    let just_past = run.x + run.width + 0.5;
    assert!(just_past < run.x + raw_width);
    h.clicks((just_past, y), 2);
    assert_ne!(h.selected(), token);
    assert_eq!(h.selected(), " ");
}

#[test]
fn checkboxes_toggle_on_every_press_and_never_select_or_reveal() {
    let mut h = Harness::new(TASK);
    h.state.set_caret(TASK.len());
    let layout = h.layout();
    let checkbox = layout.lines()[0]
        .runs
        .iter()
        .find(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
        .expect("checkbox")
        .clone();
    let point = (
        checkbox.x + checkbox.width * 0.5,
        layout.lines()[0].y + LINE_H * 0.5,
    );
    let before = h.state.selection();
    for count in 1..=3 {
        assert_eq!(
            h.press(point, count, false),
            PressOutcome::Task {
                command: TaskCommand::Toggle,
                offset: checkbox.range.start
            },
            "press {count}"
        );
        assert_eq!(h.state.selection(), before, "press {count}");
        assert!(h.layout().revealed().is_empty(), "press {count}");
        assert_eq!(h.mouse.unit(), None);
    }
    let layout = h.layout();
    let outcome = h.mouse.press(
        Press {
            x: point.0,
            y: point.1,
            click_count: 2,
            shift: false,
            alt: true,
        },
        &mut h.state,
        &mut h.vim,
        &layout,
    );
    assert_eq!(
        outcome,
        PressOutcome::Task {
            command: TaskCommand::Cancel,
            offset: checkbox.range.start
        }
    );
    assert!(!h.drag((point.0 + 200.0, point.1)));
    assert_eq!(h.state.selection(), before);
}

#[test]
fn a_double_click_after_a_checkbox_press_does_not_reuse_a_stale_target() {
    let text = "- [ ] alpha beta\n";
    let mut h = Harness::new(text);
    h.state.set_caret(text.len());
    h.clicks(h.at(find(text, "beta"), 0.5), 1);
    let layout = h.layout();
    let checkbox = layout.lines()[0]
        .runs
        .iter()
        .find(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
        .expect("checkbox")
        .clone();
    let cb = (checkbox.x + 1.0, layout.lines()[0].y + 5.0);
    assert!(matches!(h.press(cb, 1, false), PressOutcome::Task { .. }));
    let alpha = h.at(find(text, "alpha"), 0.5);
    assert_eq!(h.press(alpha, 2, false), PressOutcome::Selected);
    assert_eq!(h.selected(), "alpha");
}

fn vim_selection(h: &Harness) -> (Mode, SelectionKind) {
    (h.vim.mode(), h.state.selection().kind)
}

#[test]
fn vim_double_click_from_normal_enters_charwise_visual_on_the_word() {
    let text = "keep foo_bar here\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "foo_bar") + 3, 0.5), 2);
    assert_eq!(
        vim_selection(&h),
        (
            Mode::Visual(VisualKind::Char),
            SelectionKind::Visual(VisualKind::Char)
        )
    );
    assert_eq!(h.selected(), "foo_bar");
    assert_eq!(h.vim.mode_label(), "VISUAL");
    h.key('d');
    assert_eq!(h.state.text(), "keep  here\n");
    assert_eq!(h.vim.mode(), Mode::Normal);
}

#[test]
fn vim_double_click_then_y_and_c_act_on_the_word() {
    let text = "keep word here\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.key('y');
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert_eq!(h.state.text(), text);
    h.key('P');
    assert_eq!(h.state.text(), "keep wordword here\n");

    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "word") + 3, 0.5), 2);
    h.key('c');
    assert_eq!(h.vim.mode(), Mode::Insert);
    h.text("line");
    assert_eq!(h.state.text(), "keep line here\n");
}

#[test]
fn vim_triple_click_from_normal_enters_linewise_visual() {
    let text = "one\ntwo two\nthree\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "two") + 5, 0.5), 3);
    assert_eq!(
        vim_selection(&h),
        (
            Mode::Visual(VisualKind::Line),
            SelectionKind::Visual(VisualKind::Line)
        )
    );
    assert_eq!(h.selected(), "two two\n");
    assert_eq!(h.vim.mode_label(), "V-LINE");
    h.key('d');
    assert_eq!(h.state.text(), "one\nthree\n");
}

#[test]
fn vim_visual_drag_and_shift_click_extend_by_units() {
    let text = "one two three four\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "three") + 1, 0.5), 2);
    assert!(h.drag(h.at(1, 0.5)));
    assert_eq!(h.selected(), "one two three");
    assert_eq!(
        h.state.selection().kind,
        SelectionKind::Visual(VisualKind::Char)
    );
    h.press(h.at(find(text, "four") + 2, 0.5), 1, true);
    assert_eq!(h.selected(), "three four");
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Char));

    let text = "aa\nbb\ncc\ndd\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(4, 0.5), 3);
    assert!(h.drag(h.at(10, 0.5)));
    assert_eq!(h.selected(), "bb\ncc\ndd\n");
    assert!(h.drag(h.at(0, 0.5)));
    assert_eq!(h.selected(), "aa\nbb\n");
    h.key('d');
    assert_eq!(h.state.text(), "cc\ndd\n");
}

#[test]
fn vim_double_click_from_operator_pending_cancels_the_operator() {
    let text = "one two\n";
    let mut h = Harness::vim(text);
    h.key('d');
    assert_eq!(h.vim.mode(), Mode::OperatorPending);
    h.clicks(h.at(5, 0.5), 2);
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Char));
    assert_eq!(h.selected(), "two");
    assert_eq!(h.state.text(), text);
}

#[test]
fn vim_insert_double_click_is_a_native_selection_that_typing_replaces() {
    let text = "keep word here\n";
    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    assert_eq!(vim_selection(&h), (Mode::Insert, SelectionKind::Exclusive));
    assert_eq!(h.selected(), "word");
    h.text("text");
    assert_eq!(h.state.text(), "keep text here\n");
    assert_eq!(h.vim.mode(), Mode::Insert);
    h.text("!");
    assert_eq!(h.state.text(), "keep text! here\n");

    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.named(KeyCode::Backspace);
    assert_eq!(h.state.text(), "keep  here\n");
    assert_eq!(h.vim.mode(), Mode::Insert);
    assert_eq!(h.state.selection(), exclusive(5, 5));
    h.named(KeyCode::Backspace);
    assert_eq!(h.state.text(), "keep here\n");

    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "here"), 0.5), 3);
    assert_eq!(h.selected(), text);
    h.named(KeyCode::Enter);
    assert_eq!(h.state.text(), "\n");
    assert_eq!(h.vim.mode(), Mode::Insert);
}

#[test]
fn vim_insert_typing_replaces_the_selection_as_one_undo_step() {
    let text = "keep word here\n";
    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.text("x");
    h.named(KeyCode::Esc);
    assert_eq!(h.state.text(), "keep x here\n");
    h.key('u');
    assert_eq!(h.state.text(), text);
}

#[test]
fn vim_single_click_in_visual_returns_to_normal_with_the_caret_at_the_click() {
    let text = "one two three\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "two"), 0.5), 2);
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Char));
    let three = find(text, "three") + 2;
    h.clicks(h.at(three, 0.5), 1);
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert_eq!(h.vim.mode_label(), "NORMAL");
    assert_eq!(h.state.selection(), Selection::caret(three));
    h.key('x');
    assert_eq!(h.state.text(), "one two thee\n");

    let mut h = Harness::vim(text);
    h.key('V');
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Line));
    h.clicks(h.at(1, 0.5), 1);
    assert_eq!(h.vim.mode(), Mode::Normal);
    assert_eq!(h.state.selection(), Selection::caret(1));

    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(5, 0.5), 1);
    assert_eq!(h.vim.mode(), Mode::Insert);
    assert_eq!(h.state.selection(), Selection::caret(5));
}

#[test]
fn vim_shift_click_in_visual_extends_the_visual_selection() {
    let text = "one two three\n";
    let mut h = Harness::vim(text);
    h.key('v');
    h.key('l');
    h.press(h.at(find(text, "three") + 1, 0.5), 1, true);
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Char));
    assert_eq!(
        h.state.selection().kind,
        SelectionKind::Visual(VisualKind::Char)
    );
    assert_eq!(h.selected(), "one two th");
    h.key('d');
    assert_eq!(h.state.text(), "ree\n");
}

#[test]
fn vim_replace_typing_over_a_mouse_selection_switches_to_insert() {
    let text = "keep word here\n";
    let mut h = Harness::vim(text);
    h.key('R');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    assert_eq!(vim_selection(&h), (Mode::Replace, SelectionKind::Exclusive));
    assert_eq!(h.selected(), "word");
    h.key('x');
    assert_eq!(h.state.text(), "keep x here\n");
    assert_eq!(h.vim.mode(), Mode::Insert);
    assert_eq!(h.vim.mode_label(), "INSERT");
    assert_eq!(h.state.selection(), exclusive(6, 6));
    h.key('y');
    assert_eq!(h.state.text(), "keep xy here\n");
    h.named(KeyCode::Esc);
    assert_eq!(h.vim.mode(), Mode::Normal);
    h.key('u');
    assert_eq!(h.state.text(), text);

    let mut h = Harness::vim(text);
    h.key('R');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.key('h');
    h.key('i');
    assert_eq!(h.state.text(), "keep hi here\n");
    assert_eq!(h.vim.mode(), Mode::Insert);

    let mut h = Harness::vim(text);
    h.key('R');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.named(KeyCode::Backspace);
    assert_eq!(h.state.text(), "keep  here\n");
    assert_eq!(h.vim.mode(), Mode::Insert);
}

fn unnamed(h: &Harness) -> Option<(String, bool)> {
    h.vim
        .engine()
        .registers()
        .unnamed()
        .map(|content| (content.text.clone(), content.linewise))
}

#[test]
fn typing_over_a_mouse_selection_in_insert_or_replace_keeps_the_unnamed_register() {
    let text = "alpha beta gamma\n";
    for mode in ['i', 'R'] {
        let mut h = Harness::vim(text);
        h.key('y');
        h.key('i');
        h.key('w');
        assert_eq!(unnamed(&h), Some(("alpha".to_owned(), false)));
        h.key(mode);
        h.clicks(h.at(find(text, "gamma") + 2, 0.5), 2);
        assert_eq!(h.selected(), "gamma");
        h.key('x');
        h.named(KeyCode::Esc);
        assert_eq!(h.state.text(), "alpha beta x\n", "mode {mode}");
        assert_eq!(
            unnamed(&h),
            Some(("alpha".to_owned(), false)),
            "mode {mode}"
        );
        h.key('p');
        assert_eq!(h.state.text(), "alpha beta xalpha\n", "mode {mode}");
    }
}

#[test]
fn double_click_from_normal_then_c_writes_the_word_to_the_unnamed_register() {
    let text = "alpha beta gamma\n";
    let mut h = Harness::vim(text);
    h.key('y');
    h.key('i');
    h.key('w');
    h.clicks(h.at(find(text, "beta") + 1, 0.5), 2);
    assert_eq!(h.vim.mode(), Mode::Visual(VisualKind::Char));
    h.key('c');
    assert_eq!(h.vim.mode(), Mode::Insert);
    assert_eq!(unnamed(&h), Some(("beta".to_owned(), false)));
    h.text("x");
    h.named(KeyCode::Esc);
    h.key('0');
    h.key('P');
    assert_eq!(h.state.text(), "betaalpha x gamma\n");
}

#[test]
fn double_click_on_emoji_selects_the_emoji_run_whole() {
    let family = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
    let thumbs = "\u{1f44d}\u{1f3fd}";
    let keycap = "1\u{fe0f}\u{20e3}";
    let flag = "\u{1f1eb}\u{1f1f7}";
    let text = format!("hi{family}{thumbs}! a{keycap}b {flag}.\n");
    let mut h = Harness::new(&text);
    h.clicks(h.at(find(&text, thumbs), 0.5), 2);
    assert_eq!(h.selected(), format!("{family}{thumbs}"));
    let mut h = Harness::new(&text);
    h.clicks(h.at(find(&text, keycap), 0.5), 2);
    assert_eq!(h.selected(), keycap);
    let mut h = Harness::new(&text);
    h.clicks(h.at(find(&text, flag), 0.5), 2);
    assert_eq!(h.selected(), flag);
    let mut h = Harness::new(&text);
    h.clicks(h.at(0, 0.5), 2);
    assert_eq!(h.selected(), "hi");
}

fn shifted(code: KeyCode) -> Key {
    Key::new(
        code,
        Modifiers {
            shift: true,
            ..Modifiers::NONE
        },
    )
    .expect("a shifted named key is valid")
}

#[test]
fn shifted_editing_keys_replace_a_mouse_selection_in_insert_and_replace() {
    let text = "keep word here\n";
    let cases = [
        ('i', KeyCode::Enter, "keep \n here\n"),
        ('i', KeyCode::Tab, "keep      here\n"),
        ('i', KeyCode::Backspace, "keep  here\n"),
        ('i', KeyCode::Delete, "keep  here\n"),
        ('R', KeyCode::Tab, "keep \t here\n"),
        ('R', KeyCode::Backspace, "keep  here\n"),
    ];
    for (entry, code, want) in cases {
        let mut h = Harness::vim(text);
        h.key(entry);
        h.clicks(h.at(find(text, "word"), 0.5), 2);
        let layout = h.layout();
        let report = h
            .vim
            .step(Input::Key(shifted(code)), &mut h.state, &layout, &[]);
        assert!(report.consumed, "{entry} {code:?}");
        assert_eq!(h.state.text(), want, "{entry} {code:?}");
    }
}

const PLAIN_TASK: &str = "- [ ] plain task\nsecond line here\n";

fn checkbox_point(h: &Harness) -> ((f32, f32), usize) {
    let layout = h.layout();
    let checkbox = layout.lines()[0]
        .runs
        .iter()
        .find(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
        .expect("checkbox")
        .clone();
    (
        (
            checkbox.x + checkbox.width * 0.5,
            layout.lines()[0].y + LINE_H * 0.5,
        ),
        checkbox.range.start,
    )
}

fn press_checkbox(h: &mut Harness) {
    let (point, offset) = checkbox_point(h);
    let outcome = h.press(point, 1, false);
    assert_eq!(
        outcome,
        PressOutcome::Task {
            command: TaskCommand::Toggle,
            offset
        }
    );
    let result = h
        .vim
        .registry()
        .execute_task_at(TaskCommand::Toggle, offset, &mut h.state);
    h.vim.notify_edited(&result.applied);
}

#[test]
fn vim_checkbox_press_in_normal_and_insert_toggles_without_selecting_or_revealing() {
    for entry in [None, Some('i')] {
        let mut h = Harness::vim(PLAIN_TASK);
        h.state.set_caret(PLAIN_TASK.len());
        if let Some(key) = entry {
            h.key(key);
        }
        let mode = h.vim.mode();
        let before = h.state.selection();
        press_checkbox(&mut h);
        assert!(h.state.text().starts_with("- [x] plain"), "{entry:?}");
        assert_eq!(h.vim.mode(), mode, "{entry:?}");
        assert_eq!(h.state.selection(), before, "{entry:?}");
        assert!(h.layout().revealed().is_empty(), "{entry:?}");
        assert_eq!(h.mouse.unit(), None);
    }
}

#[test]
fn vim_checkbox_press_in_visual_toggles_and_returns_to_normal_at_the_visual_head() {
    let second = find(PLAIN_TASK, "second") + 2;
    for entry in ['v', 'V'] {
        let mut h = Harness::vim(PLAIN_TASK);
        h.state.set_caret(second);
        h.key(entry);
        h.key('l');
        let head = h.state.selection().head;
        press_checkbox(&mut h);
        assert!(h.state.text().starts_with("- [x] plain"), "{entry}");
        assert_eq!(h.vim.mode(), Mode::Normal, "{entry}");
        assert_eq!(h.state.selection(), Selection::caret(head), "{entry}");
        assert!(h.layout().revealed().is_empty(), "{entry}");
    }
}

fn dot(h: &mut Harness, at: usize) {
    h.state.set_caret(at);
    h.key('.');
}

#[test]
fn dot_repeat_after_typing_over_a_selection_replaces_the_same_extent() {
    let text = "keep word here\nkeep word here\n";
    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.text("text");
    h.named(KeyCode::Esc);
    for key in ['j', '0', 'w', '.'] {
        h.key(key);
    }
    assert_eq!(h.state.text(), "keep text here\nkeep text here\n");
    h.key('u');
    assert_eq!(h.state.text(), "keep text here\nkeep word here\n");

    let mut h = Harness::vim(text);
    h.key('R');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.text("t");
    h.text("e");
    h.text("x");
    h.text("t");
    h.named(KeyCode::Esc);
    assert_eq!(h.state.text(), "keep text here\nkeep word here\n");
    for key in ['j', '0', 'w', '.'] {
        h.key(key);
    }
    assert_eq!(h.state.text(), "keep text here\nkeep text here\n");
    h.key('u');
    assert_eq!(h.state.text(), "keep text here\nkeep word here\n");
}

#[test]
fn dot_repeat_over_a_multi_line_selection_keeps_the_line_shape() {
    let text = "aaaa bbbb\ncccc dddd\neeee ffff\ngggg hhhh\n";
    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "bbbb"), 0.5), 2);
    assert!(h.drag(h.at(find(text, "cccc"), 0.5)));
    assert_eq!(h.selected(), "bbbb\ncccc");
    h.text("Z");
    h.named(KeyCode::Esc);
    let after = "aaaa Z dddd\neeee ffff\ngggg hhhh\n";
    assert_eq!(h.state.text(), after);
    dot(&mut h, find(after, "ffff"));
    assert_eq!(h.state.text(), "aaaa Z dddd\neeee Z hhhh\n");

    let text = "keep two\nnext\nlast\n";
    let mut h = Harness::vim(text);
    h.key('R');
    h.clicks(h.at(1, 0.5), 3);
    assert_eq!(h.selected(), "keep two\n");
    h.text("X");
    h.named(KeyCode::Esc);
    assert_eq!(h.state.text(), "Xnext\nlast\n");
    dot(&mut h, find("Xnext\nlast\n", "last"));
    assert_eq!(h.state.text(), "Xnext\nX");
}

#[test]
fn dot_repeat_over_a_selection_clamps_at_the_line_and_buffer_end() {
    let text = "keep word here\nxy\nzz";
    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.text("T");
    h.named(KeyCode::Esc);
    let after = "keep T here\nxy\nzz";
    dot(&mut h, find(after, "xy"));
    assert_eq!(h.state.text(), "keep T here\nT\nzz");
    h.key('u');
    assert_eq!(h.state.text(), after);

    let text = "aaaa bbbb\ncccc\nlast";
    let mut h = Harness::vim(text);
    h.key('i');
    h.clicks(h.at(find(text, "bbbb"), 0.5), 2);
    assert!(h.drag(h.at(find(text, "cccc"), 0.5)));
    h.text("Z");
    h.named(KeyCode::Esc);
    let after = "aaaa Z\nlast";
    assert_eq!(h.state.text(), after);
    dot(&mut h, find(after, "ast"));
    assert_eq!(h.state.text(), "aaaa Z\nlZ");

    let text = "keep word here\nab\n";
    let mut h = Harness::vim(text);
    h.key('R');
    h.clicks(h.at(find(text, "word"), 0.5), 2);
    h.text("1");
    h.text("2");
    h.text("3");
    h.named(KeyCode::Esc);
    let after = "keep 123 here\nab\n";
    assert_eq!(h.state.text(), after);
    dot(&mut h, find(after, "ab"));
    assert_eq!(h.state.text(), "keep 123 here\n123\n");
}

#[test]
fn mouse_selections_leave_the_layout_laws_intact() {
    let text = "# Head **bold** [link](<a.md>) $x^2$\n- [ ] task @due(2026-12-05) #t\n\nplain\n";
    for count in 1..=3 {
        for offset in [2, 9, 18, find(text, "task") + 1, find(text, "plain") + 2] {
            let mut h = Harness::wrapped(text, 90.0);
            let point = h.at(offset, 0.5);
            h.clicks(point, count);
            h.layout();
            h.drag((point.0 + 35.0, point.1 + LINE_H));
            h.layout();
        }
    }
}

#[test]
fn a_selection_range_never_splits_a_grapheme() {
    let text = "go e\u{301}te \u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}! na\u{ef}ve\n";
    let boundaries: Vec<usize> = {
        let h = Harness::new(text);
        let content = h.state.content().expect("editable text has content");
        std::iter::successors(Some(0), |&at| {
            content
                .next_grapheme_boundary(at)
                .expect("a boundary has a next boundary query")
        })
        .collect()
    };
    for start in boundaries.iter().copied().filter(|&b| b < text.len() - 1) {
        let mut h = Harness::new(text);
        h.clicks(h.at(start, 0.5), 2);
        let Range { start: s, end: e } = h.state.selected_range();
        assert!(
            boundaries.contains(&s) && boundaries.contains(&e),
            "{start}"
        );
        assert!(s <= start && start < e, "{start}: {s}..{e}");
    }
}

const EMPHASIS_WORDS: &[(&str, &str, &str)] = &[
    ("x _italic_ y\n", "italic", "italic"),
    ("x __bold__ y\n", "bold", "bold"),
    ("x *star* y\n", "star", "star"),
    ("x _snake_case_ y\n", "case", "snake_case"),
    ("x snake_case y\n", "case", "snake_case"),
    ("x `_code_` y\n", "code", "_code_"),
    ("x ___both___ y\n", "both", "both"),
    ("> _two\n> words_ y\n", "words", "words"),
    ("- **two\n  words** y\n", "words", "words"),
];

#[test]
fn insert_double_click_inside_emphasis_selects_the_word_without_its_delimiters() {
    for &(text, needle, want) in EMPHASIS_WORDS {
        let mut h = Harness::new(text);
        h.clicks(h.at(find(text, needle) + 1, 0.5), 2);
        assert_eq!(h.selected(), want, "{text:?}");
        assert_eq!(h.state.selection().kind, SelectionKind::Exclusive);
    }
}

#[test]
fn vim_double_click_inside_emphasis_selects_the_same_word_as_insert() {
    for &(text, needle, want) in EMPHASIS_WORDS {
        let at = find(text, needle) + 1;
        let mut insert = Harness::new(text);
        insert.clicks(insert.at(at, 0.5), 2);
        let mut normal = Harness::vim(text);
        normal.clicks(normal.at(at, 0.5), 2);
        assert_eq!(
            vim_selection(&normal),
            (
                Mode::Visual(VisualKind::Char),
                SelectionKind::Visual(VisualKind::Char)
            ),
            "{text:?}"
        );
        assert_eq!(normal.selected(), want, "{text:?}");
        assert_eq!(normal.selected(), insert.selected(), "{text:?}");
        let mut vim_insert = Harness::vim(text);
        vim_insert.key('i');
        vim_insert.clicks(vim_insert.at(at, 0.5), 2);
        assert_eq!(vim_insert.selected(), want, "{text:?}");
    }
}

#[test]
fn double_click_drag_and_shift_click_inside_emphasis_extend_by_emphasis_words() {
    let text = "x _two words_ y\n";
    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "two") + 1, 0.5), 2);
    assert_eq!(h.selected(), "two");
    assert!(h.drag(h.at(find(text, "words") + 2, 0.5)));
    assert_eq!(h.state.selection(), exclusive(3, 12));
    assert_eq!(h.selected(), "two words");

    let mut h = Harness::new(text);
    h.clicks(h.at(find(text, "words") + 2, 0.5), 2);
    assert_eq!(
        h.press(h.at(find(text, "two"), 0.5), 1, true),
        PressOutcome::Selected
    );
    assert_eq!(h.state.selection(), exclusive(12, 3));

    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "two") + 1, 0.5), 2);
    assert!(h.drag(h.at(find(text, "words") + 2, 0.5)));
    assert_eq!(h.selected(), "two words");
}

#[test]
fn vim_iw_inside_emphasis_still_takes_the_delimiters_with_the_word() {
    let text = "x _italic_ y\n";
    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "italic") + 2, 0.5), 1);
    h.key('v');
    h.key('i');
    h.key('w');
    assert_eq!(h.selected(), "_italic_");

    let mut h = Harness::vim(text);
    h.clicks(h.at(find(text, "italic") + 2, 0.5), 1);
    h.key('w');
    assert_eq!(h.state.selection().head, find(text, "y"));
}

#[test]
fn double_click_on_the_showcase_word_selection_line_drops_only_emphasis_underscores() {
    let text = include_str!("../../../tests/fixtures/showcase.md");
    let line = find(text, "Word selection: ");
    for (needle, want) in [
        ("italic_,", "italic"),
        ("snake_case_ and", "snake_case"),
        ("snake_case.", "snake_case"),
    ] {
        let mut h = Harness::new(text);
        let at = line + find(&text[line..], needle) + 2;
        h.clicks(h.at(at, 0.5), 2);
        assert_eq!(h.selected(), want, "{needle}");
    }
}
