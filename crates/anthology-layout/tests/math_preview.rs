use anthology_layout::{
    BoxKind, BoxSize, CursorState, Layout, LayoutConfig, LineMetrics, MathErrorInfo, MathMeasure,
    MonospaceShaper, RunKind, RunStyle, TextShaper, TokenClass,
};
use anthology_parse::parse;
use anthology_text::{Loaded, TextBuffer};

fn plain_tokens(_: &str) -> TokenClass {
    TokenClass::Plain
}

fn buffer(src: &str) -> TextBuffer {
    match TextBuffer::load(src.as_bytes().to_vec()) {
        Loaded::Editable(buf) => buf,
        Loaded::ReadOnly(_) => panic!("valid utf-8"),
    }
}

struct FakeMathShaper {
    base: MonospaceShaper,
}

impl FakeMathShaper {
    fn new() -> Self {
        Self {
            base: MonospaceShaper::new(10.0, 20.0),
        }
    }
}

impl TextShaper for FakeMathShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        self.base.measure_grapheme(cluster, style)
    }

    fn line_metrics(&self, style: RunStyle) -> LineMetrics {
        self.base.line_metrics(style)
    }

    fn measure_box(&self, kind: anthology_layout::InlineBoxKind<'_>) -> BoxSize {
        self.base.measure_box(kind)
    }

    fn measure_math(&self, tex: &str, display: bool) -> MathMeasure {
        if let Some(pos) = tex.find("\\broken") {
            return MathMeasure::Error(MathErrorInfo {
                message: "unknown command: \\broken".to_owned(),
                tex_range: pos..pos + 7,
            });
        }
        if display {
            BoxSize::new(140.0, 56.0).into_measure()
        } else {
            BoxSize::new(48.0, 26.0).into_measure()
        }
    }
}

trait IntoMeasure {
    fn into_measure(self) -> MathMeasure;
}

impl IntoMeasure for BoxSize {
    fn into_measure(self) -> MathMeasure {
        MathMeasure::Box(self)
    }
}

#[test]
fn inline_and_display_math_use_measurer_sizes_and_toggle_on_cursor_entry_and_exit() {
    let src = "Before $x^2$ after\n\n$$\n\\frac{a}{b}\n$$\n\nTail";
    let buf = buffer(src);
    let doc = parse(src);
    let shaper = FakeMathShaper::new();
    let cfg = LayoutConfig::default();

    let outside = Layout::build(&buf, &doc, CursorState::bar(0), &shaper, cfg, plain_tokens);
    assert!(outside.math_errors().is_empty());

    let inline_run = outside.lines()[0]
        .runs
        .iter()
        .find(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::InlineMath { .. })))
        .expect("inline math box when cursor is outside");
    assert_eq!(inline_run.width, 48.0);
    assert_eq!(outside.lines()[0].height, 26.0);

    let display_line = outside
        .lines()
        .iter()
        .find(|l| {
            l.is_collapsed
                && l.runs
                    .iter()
                    .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::DisplayMath { .. })))
        })
        .expect("collapsed display math box when cursor is outside");
    assert_eq!(display_line.width, 140.0);
    assert_eq!(display_line.height, 56.0);

    let dollar_start = src.find('$').expect("inline dollar");
    let block_on_delim = Layout::build(
        &buf,
        &doc,
        CursorState::block(dollar_start),
        &shaper,
        cfg,
        plain_tokens,
    );
    assert!(
        block_on_delim.lines()[0]
            .runs
            .iter()
            .any(|r| { r.kind == RunKind::Text(RunStyle::MathSource) })
    );
    assert!(
        !block_on_delim.lines()[0]
            .runs
            .iter()
            .any(|r| { matches!(r.kind, RunKind::InlineBox(BoxKind::InlineMath { .. })) })
    );

    let underline_on_close = Layout::build(
        &buf,
        &doc,
        CursorState::underline(dollar_start + 4),
        &shaper,
        cfg,
        plain_tokens,
    );
    assert!(
        underline_on_close.lines()[0]
            .runs
            .iter()
            .any(|r| { r.kind == RunKind::Text(RunStyle::MathSource) })
    );

    let display_offset = src.find("$$").expect("display start") + 3;
    let inside_display = Layout::build(
        &buf,
        &doc,
        CursorState::bar(display_offset),
        &shaper,
        cfg,
        plain_tokens,
    );
    assert!(!inside_display.lines().iter().any(|l| l.is_collapsed));
    assert!(inside_display.lines().iter().any(|l| {
        l.runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::MathSource))
    }));
}

#[test]
fn broken_inline_and_display_math_show_error_styling_only_after_cursor_exits() {
    let src = "Ok $\\broken$ end\n\n$$\n\\broken\n$$\n\nAfter";
    let buf = buffer(src);
    let doc = parse(src);
    let shaper = FakeMathShaper::new();
    let cfg = LayoutConfig::default();

    let inline_inner = src.find("\\broken").expect("inline broken") + 2;
    let while_inside_inline = Layout::build(
        &buf,
        &doc,
        CursorState::bar(inline_inner),
        &shaper,
        cfg,
        plain_tokens,
    );
    assert!(
        !while_inside_inline.lines()[0]
            .runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::MathError))
    );
    assert!(
        while_inside_inline
            .math_errors()
            .iter()
            .all(|err| err.display)
    );

    let after_exit = Layout::build(&buf, &doc, CursorState::bar(0), &shaper, cfg, plain_tokens);
    assert_eq!(after_exit.math_errors().len(), 2);
    assert!(
        after_exit.lines()[0]
            .runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::MathError))
    );
    assert!(
        !after_exit.lines().iter().any(|l| l.is_collapsed),
        "broken display math stays expanded in MathError style rather than collapsing"
    );
    let display_err = after_exit
        .math_errors()
        .iter()
        .find(|err| err.display)
        .expect("display error recorded");
    assert_eq!(display_err.message, "unknown command: \\broken");
    assert_eq!(
        buf.slice(display_err.error_range.clone()).ok().as_deref(),
        Some("\\broken")
    );

    let display_inner = src.rfind("\\broken").expect("display broken") + 1;
    let while_inside_display = Layout::build(
        &buf,
        &doc,
        CursorState::bar(display_inner),
        &shaper,
        cfg,
        plain_tokens,
    );
    assert!(
        while_inside_display
            .math_errors()
            .iter()
            .all(|err| !err.display)
    );
    let display_line = while_inside_display.visual_line_layout_at(display_inner);
    assert!(
        display_line
            .runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::MathSource))
    );
    assert!(
        !display_line
            .runs
            .iter()
            .any(|r| r.kind == RunKind::Text(RunStyle::MathError))
    );
}

#[test]
fn vertical_motion_preserves_goal_x_across_variable_height_math_lines_and_hit_tests_cleanly() {
    let src = "0123456789\n$$\nx^2\n$$\nabcdefghij";
    let buf = buffer(src);
    let doc = parse(src);
    let shaper = FakeMathShaper::new();
    let cfg = LayoutConfig::default();

    let layout = Layout::build(&buf, &doc, CursorState::bar(5), &shaper, cfg, plain_tokens);
    let goal_x = layout.x_of(5);
    assert_eq!(goal_x, 50.0);

    let top = layout.visual_line_at(5);
    let math_line = layout.visual_line_below(top).expect("math line");
    let bottom = layout.visual_line_below(math_line).expect("bottom line");
    assert_eq!(layout.lines()[1].height, 56.0);
    assert_eq!(layout.lines()[2].y, 20.0 + 56.0);

    let landed = layout.offset_at_x(bottom, goal_x);
    assert_eq!(layout.x_of(landed), 50.0);
    assert_eq!(buf.slice(landed..landed + 1).ok().as_deref(), Some("f"));

    let clicked = layout.click_offset_at_point(&buf, &doc, 70.0, 20.0 + 28.0);
    let math_inner = src.find("x^2").expect("x^2");
    assert!(
        (math_inner..=math_inner + 3).contains(&clicked),
        "click inside display math box maps into inner TeX, got {clicked}"
    );
}
