use anthology_layout::{
    BoxKind, BoxSize, CursorState, InlineBoxKind, Layout, LayoutConfig, LineMetrics,
    MonospaceShaper, RunKind, RunStyle, TextShaper, TokenClass,
};
use anthology_parse::parse;
use anthology_text::{Loaded, TextBuffer};

fn buffer(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

struct FixedImageShaper {
    base: MonospaceShaper,
    image_size: BoxSize,
}

impl TextShaper for FixedImageShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        self.base.measure_grapheme(cluster, style)
    }

    fn line_metrics(&self, style: RunStyle) -> LineMetrics {
        self.base.line_metrics(style)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::Image { .. } => self.image_size,
            other => self.base.measure_box(other),
        }
    }
}

fn plain_classifier(_: &str) -> TokenClass {
    TokenClass::Plain
}

#[test]
fn collapsed_image_reserves_box_height_and_reveals_when_caret_enters_line() {
    let source = "Above\n![diagram](attachments/diagram.png)\nBelow";
    let content = buffer(source);
    let doc = parse(source);
    let shaper = FixedImageShaper {
        base: MonospaceShaper::new(8.0, 20.0),
        image_size: BoxSize::new(320.0, 240.0),
    };
    let config = LayoutConfig {
        max_width: Some(640.0),
        viewport_height: 800.0,
    };

    let collapsed = Layout::build(
        &content,
        &doc,
        CursorState::bar(0),
        &shaper,
        config,
        plain_classifier,
    );
    let img_line = collapsed
        .lines()
        .iter()
        .find(|line| line.logical_line == 1)
        .expect("image line");
    assert_eq!(img_line.height, 240.0);
    assert!(img_line.runs.iter().any(|run| matches!(
        &run.kind,
        RunKind::InlineBox(BoxKind::Image { alt, target })
            if alt == "diagram" && target == "attachments/diagram.png"
    )));

    let line1_start = source.find("![").expect("image start");
    let revealed = Layout::build(
        &content,
        &doc,
        CursorState::bar(line1_start),
        &shaper,
        config,
        plain_classifier,
    );
    let revealed_line = revealed
        .lines()
        .iter()
        .find(|line| line.logical_line == 1)
        .expect("revealed line");
    assert_eq!(revealed_line.height, 20.0);
    assert!(
        !revealed_line
            .runs
            .iter()
            .any(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::Image { .. })))
    );
    assert!(
        revealed_line
            .runs
            .iter()
            .any(|run| matches!(run.kind, RunKind::Text(RunStyle::SyntaxRevealed)))
    );

    let source_layout = Layout::build_source(&content, &doc, CursorState::bar(0), &shaper, config);
    let source_line = source_layout
        .lines()
        .iter()
        .find(|line| line.logical_line == 1)
        .expect("source line");
    assert_eq!(source_line.height, 20.0);
    assert!(
        !source_line
            .runs
            .iter()
            .any(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::Image { .. })))
    );
}

#[test]
fn caret_anywhere_on_image_line_reveals_raw_markdown() {
    let source = "Intro ![alt](pic.png) outro\nSecond line";
    let content = buffer(source);
    let doc = parse(source);
    let shaper = FixedImageShaper {
        base: MonospaceShaper::new(8.0, 20.0),
        image_size: BoxSize::new(200.0, 150.0),
    };
    let config = LayoutConfig {
        max_width: Some(640.0),
        viewport_height: 800.0,
    };

    let away = Layout::build(
        &content,
        &doc,
        CursorState::bar(source.len()),
        &shaper,
        config,
        plain_classifier,
    );
    assert_eq!(away.lines()[0].height, 150.0);

    let same_line_start = Layout::build(
        &content,
        &doc,
        CursorState::bar(0),
        &shaper,
        config,
        plain_classifier,
    );
    assert_eq!(same_line_start.lines()[0].height, 20.0);
    assert!(
        !same_line_start.lines()[0]
            .runs
            .iter()
            .any(|run| matches!(run.kind, RunKind::InlineBox(BoxKind::Image { .. })))
    );
}
