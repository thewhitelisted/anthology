use anthology_app::pill::token_class;
use anthology_app::{CaretRect, caret_rect};
use anthology_layout::{
    BoxSize, CaretShape, CursorState, InlineBoxKind, Layout, LayoutConfig, LineMetrics, RunKind,
    RunStyle, TextShaper,
};
use anthology_parse::parse;
use anthology_text::{Loaded, Selection, SelectionKind, TextBuffer, VisualKind};

const TOLERANCE: f32 = 0.01;

struct ProportionalShaper {
    zoom: f32,
}

impl ProportionalShaper {
    fn style_scale(style: RunStyle) -> f32 {
        match style {
            RunStyle::Heading(1, _) => 1.8,
            RunStyle::Heading(..) => 1.3,
            RunStyle::Code | RunStyle::SyntaxRevealed | RunStyle::ListMarker => 0.84,
            RunStyle::CodeBlock => 0.76,
            RunStyle::PillToken | RunStyle::InvalidToken => 0.7,
            _ => 1.0,
        }
    }
}

impl TextShaper for ProportionalShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        let base = match cluster.chars().next() {
            None | Some('\n' | '\r') => 0.0,
            Some('i' | 'l' | '.' | '|' | '!' | '\'') => 4.5,
            Some(' ' | 't' | 'f') => 5.25,
            Some('\t') => 16.0,
            Some('m' | 'W') => 15.5,
            Some(ch) if u32::from(ch) >= 0x1F000 => 21.0,
            Some(ch) if u32::from(ch) >= 0x3000 => 17.0,
            Some(_) => 9.75,
        };
        base * Self::style_scale(style) * self.zoom
    }

    fn line_metrics(&self, _style: RunStyle) -> LineMetrics {
        LineMetrics::new(28.0 * self.zoom, 22.0 * self.zoom, 6.0 * self.zoom)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        let width = match kind {
            InlineBoxKind::TaskPill { text } => text.len() as f32 * 14.0,
            _ => 60.0,
        };
        BoxSize::new(width * self.zoom, 28.0 * self.zoom)
    }
}

struct Scene {
    buffer: TextBuffer,
    layout: Layout,
    selection: Selection,
    shaper: ProportionalShaper,
}

impl Scene {
    fn new(text: &str, selection: Selection, max_width: Option<f32>, zoom: f32) -> Self {
        let Loaded::Editable(buffer) = TextBuffer::load(text.as_bytes().to_vec()) else {
            panic!("the sample is UTF-8");
        };
        let shaper = ProportionalShaper { zoom };
        let layout = Layout::build(
            &buffer,
            &parse(&buffer.text()),
            CursorState::new(selection, CaretShape::Block),
            &shaper,
            LayoutConfig {
                max_width,
                viewport_height: 400.0,
            },
            token_class,
        );
        Self {
            buffer,
            layout,
            selection,
            shaper,
        }
    }

    fn rect(&self, shape: CaretShape) -> CaretRect {
        caret_rect(&self.layout, &self.shaper, self.selection.head, shape)
    }

    fn style_under_caret(&self) -> Option<RunStyle> {
        let head = self.selection.head;
        self.layout
            .visual_line_layout_at(head)
            .runs
            .iter()
            .find(|run| run.range.contains(&head))
            .and_then(|run| match run.kind {
                RunKind::Text(style) => Some(style),
                _ => None,
            })
    }

    fn cluster(&self) -> String {
        let head = self.selection.head;
        let next = self
            .buffer
            .next_grapheme_boundary(head)
            .expect("the caret is on a boundary")
            .unwrap_or(head);
        self.buffer
            .slice(head..next)
            .expect("the cluster is in the text")
    }
}

fn boundaries(text: &str) -> Vec<usize> {
    let Loaded::Editable(buffer) = TextBuffer::load(text.as_bytes().to_vec()) else {
        panic!("the sample is UTF-8");
    };
    let mut out = vec![0];
    while let Some(next) = buffer
        .next_grapheme_boundary(out[out.len() - 1])
        .expect("each boundary is valid")
    {
        out.push(next);
    }
    out
}

fn assert_close(actual: f32, expected: f32, what: &str) {
    assert!(
        (actual - expected).abs() < TOLERANCE,
        "{what}: {actual} is not {expected}"
    );
}

const SAMPLES: [&str; 9] = [
    "will it fill Wimmm, ill. i\n",
    "# Title will\n\n## ill **bold** i\n\nplain\n",
    "a **will** and *ill* `till` [link](<a b.md>) end\n",
    "cafe\u{301} e\u{301}i 日本語 👨‍👩‍👧‍👦i 🇨🇦.\n",
    "a\tb\til\n",
    "maths $x_i + 1$ and $$y$$ i\n\n$$\nil\n$$\n",
    "```rust\nlet il = 1;\n```\n\n> quoted ill\n",
    "- [ ] task ill @due(2026-12-01) !high #tag i\n- [x] done ill\n",
    "crlf ill\r\n\r\nnext\r\n",
];

#[test]
fn a_block_caret_is_as_wide_as_the_character_under_it() {
    let mut checked = 0;
    for text in SAMPLES {
        for zoom in [0.7, 1.0, 1.6] {
            for max_width in [None, Some(90.0 * zoom), Some(240.0 * zoom)] {
                for offset in boundaries(text) {
                    let scene = Scene::new(text, Selection::caret(offset), max_width, zoom);
                    let cluster = scene.cluster();
                    let Some(style) = scene.style_under_caret() else {
                        assert!(
                            matches!(cluster.as_str(), "" | "\n" | "\r\n"),
                            "{cluster:?} at {offset} of {text:?} is under the caret but not shown as text"
                        );
                        continue;
                    };
                    let expected = scene.shaper.measure_grapheme(&cluster, style);
                    for shape in [CaretShape::Block, CaretShape::Underline] {
                        assert_close(
                            scene.rect(shape).width,
                            expected,
                            &format!(
                                "{shape:?} on {cluster:?} at {offset} of {text:?}, zoom {zoom}, wrap {max_width:?}"
                            ),
                        );
                    }
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 2000, "only {checked} characters were checked");
}

fn block_width(text: &str, offset: usize, max_width: Option<f32>, zoom: f32) -> f32 {
    Scene::new(text, Selection::caret(offset), max_width, zoom)
        .rect(CaretShape::Block)
        .width
}

#[test]
fn narrow_characters_get_a_narrow_block() {
    assert_close(block_width("ill.\n", 0, None, 1.0), 4.5, "i");
    assert_close(block_width("ill.\n", 3, None, 1.0), 4.5, "full stop");
    assert_close(block_width("a b\n", 1, None, 1.0), 5.25, "space");
}

#[test]
fn the_last_character_of_a_wrapped_line_keeps_its_own_width() {
    for (text, max_width) in [("WWWWWW\n", 40.0), ("日本語日本語\n", 40.0)] {
        for offset in boundaries(text.trim_end()).into_iter().rev().skip(1) {
            let scene = Scene::new(text, Selection::caret(offset), Some(max_width), 1.0);
            let line = scene.layout.visual_line_layout_at(offset);
            let rect = scene.rect(CaretShape::Block);
            let expected = scene
                .shaper
                .measure_grapheme(&scene.cluster(), RunStyle::BODY);
            assert!(scene.layout.line_count() > 2, "{text:?} wraps");
            assert_close(rect.width, expected, &format!("{offset} of {text:?}"));
            assert!(
                rect.left + rect.width <= line.width + TOLERANCE,
                "the block at {offset} of {text:?} stays on its line"
            );
        }
    }
}

#[test]
fn a_line_end_gets_the_width_of_a_letter_in_the_style_of_the_line() {
    for zoom in [0.7, 1.0, 1.6] {
        for (text, offset, scale) in [
            ("", 0, 1.0),
            ("\n", 0, 1.0),
            ("ab", 2, 1.0),
            ("ab\ncd\n", 2, 1.0),
            ("ab\r\ncd\r\n", 2, 1.0),
            ("ab\n\ncd\n", 3, 1.0),
            ("ab\n", 3, 1.0),
            ("# ab\n", 4, 1.8),
            ("```\nab\n\ncd\n```\n", 6, 0.76),
            ("```\nab\n\ncd\n```\n", 7, 0.76),
        ] {
            assert_close(
                block_width(text, offset, None, zoom),
                9.75 * scale * zoom,
                &format!("{offset} of {text:?} at zoom {zoom}"),
            );
        }
    }
}

#[test]
fn a_block_before_a_selected_token_leaves_out_the_room_around_the_token() {
    let text = "- [ ] ab @due(2026-12-01) end\n";
    let space = text.find(" @").expect("the sample has a token");
    let selection = Selection {
        anchor: space + 4,
        head: space,
        kind: SelectionKind::Visual(VisualKind::Char),
    };
    let scene = Scene::new(text, selection, None, 1.0);
    let next = scene.layout.x_of(space + 1) - scene.layout.x_of(space);
    assert!(next > 20.0, "the token is centred in the room of its pill");
    assert_close(scene.rect(CaretShape::Block).width, 5.25, "the space");
}

#[test]
fn a_character_without_width_still_shows_a_block() {
    struct ZeroWidth(ProportionalShaper);
    impl TextShaper for ZeroWidth {
        fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
            if cluster == "\u{200b}" {
                return 0.0;
            }
            self.0.measure_grapheme(cluster, style)
        }

        fn line_metrics(&self, style: RunStyle) -> LineMetrics {
            self.0.line_metrics(style)
        }

        fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
            self.0.measure_box(kind)
        }
    }
    let text = "a\u{200b}b\n";
    let Loaded::Editable(buffer) = TextBuffer::load(text.as_bytes().to_vec()) else {
        panic!("the sample is UTF-8");
    };
    let shaper = ZeroWidth(ProportionalShaper { zoom: 1.0 });
    let layout = Layout::build(
        &buffer,
        &parse(text),
        CursorState::block(1),
        &shaper,
        LayoutConfig::default(),
        token_class,
    );
    let rect = caret_rect(&layout, &shaper, 1, CaretShape::Block);
    assert_close(rect.width, 9.75, "a zero-width space");
}
