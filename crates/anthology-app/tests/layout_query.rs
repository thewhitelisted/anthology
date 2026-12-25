use anthology_app::VimLayoutAdapter;
use anthology_app::pill::token_class;
use anthology_layout::{CaretShape, CursorState, Layout, LayoutConfig, MonospaceShaper};
use anthology_parse::parse;
use anthology_text::{Loaded, Selection, SelectionKind, TextBuffer, VisualKind};
use anthology_vim::{LayoutQuery, check_layout};

fn load_buffer(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buf) => buf,
        Loaded::ReadOnly(_) => panic!("test fixture must be valid UTF-8"),
    }
}

fn grapheme_boundaries(buf: &TextBuffer) -> Vec<usize> {
    let mut out = vec![0];
    let mut at = 0;
    while let Some(next) = buf
        .next_grapheme_boundary(at)
        .expect("grapheme boundary is a char boundary")
    {
        out.push(next);
        at = next;
    }
    out
}

fn assert_layout_valid(text: &str, cursor: CursorState, config: LayoutConfig, scroll_y: f32) {
    let buf = load_buffer(text);
    let doc = parse(&buf.text());
    let shaper = MonospaceShaper::default();
    let mut layout = Layout::build(&buf, &doc, cursor, &shaper, config, token_class);
    layout.scroll_to_y(scroll_y);
    let adapter = VimLayoutAdapter::new(&layout);
    let result = check_layout(&adapter, &buf, &doc);
    assert_eq!(
        result,
        Ok(()),
        "check_layout failed for cursor={cursor:?}, config={config:?}, scroll_y={scroll_y}, text={text:?}"
    );
}

#[test]
fn check_layout_passes_for_empty_and_edge_documents() {
    let cases = [
        "",
        "\n",
        "\r\n",
        "hello",
        "hello\n",
        "hello\r\nworld\r\n",
        "a\n\nb\n",
        "cafe\u{0301} 👨‍👩‍👧‍👦 日本語\n",
    ];
    for text in cases {
        let buf = load_buffer(text);
        for boundary in grapheme_boundaries(&buf) {
            for shape in [CaretShape::Bar, CaretShape::Block] {
                let cursor = CursorState::new(Selection::caret(boundary), shape);
                assert_layout_valid(text, cursor, LayoutConfig::default(), 0.0);
                assert_layout_valid(
                    text,
                    cursor,
                    LayoutConfig {
                        max_width: Some(48.0),
                        viewport_height: 40.0,
                    },
                    0.0,
                );
            }
        }
    }
}

#[test]
fn check_layout_passes_for_rich_markdown_across_every_caret_stop_and_wrap_width() {
    let note = "\
---
tags: [a, b]
aliases: [Demo]
---
# Heading One

Paragraph with `inline code`, [a link](target.md), and $x^2 + y^2 = z^2$ inline math.

- [ ] Open task @due(2026-12-15) !high #work
- [x] Done task

$$
a + b = c
$$

> Blockquote line with `code` and a very long wrapped sentence that forces soft wrapping.
";
    let buf = load_buffer(note);
    let boundaries = grapheme_boundaries(&buf);
    let configs = [
        LayoutConfig {
            max_width: None,
            viewport_height: 600.0,
        },
        LayoutConfig {
            max_width: Some(160.0),
            viewport_height: 80.0,
        },
        LayoutConfig {
            max_width: Some(64.0),
            viewport_height: 40.0,
        },
    ];

    for config in configs {
        for &offset in boundaries.iter().step_by(3) {
            for shape in [CaretShape::Bar, CaretShape::Block] {
                assert_layout_valid(
                    note,
                    CursorState::new(Selection::caret(offset), shape),
                    config,
                    0.0,
                );
            }
        }
        assert_layout_valid(note, CursorState::bar(0), config, 120.0);
        assert_layout_valid(note, CursorState::block(note.len()), config, 10_000.0);
    }
}

#[test]
fn check_layout_passes_for_visual_and_exclusive_selections() {
    let note = "# Title\n\nSome `code` and [link](a.md) and $x$ here.\nSecond line with text.\n";
    let buf = load_buffer(note);
    let boundaries = grapheme_boundaries(&buf);
    let mid = boundaries[boundaries.len() / 2];
    let end = *boundaries.last().expect("at least one boundary");

    let selections = [
        Selection {
            anchor: 0,
            head: mid,
            kind: SelectionKind::Exclusive,
        },
        Selection {
            anchor: mid,
            head: 0,
            kind: SelectionKind::Exclusive,
        },
        Selection {
            anchor: 2,
            head: mid,
            kind: SelectionKind::Visual(VisualKind::Char),
        },
        Selection {
            anchor: 0,
            head: end,
            kind: SelectionKind::Visual(VisualKind::Line),
        },
        Selection {
            anchor: 2,
            head: mid,
            kind: SelectionKind::Visual(VisualKind::Block { to_line_end: false }),
        },
        Selection {
            anchor: 2,
            head: mid,
            kind: SelectionKind::Visual(VisualKind::Block { to_line_end: true }),
        },
    ];

    for selection in selections {
        let cursor = CursorState::new(selection, CaretShape::Block);
        assert_layout_valid(
            note,
            cursor,
            LayoutConfig {
                max_width: Some(120.0),
                viewport_height: 60.0,
            },
            0.0,
        );
    }
}

#[test]
fn adapter_exposes_visual_line_navigation_and_revealed_ranges() {
    let text = "hello `world` and more words to wrap across multiple visual lines";
    let buf = load_buffer(text);
    let doc = parse(&buf.text());
    let shaper = MonospaceShaper::default();
    let code_inner = text.find("world").expect("world present");
    let layout = Layout::build(
        &buf,
        &doc,
        CursorState::bar(code_inner),
        &shaper,
        LayoutConfig {
            max_width: Some(120.0),
            viewport_height: 40.0,
        },
        token_class,
    );

    let adapter = VimLayoutAdapter::new(&layout);
    assert_eq!(check_layout(&adapter, &buf, &doc), Ok(()));

    let first = adapter.visual_line_at(0);
    assert_eq!(adapter.visual_line_above(first), None);
    let second = adapter
        .visual_line_below(first)
        .expect("narrow max_width wraps into at least two visual lines");
    assert_eq!(adapter.visual_line_above(second), Some(first));

    let revealed = adapter.revealed();
    assert_eq!(revealed.len(), 1);
    assert_eq!(&text[revealed[0].clone()], "`world`");
}
