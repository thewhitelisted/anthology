use std::sync::Arc;

use anthology_app::{EditorState, EditorTheme, EditorView, GpuiTextShaper, NoteView};
use anthology_layout::{RunKind, RunStyle};
use gpui::{Entity, TestAppContext, VisualContext, VisualTestContext, px, size};
use jiff::civil::Date;

const LONG: &str = "let total = first_value + second_value * 42;";
const WIDE: &str = "fn join(a: &str, b: &str) -> String { format!(\"{a}{b}\") } // joins two strings into one and returns the joined string to the caller";
const TABBED: &str = "\tif ready {\treturn 1; }";

fn note() -> String {
    format!("Text with `inline` code\n\n```rust\n{LONG}\n{WIDE}\n{TABBED}\n```\n\n    indented\n")
}

fn open(cx: &mut TestAppContext, font_size: f32) -> (Entity<EditorView>, &mut VisualTestContext) {
    let (view, cx) = cx.add_window_view(|_, cx| {
        let mut view = EditorView::new(NoteView::open(EditorState::from_text(note())), cx);
        view.set_theme(EditorTheme::light().with_body_font_size(font_size), cx);
        view
    });
    let handle = cx.window_handle();
    cx.simulate_window_resize(handle, size(px(720.0), px(900.0)));
    cx.run_until_parked();
    (view, cx)
}

fn set_font_size(view: &Entity<EditorView>, cx: &mut VisualTestContext, font_size: f32) {
    view.update(cx, |view, cx| {
        view.set_theme(EditorTheme::light().with_body_font_size(font_size), cx);
    });
    cx.update(|window, _| window.refresh());
    cx.run_until_parked();
}

fn assert_caret_follows_painted_code(view: &Entity<EditorView>, cx: &mut VisualTestContext) {
    let text = note();
    cx.update(|window, cx| {
        let view = view.read(cx);
        let layout = view.last_layout().expect("painted layout");
        let size = view.theme().body_font_size;
        let shaper = GpuiTextShaper::with_caches(
            window.text_system().clone(),
            view.theme().clone(),
            Date::constant(2026, 12, 31),
            view.math_cache().clone(),
            Arc::clone(view.shaped_line_cache()),
        );
        let mut checked = 0;
        for line in layout.lines() {
            if !line.block_style.in_fenced_code {
                continue;
            }
            for run in &line.runs {
                let RunKind::Text(style) = run.kind else {
                    continue;
                };
                if style == RunStyle::SyntaxRevealed {
                    continue;
                }
                let slice = &text[run.range.clone()];
                let painted = shaper.shape_code_line(slice);
                let painted_right = run.x + f32::from(painted.width);
                assert!(
                    (painted_right - (run.x + run.width)).abs() < 0.01,
                    "size {size}: {slice:?} is painted to {painted_right}, the caret stops at {}",
                    run.x + run.width
                );
                assert!(
                    f32::from(painted.ascent + painted.descent) <= line.height,
                    "size {size}: {slice:?} is taller than its line"
                );
                if !slice.contains('\t') {
                    for (index, _) in slice.char_indices() {
                        let offset = run.range.start + index;
                        let caret = layout.x_of(offset);
                        let glyph = run.x + f32::from(painted.x_for_index(index));
                        assert!(
                            (caret - glyph).abs() < 0.01,
                            "size {size}: character {index} of {slice:?} is at {glyph}, its caret at {caret}"
                        );
                        assert_eq!(layout.offset_at_x(line.range, glyph + 0.1), offset);
                    }
                }
                checked += 1;
            }
        }
        assert!(checked > 3, "the long line wraps: {checked} runs");
    });
}

#[gpui::test]
fn the_caret_sits_on_its_character_in_a_code_block_at_the_default_size(cx: &mut TestAppContext) {
    let (view, cx) = open(cx, 17.0);
    assert_caret_follows_painted_code(&view, cx);
}

#[gpui::test]
fn the_caret_sits_on_its_character_in_a_code_block_at_a_large_size(cx: &mut TestAppContext) {
    let (view, cx) = open(cx, 28.0);
    assert_caret_follows_painted_code(&view, cx);
}

#[gpui::test]
fn the_caret_sits_on_its_character_after_the_font_size_changes(cx: &mut TestAppContext) {
    let (view, cx) = open(cx, 17.0);
    for font_size in [28.0, 12.0, 17.0] {
        set_font_size(&view, cx, font_size);
        assert_caret_follows_painted_code(&view, cx);
    }
}

#[gpui::test]
fn code_blocks_take_their_size_from_the_design_tokens_and_scale_with_zoom(cx: &mut TestAppContext) {
    let tokens: serde_json::Value =
        serde_json::from_str(include_str!("../tokens.json")).expect("tokens.json");
    let token = tokens
        .pointer("/type/code_block/size")
        .and_then(serde_json::Value::as_f64)
        .expect("code block size") as f32;
    let (view, cx) = open(cx, 17.0);
    for (font_size, want) in [(17.0, token), (28.0, token * 28.0 / 17.0)] {
        set_font_size(&view, cx, font_size);
        cx.update(|window, cx| {
            let view = view.read(cx);
            let shaper = GpuiTextShaper::new(
                window.text_system().clone(),
                view.theme().clone(),
                Date::constant(2026, 12, 31),
            );
            let painted = f32::from(shaper.shape_code_line(LONG).font_size);
            assert!((painted - want).abs() < 0.01, "{painted} instead of {want}");
        });
    }
}
