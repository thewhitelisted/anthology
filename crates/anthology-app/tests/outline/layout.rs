use anthology_app::{OutlineRow, SYSTEM_UI_MEDIUM, ToggleSidebar};
use gpui::{Font, FontWeight, TextRun, font};

use super::*;

const SECTIONS: &str = concat!(
    "# Designing a local-first notes app\n\nIntro.\n\n## The short version\n\nBody.\n\n",
    "## Why local-first\n\n### What we give up by leaving the server behind\n\nBody.\n\n",
    "#### Deeper still\n\n## Sync without a server\n\n",
    "## Writing back safely while another editor has the note open\n\n",
    "### Locate, then replace\n\n## Search\n\n## Open questions\n\nEnd.\n",
);

struct Ink {
    left: f32,
    right: f32,
    top: f32,
    bottom: f32,
}

fn line_ink(
    window: &Window,
    row: Bounds<Pixels>,
    line: &str,
    at: usize,
    weight: FontWeight,
) -> Ink {
    let row_font = Font {
        weight,
        ..font(".SystemUIFont")
    };
    let size = px(11.5);
    let system = window.text_system();
    let shaped = system.shape_line(
        line.to_owned().into(),
        size,
        &[TextRun {
            len: line.len(),
            font: row_font.clone(),
            color: gpui::black(),
            background_color: None,
            underline: None,
            strikethrough: None,
        }],
        None,
    );
    let font_id = system.resolve_font(&row_font);
    let glyph = |ch| {
        system
            .typographic_bounds(font_id, size, ch)
            .expect("glyph bounds")
    };
    let baseline = row.top()
        + px(4.0 + 14.0 * at as f32)
        + (px(14.0) - shaped.ascent - shaped.descent) * 0.5
        + shaped.ascent;
    let visible = || line.chars().filter(|ch| *ch != ' ').map(glyph);
    let (last_at, last) = line.char_indices().next_back().expect("text");
    let above = visible().map(|b| b.bottom()).reduce(Pixels::max);
    let below = visible().map(|b| b.top()).reduce(Pixels::min);
    Ink {
        left: f32::from(row.left() + glyph(line.chars().next().expect("text")).left()),
        right: f32::from(row.left() + shaped.x_for_index(last_at) + glyph(last).right()),
        top: f32::from(baseline - above.expect("ink")),
        bottom: f32::from(baseline - below.expect("ink")),
    }
}

fn rows(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> Vec<OutlineRow> {
    editor.read_with(cx, |v, _| v.outline_rows().to_vec())
}

fn list_ink(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> Ink {
    let current = repainted_bounds("editor-outline-active-heading", cx);
    let listed = rows(editor, cx);
    let mut lines = Vec::new();
    for (idx, row) in listed.iter().enumerate() {
        let bounds = row_bounds(idx, cx);
        let weight = if current == Some(bounds) {
            SYSTEM_UI_MEDIUM
        } else {
            FontWeight::NORMAL
        };
        for (at, line) in row.lines.iter().enumerate() {
            lines.push(cx.update(|window, _| line_ink(window, bounds, line, at, weight)));
        }
    }
    Ink {
        left: lines.iter().map(|l| l.left).fold(f32::INFINITY, f32::min),
        right: lines.iter().map(|l| l.right).fold(0.0, f32::max),
        top: lines[0].top,
        bottom: lines[lines.len() - 1].bottom,
    }
}

struct Gaps {
    left: f32,
    right: f32,
    above: f32,
    below: f32,
}

fn area_top(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> f32 {
    editor.read_with(cx, |v, _| {
        f32::from(v.last_bounds().expect("canvas").top()) - 28.0
    })
}

fn gaps(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> Gaps {
    let ink = list_ink(editor, cx);
    let top = area_top(editor, cx);
    editor.read_with(cx, |v, _| {
        let pane = v.root_bounds().expect("root");
        let note_text =
            f32::from(v.last_bounds().expect("canvas").left()) + v.content_left_offset();
        Gaps {
            left: ink.left - f32::from(pane.left()),
            right: note_text - ink.right,
            above: ink.top - top,
            below: f32::from(pane.bottom()) - ink.bottom,
        }
    })
}

fn assert_even(editor: &Entity<EditorView>, label: &str, cx: &mut VisualTestContext) -> Gaps {
    let gaps = gaps(editor, cx);
    assert!(
        (gaps.left - gaps.right).abs() <= 1.0,
        "{label}: left {} right {}",
        gaps.left,
        gaps.right
    );
    assert!(
        (gaps.above - gaps.below).abs() <= 1.0,
        "{label}: above {} below {}",
        gaps.above,
        gaps.below
    );
    gaps
}

fn resize(width: f32, height: f32, cx: &mut VisualTestContext) {
    cx.simulate_resize(size(px(width), px(height)));
    cx.run_until_parked();
}

fn note_with_sections(count: usize) -> String {
    let mut content = "# Title\n\nBody.\n\n".to_owned();
    for at in 0..count {
        content.push_str(&format!("## Part {at} of the note\n\nBody.\n\n"));
    }
    content
}

#[gpui::test]
fn the_list_is_evenly_spaced_on_all_four_sides(cx: &mut TestAppContext) {
    let notes = [
        "## A\n\n## B\n".to_owned(),
        SECTIONS.to_owned(),
        note_with_sections(12),
    ];
    for content in &notes {
        let dir = seed_vault_with_doc(content);
        let (editor, cx) = open_long_guide(cx, dir.path());
        for body_size in [12.0, 17.0, 28.0] {
            for numbers in [LineNumbersMode::Off, LineNumbersMode::Absolute] {
                editor.update(cx, |v, cx| {
                    let theme = v.theme().clone().with_body_font_size(body_size);
                    v.set_theme(theme, cx);
                    v.set_line_numbers(numbers, cx);
                });
                for (width, height) in [
                    (1063.0, 720.0),
                    (1064.0, 720.0),
                    (1076.0, 801.0),
                    (1100.0, 720.0),
                    (1213.0, 655.0),
                    (1480.0, 1000.0),
                    (1920.0, 1080.0),
                ] {
                    resize(width, height, cx);
                    let needed = if numbers == LineNumbersMode::Off {
                        1064.0
                    } else {
                        1076.0
                    };
                    let label = format!("{width}x{height} at {body_size} with {numbers:?}");
                    let visible = editor.read_with(cx, |v, _| v.is_outline_visible());
                    assert_eq!(visible, width >= needed, "{label}");
                    if visible {
                        let gaps = assert_even(&editor, &label, cx);
                        assert!(gaps.left >= 55.0 && gaps.above >= 48.0, "{label}");
                    }
                }
            }
        }
    }
}

#[gpui::test]
fn the_common_window_sizes_are_even_and_a_sidebar_is_accounted_for(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(SECTIONS);
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/guide.md");
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));
    for (width, height, sidebar) in [
        (1100.0, 720.0, false),
        (1280.0, 800.0, false),
        (1500.0, 720.0, true),
    ] {
        resize(width, height, cx);
        if workspace.read_with(cx, |w, _| w.is_sidebar_open()) != sidebar {
            cx.dispatch_action(ToggleSidebar);
            cx.executor()
                .advance_clock(std::time::Duration::from_secs(1));
            cx.run_until_parked();
        }
        let pane = editor.read_with(cx, |v, _| v.root_bounds().expect("root"));
        assert_eq!(pane.left() > px(100.0), sidebar);
        let gaps = assert_even(&editor, &format!("{width}x{height}"), cx);
        println!(
            "{width}x{height} sidebar {sidebar}: left {:.2} right {:.2} above {:.2} below {:.2}",
            gaps.left, gaps.right, gaps.above, gaps.below
        );
    }
}

#[gpui::test]
fn a_banner_moves_the_list_to_the_middle_of_what_is_left(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(SECTIONS);
    let (editor, cx) = open_long_guide(cx, dir.path());
    let top = area_top(&editor, cx);
    let before = row_bounds(0, cx);
    editor.update(cx, |v, cx| {
        v.state().mark_deleted_on_disk();
        cx.notify();
    });
    cx.run_until_parked();
    assert!(area_top(&editor, cx) > top + 20.0);
    assert!(row_bounds(0, cx).top() > before.top() + px(10.0));
    assert_even(&editor, "with a banner", cx);
}

#[gpui::test]
fn a_list_that_is_too_tall_scrolls_inside_equal_insets(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(&many_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());
    for height in [420.0, 640.0, 901.0] {
        resize(1100.0, height, cx);
        let list = painted("editor-contents-outline", cx);
        let pane = editor.read_with(cx, |v, _| v.root_bounds().expect("root"));
        assert_eq!(f32::from(list.top()) - area_top(&editor, cx), 48.0);
        assert_eq!(pane.bottom() - list.bottom(), px(48.0));
        let gaps = gaps(&editor, cx);
        assert!((gaps.left - gaps.right).abs() <= 1.0);
    }
}

#[gpui::test]
fn nothing_moves_when_the_current_row_changes_or_the_note_scrolls(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(SECTIONS);
    let (editor, cx) = open_long_guide(cx, dir.path());
    resize(1100.0, 720.0, cx);
    let painted_rows = |cx: &mut VisualTestContext| -> Vec<Bounds<Pixels>> {
        (0..6).map(|row| row_bounds(row, cx)).collect()
    };
    let before = painted_rows(cx);
    let heights: Vec<f32> = before.iter().map(|b| f32::from(b.size.height)).collect();
    assert_eq!(heights, [36.0, 36.0, 36.0, 36.0, 22.0, 22.0]);
    assert!(
        before
            .windows(2)
            .all(|pair| pair[0].bottom() == pair[1].top())
    );
    let lines = rows(&editor, cx);

    for (title, row) in [
        ("The short", 0),
        ("What we give", 1),
        ("Sync", 2),
        ("Deeper still", 1),
        ("Locate", 3),
        ("Why local", 1),
        ("Writing back", 3),
        ("Search", 4),
        ("End.", 5),
    ] {
        set_caret_on(&editor, SECTIONS.find(title).expect("text"), cx);
        assert_eq!(painted_rows(cx), before, "{title}");
        assert_eq!(rows(&editor, cx), lines);
        assert_eq!(
            painted("editor-outline-active-heading", cx),
            before[row],
            "{title}"
        );
        assert_even(&editor, title, cx);
    }

    resize(1100.0, 400.0, cx);
    let before = row_bounds(0, cx);
    editor.update(cx, |v, cx| {
        v.state().set_scroll_y(90.0);
        cx.notify();
    });
    cx.run_until_parked();
    assert_eq!(row_bounds(0, cx), before);
}

#[gpui::test]
fn the_vim_key_hint_strip_does_not_move_the_list(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(SECTIONS);
    let (editor, cx) = open_long_guide(cx, dir.path());
    editor.update(cx, |v, cx| v.set_vim_enabled(true, cx));
    cx.run_until_parked();
    let before = row_bounds(0, cx);
    let canvas_height = |cx: &mut VisualTestContext| {
        editor.read_with(cx, |v, _| v.last_bounds().expect("canvas").size.height)
    };
    let without_strip = canvas_height(cx);
    cx.simulate_keystrokes("g");
    cx.run_until_parked();
    assert_eq!(row_bounds(0, cx), before);
    assert!(canvas_height(cx) < without_strip, "the strip is shown");
}

#[gpui::test]
fn typing_in_a_heading_holds_the_list_until_the_caret_leaves(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(SECTIONS);
    let (editor, cx) = open_long_guide(cx, dir.path());
    resize(1280.0, 800.0, cx);
    let place = |cx: &mut VisualTestContext| {
        let list = painted("editor-contents-outline", cx);
        (list.left(), list.top())
    };
    let before = place(cx);

    let end_of_search = SECTIONS.find("## Search").expect("heading") + "## Search".len();
    set_caret_on(&editor, end_of_search, cx);
    for ch in " for anything".chars() {
        cx.simulate_input(&ch.to_string());
        cx.run_until_parked();
        assert_eq!(place(cx), before, "after typing {ch:?}");
    }
    assert_eq!(rows(&editor, cx)[4].title.as_ref(), "Search for anything");
    assert_eq!(rows(&editor, cx)[4].lines.len(), 2);

    resize(1280.0, 900.0, cx);
    assert_even(&editor, "resized while in a heading", cx);
    resize(1280.0, 800.0, cx);

    set_caret_on(&editor, SECTIONS.find("Intro").expect("text"), cx);
    assert_ne!(place(cx), before);
    assert_even(&editor, "after leaving the heading", cx);

    let text = editor.update(cx, |v, _| v.state().text());
    set_caret_on(&editor, text.find("End.").expect("text"), cx);
    let before = place(cx);
    for key in ["#", "#", " ", "N", "e", "w"] {
        cx.simulate_input(key);
        cx.run_until_parked();
        assert_eq!(place(cx), before, "after typing {key:?}");
    }
    assert_eq!(rows(&editor, cx).len(), 7);
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert_ne!(place(cx), before);
    assert_even(&editor, "after finishing a new heading", cx);
}

#[gpui::test]
fn replacing_the_note_recentres_even_with_the_caret_in_its_title(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(SECTIONS);
    let (editor, cx) = open_long_guide(cx, dir.path());
    set_caret_on(&editor, 0, cx);
    let restored = note_with_sections(3);
    editor.update(cx, |v, cx| assert!(v.apply_restored_text(&restored, cx)));
    set_caret_on(&editor, 0, cx);
    assert_eq!(rows(&editor, cx).len(), 3);
    assert_even(&editor, "after a restore", cx);
}

#[gpui::test]
fn row_text_ends_before_a_revealed_marker_and_returns_afterwards(cx: &mut TestAppContext) {
    let mut content = "# Title\n\nStart.\n\n".to_owned();
    for at in 0..14 {
        content.push_str(&format!("## Section number {at} of many\n\n"));
    }
    let markers = [
        "# Wide one",
        "## Wide two",
        "### Wide three",
        "#### Wide four",
        "##### Wide five",
        "###### Wide six",
        "###### **Wide bold**",
        "   ###### Wide indented",
    ];
    for marker in markers {
        content.push_str(&format!("{marker}\n\n"));
    }
    content.push_str(&"Filler.\n\n".repeat(60));
    let content = content.replacen("# Title\n", "Opening.\n", 1);
    let dir = seed_vault_with_doc(&content);
    let (editor, cx) = open_long_guide(cx, dir.path());

    let mut shortened = Vec::new();
    for body_size in [12.0, 17.0, 28.0] {
        editor.update(cx, |v, cx| {
            let theme = v.theme().clone().with_body_font_size(body_size);
            v.set_theme(theme, cx);
        });
        resize(1064.0, 720.0, cx);
        for marker in markers {
            let offset = content.find(marker).expect("marker") + marker.len();
            set_caret_on(&editor, offset, cx);
            for target in [60.0, 200.0, 333.0, 480.0] {
                editor.update(cx, |v, cx| {
                    let line_y = v
                        .last_layout()
                        .expect("layout")
                        .visual_line_layout_at(offset)
                        .y;
                    v.state().set_scroll_y((line_y - target).max(0.0));
                    cx.notify();
                });
                cx.run_until_parked();
                let list = painted("editor-contents-outline", cx);
                for idx in 0..rows(&editor, cx).len() {
                    let text = painted(format!("editor-outline-title-{idx}").leak(), cx);
                    let (middle, marker_left, limit) = editor.read_with(cx, |v, _| {
                        let line = v
                            .last_layout()
                            .expect("layout")
                            .visual_line_layout_at(offset);
                        let canvas = v.last_bounds().expect("canvas");
                        let hang = heading_hang_offset(line);
                        assert!(hang > 0.0, "{marker:?} hangs");
                        let y = line.y + line.height * 0.5 - v.note().text().scroll_y();
                        (
                            canvas.top() + px(y),
                            canvas.left() + px(v.content_left_offset() - hang),
                            v.outline_text_limit(text),
                        )
                    });
                    let reach = px(body_size * 0.41 + 6.0);
                    let is_level = text.top() < middle + reach && text.bottom() > middle - reach;
                    let is_near = text.right() > marker_left - px(6.0);
                    let clip = editor
                        .read_with(cx, |v, _| v.outline_title_paint(idx, text))
                        .expect("the row is painted")
                        .clip;
                    assert_eq!(clip.map(|clip| clip.fade.right()), limit);
                    assert_eq!(
                        clip.map(|clip| clip.mask.right()),
                        limit.map(|limit| limit.max(text.left() - px(4.0)))
                    );
                    if is_level && is_near {
                        let limit = limit.expect("the row is shortened");
                        let clearance = f32::from(marker_left - limit);
                        assert!((clearance - 6.0).abs() < 0.01, "{marker:?}");
                        shortened.push(marker);
                    } else {
                        assert_eq!(limit, None, "{marker:?} row {idx}");
                    }
                }
                assert_eq!(painted("editor-contents-outline", cx), list);
            }
        }
        set_caret_on(&editor, content.find("Opening").expect("text"), cx);
        for idx in 0..rows(&editor, cx).len() {
            let text = painted(format!("editor-outline-title-{idx}").leak(), cx);
            assert_eq!(
                editor.read_with(cx, |v, _| v.outline_text_limit(text)),
                None
            );
        }
    }
    assert!(shortened.contains(&"###### Wide six"));
    assert!(!shortened.contains(&"# Wide one"));
}
