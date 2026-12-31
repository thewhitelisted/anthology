use std::fs;
use std::path::Path;

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    CommandAction, CommandRegistry, EditorState, EditorView, LineNumbersMode,
    OUTLINE_SCROLL_TOP_OFFSET, ToggleOutline, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys, extract_document_headings, heading_hang_offset, listed_outline_start,
    outline_rail,
};
use anthology_vim::Mode;
use gpui::{
    Bounds, Entity, EntityInputHandler, Modifiers, MouseButton, Pixels, Point, ScrollDelta,
    ScrollWheelEvent, TestAppContext, TouchPhase, VisualTestContext, point, px, size,
};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn long_document_with_headings() -> String {
    let mut doc = String::new();
    doc.push_str("# Overview\n\n");
    for i in 0..22 {
        doc.push_str(&format!(
            "Paragraph {i} in the overview section with enough prose to scroll.\n\n"
        ));
    }
    doc.push_str("## Architecture\n\n");
    for i in 0..22 {
        doc.push_str(&format!(
            "Paragraph {i} in the architecture section with detailed notes.\n\n"
        ));
    }
    doc.push_str("### Deep Dive\n\n");
    for i in 0..22 {
        doc.push_str(&format!(
            "Paragraph {i} in the deep dive section near the bottom.\n\n"
        ));
    }
    doc.push_str("## Conclusion\n\nFinal thoughts at the end of the note.\n");
    doc
}

fn seed_vault_with_doc(content: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("notes")).expect("mkdir");
    fs::write(dir.path().join("notes/guide.md"), content).expect("write guide");
    fs::write(
        dir.path().join("notes/single.md"),
        "# Only One Heading\n\nBody.\n",
    )
    .expect("write single");
    dir
}

fn open_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
    initial_rel: &str,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let vault = DiskVault::open(root).expect("open vault");
    let initial = EditorState::open_file(&root.join(initial_rel)).expect("open note");
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let mut view = WorkspaceView::new(
            Some(Box::new(vault) as Box<dyn VaultSource>),
            Some(initial),
            None,
            window,
            cx,
        );
        view.set_today(TODAY);
        view.sync_today_to_editors(cx);
        view.set_suppress_external_open(true);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

#[test]
fn command_registry_registers_toggle_outline() {
    let registry = CommandRegistry::new();
    let info = registry
        .entries()
        .into_iter()
        .find(|cmd| cmd.name.as_str() == "view.toggle_outline")
        .expect("view.toggle_outline command");
    assert_eq!(info.label, "Toggle document outline");
    assert_eq!(info.shortcut.as_deref(), Some("\u{2325}\u{2318}O"));

    let mut state = EditorState::from_text("# A\n\n## B\n");
    let inv = anthology_vim::Invocation {
        name: anthology_vim::CommandName::new("view.toggle_outline").expect("cmd"),
        count: None,
    };
    let result = registry.execute(&inv, &mut state);
    assert_eq!(result.action, Some(CommandAction::ToggleOutline));
}

#[gpui::test]
fn clicking_outline_heading_jumps_caret_and_scroll_and_toggle_hides_rail(cx: &mut TestAppContext) {
    let content = long_document_with_headings();
    let dir = seed_vault_with_doc(&content);
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/guide.md");

    cx.simulate_resize(size(px(1480.0), px(640.0)));
    cx.run_until_parked();

    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));
    assert!(editor.read_with(cx, |v, _| v.is_outline_visible()));

    let headings = editor.read_with(cx, |v, _| v.outline_headings());
    assert_eq!(headings.len(), 4);
    assert_eq!(headings[2].title, "Deep Dive");

    let click_pt = outline_row_point(&editor, 2, cx);

    cx.simulate_mouse_down(click_pt, MouseButton::Left, Modifiers::none());
    cx.simulate_mouse_up(click_pt, MouseButton::Left, Modifiers::none());
    cx.run_until_parked();

    let (caret, scroll_y, active_idx) = editor.read_with(cx, |v, _| {
        (
            v.note().text().cursor_offset(),
            v.note().text().scroll_y(),
            v.active_outline_heading_index(),
        )
    });
    assert_eq!(caret, headings[2].content_offset);
    assert!(scroll_y > 100.0);
    assert_eq!(active_idx, Some(2));

    cx.simulate_keystrokes("cmd-alt-o");
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |w, _| w.show_outline()));
    assert!(!editor.read_with(cx, |v, _| v.is_outline_visible()));

    cx.dispatch_action(ToggleOutline);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |w, _| w.show_outline()));
    assert!(editor.read_with(cx, |v, _| v.is_outline_visible()));

    cx.simulate_resize(size(px(900.0), px(640.0)));
    cx.run_until_parked();
    assert!(!editor.read_with(cx, |v, _| v.is_outline_visible()));

    cx.simulate_resize(size(px(1480.0), px(640.0)));
    cx.run_until_parked();
    assert!(editor.read_with(cx, |v, _| v.is_outline_visible()));

    editor.update(cx, |v, cx| {
        v.set_line_numbers(LineNumbersMode::Absolute, cx);
    });
    cx.simulate_resize(size(px(1400.0), px(640.0)));
    cx.run_until_parked();
    let margin_with_gutter = editor.read_with(cx, |v, _| {
        let bounds = v.root_bounds().expect("root bounds");
        let pane_w = f32::from(bounds.size.width);
        let text_col_w = v.theme().max_measure + 28.0;
        (((pane_w - text_col_w) * 0.5).max(0.0) - v.gutter_width()).max(0.0)
    });
    assert_eq!(
        editor.read_with(cx, |v, _| v.is_outline_visible()),
        outline_rail(margin_with_gutter).is_some()
    );
}

#[gpui::test]
fn outline_hidden_when_document_has_fewer_than_two_headings(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc("# First\n\n## Second\n");
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/single.md");

    cx.simulate_resize(size(px(1480.0), px(640.0)));
    cx.run_until_parked();

    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));
    let doc_headings = editor.read_with(cx, |v, _| {
        let note = v.note().text();
        extract_document_headings(note.document(), &note.text())
    });
    assert_eq!(doc_headings.len(), 1);
    assert!(!editor.read_with(cx, |v, _| v.is_outline_visible()));
}

fn repainted_bounds(selector: &'static str, cx: &mut VisualTestContext) -> Option<Bounds<Pixels>> {
    cx.update(|window, _| window.refresh());
    cx.run_until_parked();
    cx.debug_bounds(selector)
}

fn painted(selector: &'static str, cx: &mut VisualTestContext) -> Bounds<Pixels> {
    repainted_bounds(selector, cx).unwrap_or_else(|| panic!("{selector} is not painted"))
}

fn row_bounds(listed: usize, cx: &mut VisualTestContext) -> Bounds<Pixels> {
    let selector = [
        "editor-outline-row-0",
        "editor-outline-row-1",
        "editor-outline-row-2",
        "editor-outline-row-3",
        "editor-outline-row-4",
    ][listed];
    painted(selector, cx)
}

fn outline_row_point(
    editor: &Entity<EditorView>,
    heading: usize,
    cx: &mut VisualTestContext,
) -> Point<Pixels> {
    let start = editor.read_with(cx, |v, _| listed_outline_start(&v.outline_headings()));
    let listed = heading.checked_sub(start).expect("heading is listed");
    row_bounds(listed, cx).center()
}

fn write_png(path: &Path, width: u32, height: u32) {
    image::RgbaImage::from_pixel(width, height, image::Rgba([40, 140, 220, 255]))
        .save(path)
        .expect("write png");
}

#[gpui::test]
fn outline_jump_lands_on_heading_when_leaving_an_image_changes_the_height_above(
    cx: &mut TestAppContext,
) {
    let content = long_document_with_headings().replacen(
        "# Overview\n\n",
        "# Overview\n\n![tall](tall.png)\n\n",
        1,
    );
    let dir = seed_vault_with_doc(&content);
    write_png(&dir.path().join("notes/tall.png"), 300, 1200);
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/guide.md");
    cx.simulate_resize(size(px(1480.0), px(640.0)));
    cx.run_until_parked();
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));
    let concealed_height =
        editor.read_with(cx, |v, _| v.last_layout().expect("layout").total_height());

    let image_offset = content.find("![tall]").expect("image");
    editor.update(cx, |v, cx| {
        v.state().set_caret(image_offset + 2);
        cx.notify();
    });
    cx.run_until_parked();
    let revealed_height =
        editor.read_with(cx, |v, _| v.last_layout().expect("layout").total_height());
    assert!(concealed_height > revealed_height + 200.0);

    let target = editor.read_with(cx, |v, _| v.outline_headings()[1].content_offset);
    let row = outline_row_point(&editor, 1, cx);
    cx.simulate_click(row, Modifiers::none());
    cx.run_until_parked();

    editor.read_with(cx, |v, _| {
        assert_eq!(v.note().text().cursor_offset(), target);
        let layout = v.last_layout().expect("layout");
        assert_eq!(layout.total_height(), concealed_height);
        let top = layout.visual_line_layout_at(target).y - v.note().text().scroll_y();
        assert!(
            (top - OUTLINE_SCROLL_TOP_OFFSET).abs() < 1.0,
            "heading is {top}px below the top of the viewport"
        );
    });
}

#[gpui::test]
fn outline_rows_follow_restored_text(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc("# First\n\n## Second\n");
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/guide.md");
    cx.simulate_resize(size(px(1480.0), px(640.0)));
    cx.run_until_parked();
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));

    let restored = "Intro moved every heading.\n\n# Alpha\n\n## Beta\n\n## Gamma\n";
    editor.update(cx, |v, cx| assert!(v.apply_restored_text(restored, cx)));
    cx.run_until_parked();

    let row = outline_row_point(&editor, 2, cx);
    cx.simulate_click(row, Modifiers::none());
    cx.run_until_parked();
    editor.read_with(cx, |v, _| {
        assert_eq!(
            v.note().text().cursor_offset(),
            restored.find("Gamma").expect("gamma")
        );
        assert_eq!(v.active_outline_heading_index(), Some(2));
    });
}

fn open_long_guide<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
) -> (Entity<EditorView>, &'a mut VisualTestContext) {
    let (workspace, cx) = open_workspace(cx, root, "notes/guide.md");
    cx.simulate_resize(size(px(1480.0), px(640.0)));
    cx.run_until_parked();
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));
    (editor, cx)
}

#[gpui::test]
fn first_frame_after_an_outline_click_paints_the_clicked_heading_as_active(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault_with_doc(&long_document_with_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());

    for row in [2, 3, 1] {
        let position = outline_row_point(&editor, row, cx);
        cx.simulate_mouse_down(position, MouseButton::Left, Modifiers::none());
        let painted = cx
            .debug_bounds("editor-outline-active-heading")
            .expect("an active heading is painted");
        assert!(
            painted.contains(&position),
            "row {row} was clicked at {position:?} but {painted:?} is painted as active"
        );
        cx.simulate_mouse_up(position, MouseButton::Left, Modifiers::none());
    }
}

#[gpui::test]
fn scrolling_after_an_outline_jump_is_not_undone_by_the_next_paint(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(&long_document_with_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());
    let row = outline_row_point(&editor, 1, cx);
    cx.simulate_click(row, Modifiers::none());
    cx.run_until_parked();
    let jumped = editor.read_with(cx, |v, _| v.note().text().scroll_y());
    assert!(jumped > 100.0);

    let center = editor.read_with(cx, |v, _| v.root_bounds().expect("root bounds").center());
    cx.simulate_event(ScrollWheelEvent {
        position: center,
        delta: ScrollDelta::Pixels(point(px(0.0), px(-400.0))),
        modifiers: Modifiers::none(),
        touch_phase: TouchPhase::Moved,
    });
    editor.update(cx, |_, cx| cx.notify());
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().scroll_y()),
        jumped + 400.0
    );
}

#[gpui::test]
fn outline_click_closes_popover_and_context_menu_and_ends_composition(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(&long_document_with_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());

    editor.update(cx, |v, cx| v.open_date_popover(cx));
    cx.run_until_parked();
    assert!(editor.read_with(cx, |v, _| v.inline_date_popover().is_some()));
    let row = outline_row_point(&editor, 1, cx);
    cx.simulate_click(row, Modifiers::none());
    assert!(!editor.read_with(cx, |v, _| v.has_inline_popover()));

    editor.update(cx, |v, cx| v.open_context_menu_at(700.0, 300.0, None, cx));
    editor.update_in(cx, |v, window, cx| {
        v.jump_to_heading(0, window, cx);
        assert!(!v.has_context_menu());
        v.replace_and_mark_text_in_range(None, "x", None, window, cx);
        assert!(v.marked_text_range(window, cx).is_some());
        v.jump_to_heading(0, window, cx);
        assert!(v.marked_text_range(window, cx).is_none());
    });
}

#[gpui::test]
fn outline_click_leaves_visual_mode_with_a_plain_caret_on_the_heading(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(&long_document_with_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());
    editor.update(cx, |v, cx| v.set_vim_enabled(true, cx));
    cx.simulate_keystrokes("v l l");
    assert!(matches!(
        editor.read_with(cx, |v, _| v.vim().mode()),
        Mode::Visual(_)
    ));

    let target = editor.read_with(cx, |v, _| v.outline_headings()[1].content_offset);
    let row = outline_row_point(&editor, 1, cx);
    cx.simulate_click(row, Modifiers::none());
    editor.update(cx, |v, _| {
        assert_eq!(v.vim().mode(), Mode::Normal);
        assert_eq!(v.note().text().cursor_offset(), target);
        assert!(v.state().selected_range().is_empty());
    });
    cx.simulate_keystrokes("x");
    let text = editor.read_with(cx, |v, _| v.note().text().text());
    assert!(text.contains("## rchitecture\n"));
}

fn painted_rail_and_marker(
    editor: &Entity<EditorView>,
    offset: usize,
    cx: &mut VisualTestContext,
) -> Option<(Bounds<Pixels>, f32)> {
    editor.update(cx, |v, cx| {
        v.state().set_caret(offset);
        cx.notify();
    });
    cx.run_until_parked();
    if !editor.read_with(cx, |v, _| v.is_outline_visible()) {
        return None;
    }
    let row = row_bounds(0, cx);
    let marker_left = editor.read_with(cx, |v, _| {
        let line = v
            .last_layout()
            .expect("layout")
            .visual_line_layout_at(offset);
        let hang = heading_hang_offset(line);
        assert!(hang > 0.0, "the marker hangs while the caret is on it");
        f32::from(v.last_bounds().expect("canvas bounds").left()) + v.content_left_offset() - hang
    });
    Some((row, marker_left))
}

#[gpui::test]
fn default_window_rail_stops_before_a_revealed_h4_marker(cx: &mut TestAppContext) {
    let content =
        "# Top\n\n#### Alpha heading that fills the whole rail width too\n\nBody.\n\n## Other\n";
    let dir = seed_vault_with_doc(content);
    let (editor, cx) = open_long_guide(cx, dir.path());
    cx.simulate_resize(size(px(1100.0), px(720.0)));
    cx.run_until_parked();

    let offset = content.find("Alpha").expect("heading");
    let (row, marker_left) =
        painted_rail_and_marker(&editor, offset, cx).expect("rail shows in the default window");
    assert_eq!(
        editor.read_with(cx, |v, _| v.root_bounds().expect("root").size.width),
        px(1100.0)
    );
    assert!(
        f32::from(row.right()) <= marker_left,
        "rail row {row:?} runs under the marker at {marker_left}"
    );
}

#[gpui::test]
fn rail_clears_every_heading_marker_and_holds_still_as_the_caret_moves(cx: &mut TestAppContext) {
    let titles = [
        "One", "Two", "Three", "Four", "Five", "Six", "Bold", "Spaced", "Indented", "Listed",
    ];
    let content = concat!(
        "# One\n\n## Two\n\n### Three\n\n#### Four\n\n##### Five\n\n###### Six\n\n",
        "###### **Bold** title\n\n######    Spaced\n\n   ###### Indented\n\n- ###### Listed\n",
    );
    let dir = seed_vault_with_doc(content);
    let (editor, cx) = open_long_guide(cx, dir.path());

    let mut shown_with_numbers = 0;
    for body_size in [12.0, 17.0, 22.0, 28.0] {
        for numbers in [LineNumbersMode::Off, LineNumbersMode::Absolute] {
            editor.update(cx, |v, cx| {
                let theme = v.theme().clone().with_body_font_size(body_size);
                v.set_theme(theme, cx);
                v.set_line_numbers(numbers, cx);
            });
            for width in [1000.0, 1080.0, 1100.0, 1170.0, 1220.0, 1480.0] {
                cx.simulate_resize(size(px(width), px(1200.0)));
                cx.run_until_parked();
                let mut rows = Vec::new();
                for title in titles {
                    let offset = content.find(title).expect("title") + 1;
                    let Some((row, marker_left)) = painted_rail_and_marker(&editor, offset, cx)
                    else {
                        continue;
                    };
                    assert!(
                        f32::from(row.right()) <= marker_left,
                        "{title} at {body_size}px in {width}px, numbers {numbers:?}: \
                         {row:?} runs under the marker at {marker_left}"
                    );
                    rows.push((row.left(), row.right()));
                }
                assert!(rows.windows(2).all(|pair| pair[0] == pair[1]), "{rows:?}");
                if numbers == LineNumbersMode::Off && width >= 1100.0 {
                    assert_eq!(rows.len(), titles.len());
                }
                if numbers == LineNumbersMode::Absolute {
                    shown_with_numbers += rows.len();
                }
            }
        }
    }
    assert!(shown_with_numbers > 0);
}

fn set_caret_on(editor: &Entity<EditorView>, offset: usize, cx: &mut VisualTestContext) {
    editor.update(cx, |v, cx| {
        v.state().set_caret(offset);
        cx.notify();
    });
    cx.run_until_parked();
}

#[gpui::test]
fn a_note_needs_two_headings_besides_a_hidden_title(cx: &mut TestAppContext) {
    for (content, visible) in [
        ("# Title\n\n## Only\n", false),
        ("# Title\n\n## One\n\n## Two\n", true),
        ("# One\n\n# Two\n", true),
        ("## One\n\n# Two\n", true),
    ] {
        let dir = seed_vault_with_doc(content);
        let (editor, cx) = open_long_guide(cx, dir.path());
        assert_eq!(
            editor.read_with(cx, |v, _| v.is_outline_visible()),
            visible,
            "{content:?}"
        );
        assert_eq!(
            repainted_bounds("editor-outline-row-1", cx).is_some(),
            visible
        );
    }
}

#[gpui::test]
fn no_row_is_marked_while_the_caret_is_in_the_hidden_title_section(cx: &mut TestAppContext) {
    let content = "# Title\n\nIntro.\n\n## One\n\n## Two\n";
    let dir = seed_vault_with_doc(content);
    let (editor, cx) = open_long_guide(cx, dir.path());
    assert!(repainted_bounds("editor-outline-row-0", cx).is_some());
    assert!(repainted_bounds("editor-outline-active-heading", cx).is_none());
    assert!(repainted_bounds("editor-outline-active-bar", cx).is_none());

    set_caret_on(&editor, content.find("Two").expect("heading"), cx);
    let bar = painted("editor-outline-active-bar", cx);
    assert!(row_bounds(1, cx).top() < bar.top() && bar.bottom() < row_bounds(1, cx).bottom());
}

#[gpui::test]
fn changing_the_active_row_moves_nothing_and_the_bar_keeps_to_the_rail(cx: &mut TestAppContext) {
    let content = concat!(
        "# Title\n\n## Short\n\n### A heading long enough to need a second line\n\n",
        "#### Deeper\n\n## A top level heading that runs on far past the two lines it is allowed\n\n",
        "## Last\n",
    );
    let dir = seed_vault_with_doc(content);
    let (editor, cx) = open_long_guide(cx, dir.path());
    cx.simulate_resize(size(px(1100.0), px(720.0)));
    cx.run_until_parked();

    let rows = |cx: &mut VisualTestContext| -> Vec<Bounds<Pixels>> {
        (0..5).map(|row| row_bounds(row, cx)).collect()
    };
    let before = rows(cx);
    let left = before[0].left();
    let heights: Vec<f32> = before.iter().map(|b| f32::from(b.size.height)).collect();
    assert_eq!(heights, [25.0, 40.0, 25.0, 40.0, 25.0]);
    let gaps: Vec<f32> = before
        .windows(2)
        .map(|pair| f32::from(pair[1].top() - pair[0].bottom()))
        .collect();
    assert_eq!(gaps, [0.0, 0.0, 7.0, 0.0]);
    assert!(before.iter().all(|b| b.size.width == px(120.0)));
    for (row, indent) in [
        ("editor-outline-title-0", 0.0),
        ("editor-outline-title-1", 10.0),
        ("editor-outline-title-2", 20.0),
    ] {
        assert_eq!(painted(row, cx).left(), left + px(indent));
    }
    for (row, lines) in [
        ("editor-outline-title-1", 2.0),
        ("editor-outline-title-3", 2.0),
    ] {
        assert_eq!(painted(row, cx).size.height, px(15.0 * lines));
    }

    for (row, title) in ["Short", "A heading", "Deeper", "A top", "Last"]
        .into_iter()
        .enumerate()
    {
        set_caret_on(&editor, content.find(title).expect("heading"), cx);
        assert_eq!(rows(cx), before);
        let bar = painted("editor-outline-active-bar", cx);
        assert_eq!(bar.left(), left - px(9.0));
        assert_eq!(bar.size.width, px(2.0));
        assert_eq!(bar.top(), before[row].top() + px(6.0));
        assert_eq!(bar.size.height, before[row].size.height - px(12.0));
        assert!(bar.left() >= px(0.0));
    }
}

#[gpui::test]
fn the_first_row_shares_the_baseline_of_the_note_title(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(&long_document_with_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());
    for body_size in [12.0, 17.0, 28.0] {
        editor.update(cx, |v, cx| {
            let theme = v.theme().clone().with_body_font_size(body_size);
            v.set_theme(theme, cx);
        });
        cx.run_until_parked();
        let row = row_bounds(0, cx);
        let (title_top, title_h, title_size) = editor.read_with(cx, |v, _| {
            let line = &v.last_layout().expect("layout").lines()[0];
            (
                f32::from(v.last_bounds().expect("canvas").top()) + line.y,
                line.height,
                31.0 * v.theme().font_scale(),
            )
        });
        let half_rise = |font_size: f32| {
            let shaped = cx.update(|window, _| {
                window.text_system().shape_line(
                    "H".into(),
                    px(font_size),
                    &[gpui::TextRun {
                        len: 1,
                        font: gpui::font("any"),
                        color: gpui::black(),
                        background_color: None,
                        underline: None,
                        strikethrough: None,
                    }],
                    None,
                )
            });
            (f32::from(shaped.ascent) - f32::from(shaped.descent)) * 0.5
        };
        let mut half_rise = half_rise;
        let title_baseline = title_top + title_h * 0.5 + half_rise(title_size);
        let row_baseline = f32::from(row.top()) + 5.0 + 7.5 + half_rise(12.0);
        assert!(
            (title_baseline - row_baseline).abs() <= 0.5,
            "{body_size}: title {title_baseline}, row {row_baseline}"
        );
    }

    let row = row_bounds(0, cx);
    editor.update(cx, |v, cx| {
        v.state().set_scroll_y(300.0);
        cx.notify();
    });
    cx.run_until_parked();
    assert_eq!(row_bounds(0, cx), row);
}

fn many_headings() -> String {
    let mut content = "# Title\n\n".to_owned();
    for at in 0..60 {
        content.push_str(&format!("## Section {at}\n\nBody {at}.\n\n"));
    }
    content
}

fn wheel(position: Point<Pixels>, delta: f32, cx: &mut VisualTestContext) {
    cx.simulate_event(ScrollWheelEvent {
        position,
        delta: ScrollDelta::Pixels(point(px(0.0), px(delta))),
        modifiers: Modifiers::none(),
        touch_phase: TouchPhase::Moved,
    });
    cx.run_until_parked();
}

#[gpui::test]
fn a_long_list_follows_the_active_row_and_leaves_the_users_scroll_alone(cx: &mut TestAppContext) {
    let content = many_headings();
    let dir = seed_vault_with_doc(&content);
    let (editor, cx) = open_long_guide(cx, dir.path());
    let list_bottom = editor.read_with(cx, |v, _| v.root_bounds().expect("root").bottom());
    let first = row_bounds(0, cx);

    for section in [0, 40, 41, 59, 20, 0] {
        let offset = content
            .find(&format!("Section {section}\n"))
            .expect("section");
        set_caret_on(&editor, offset, cx);
        let active = painted("editor-outline-active-heading", cx);
        assert!(
            active.top() >= first.top() && active.bottom() <= list_bottom - px(24.0),
            "section {section} is at {active:?}"
        );
    }
    assert_eq!(editor.read_with(cx, |v, _| v.outline_scroll()), 0.0);

    let over_list = first.center() + point(px(0.0), px(100.0));
    let note_scroll = editor.read_with(cx, |v, _| v.note().text().scroll_y());
    wheel(over_list, -300.0, cx);
    assert_eq!(editor.read_with(cx, |v, _| v.outline_scroll()), 300.0);
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().scroll_y()),
        note_scroll
    );
    editor.update(cx, |_, cx| cx.notify());
    cx.run_until_parked();
    assert_eq!(editor.read_with(cx, |v, _| v.outline_scroll()), 300.0);

    let next = content.find("Section 1\n").expect("section");
    set_caret_on(&editor, next, cx);
    let active = painted("editor-outline-active-heading", cx);
    assert!(active.top() >= first.top() && active.bottom() <= list_bottom - px(24.0));
}

#[gpui::test]
fn the_wheel_over_a_list_that_fits_still_scrolls_the_note(cx: &mut TestAppContext) {
    let dir = seed_vault_with_doc(&long_document_with_headings());
    let (editor, cx) = open_long_guide(cx, dir.path());
    let over_list = row_bounds(0, cx).center();
    wheel(over_list, -120.0, cx);
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().scroll_y()),
        120.0
    );
}

#[gpui::test]
fn only_clipped_titles_have_a_tooltip(cx: &mut TestAppContext) {
    let content = concat!(
        "# Title\n\n## Short\n\n",
        "## A top level heading that runs on far past the two lines it is allowed in the rail\n",
    );
    let dir = seed_vault_with_doc(content);
    let (_editor, cx) = open_long_guide(cx, dir.path());
    for (row, has_tooltip) in [(0, false), (1, true)] {
        let position = row_bounds(row, cx).center();
        cx.simulate_mouse_move(position, None, Modifiers::none());
        cx.executor()
            .advance_clock(std::time::Duration::from_secs(1));
        cx.run_until_parked();
        assert_eq!(cx.debug_bounds("a11y-tooltip").is_some(), has_tooltip);
    }
}
