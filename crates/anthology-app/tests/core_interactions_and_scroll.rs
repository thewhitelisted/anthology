use std::fs;
use std::path::{Path, PathBuf};

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    ActiveModal, CloseActiveTab, DatePopoverKind, EditorState, LineEditOutcome, LineInput,
    LinkDestination, OpenFileFinder, OpenLinkPicker, ToggleSidebar, ToggleVersionsPanel,
    WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys,
    collapsed_display_math_center_offset, find_any_link_at, overlay_scrollbar_geometry,
};
use anthology_layout::{BoxKind, InlineRun, RunKind, VisualLine, VisualLineLayout};
use anthology_parse::parse;
use gpui::{
    AppContext, ClipboardItem, CursorStyle, Entity, Modifiers, MouseButton, ScrollDelta,
    ScrollWheelEvent, TestAppContext, TouchPhase, VisualContext, VisualTestContext, point, px,
};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("projects")).expect("mkdir projects");
    fs::create_dir_all(dir.path().join("journal")).expect("mkdir journal");

    fs::write(
        dir.path().join("projects/hub.md"),
        concat!(
            "# Hub\n\n",
            "Read [Daily](<../journal/daily.md>) and [Rust](https://www.rust-lang.org) ",
            "and <https://example.com> and [[daily]].\n",
            "- [ ] Review PR @sched(2026-12-20)\n",
        ),
    )
    .expect("write hub");

    fs::write(
        dir.path().join("journal/daily.md"),
        "# Daily\n\nDaily note body.\n",
    )
    .expect("write daily");

    for i in 1..=12 {
        fs::write(
            dir.path().join(format!("projects/note-{i:02}.md")),
            format!("# Note {i:02}\n\nBody {i}.\n"),
        )
        .expect("write extra note");
    }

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
    let vault = DiskVault::open(root).expect("open disk vault");
    let initial = EditorState::open_file(&root.join(initial_rel)).expect("open initial note");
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

fn focused_path(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Option<PathBuf> {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    })
}

fn focused_text(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> String {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .map(|ed| ed.read(cx).note().text().text())
            .unwrap_or_default()
    })
}

fn screen_point_for_offset(
    workspace: &Entity<WorkspaceView>,
    cx: &mut VisualTestContext,
    offset: usize,
) -> gpui::Point<gpui::Pixels> {
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor");
    editor.read_with(cx, |ed, _| {
        let bounds = ed.last_bounds().expect("painted bounds");
        let layout = ed.last_layout().expect("painted layout");
        let line = layout.visual_line_layout_at(offset);
        let x = layout.x_of(offset) + ed.content_left_offset() + 4.0;
        let y = line.y - ed.note().text().scroll_y() + line.height * 0.5;
        point(bounds.left() + px(x), bounds.top() + px(y))
    })
}

#[test]
fn find_any_link_detects_markdown_external_autolink_email_and_wikilink() {
    let text = "See [Note](target.md) and [Web](https://example.com) and <https://a.test> and <hi@a.test> and [[Wiki|Alias]] and `[[code]]`.";
    let doc = parse(text);

    let md_off = text.find("Note").unwrap();
    assert_eq!(
        find_any_link_at(text, &doc, md_off).map(|l| l.destination),
        Some(LinkDestination::Note("target.md".to_owned()))
    );

    let ext_off = text.find("Web").unwrap();
    assert_eq!(
        find_any_link_at(text, &doc, ext_off).map(|l| l.destination),
        Some(LinkDestination::External("https://example.com".to_owned()))
    );

    let auto_off = text.find("a.test").unwrap();
    assert_eq!(
        find_any_link_at(text, &doc, auto_off).map(|l| l.destination),
        Some(LinkDestination::External("https://a.test".to_owned()))
    );

    let email_off = text.find("hi@a.test").unwrap();
    assert_eq!(
        find_any_link_at(text, &doc, email_off).map(|l| l.destination),
        Some(LinkDestination::External("mailto:hi@a.test".to_owned()))
    );

    let wiki_off = text.find("Wiki").unwrap();
    assert_eq!(
        find_any_link_at(text, &doc, wiki_off).map(|l| l.destination),
        Some(LinkDestination::Note("Wiki".to_owned()))
    );

    let code_off = text.find("code").unwrap();
    assert_eq!(find_any_link_at(text, &doc, code_off), None);
}

#[test]
fn line_input_supports_paste_copy_cut_select_all_word_delete_and_caret_movement() {
    let mut input = LineInput::new("hello world");
    let mut clip = Some("rust ".to_owned());

    input.move_left(false);
    input.move_left(false);
    input.move_left(false);
    input.move_left(false);
    input.move_left(false);
    assert_eq!(input.before_cursor(), "hello ");
    assert_eq!(input.after_cursor(), "world");

    let read = clip.clone();
    let out = input.handle_key_edit(
        "v",
        true,
        false,
        false,
        false,
        None,
        || read,
        |s| clip = Some(s),
    );
    assert_eq!(out, LineEditOutcome::Changed);
    assert_eq!(input.text(), "hello rust world");

    let read = clip.clone();
    let out = input.handle_key_edit(
        "backspace",
        false,
        true,
        false,
        false,
        None,
        || read,
        |s| clip = Some(s),
    );
    assert_eq!(out, LineEditOutcome::Changed);
    assert_eq!(input.text(), "hello world");

    let read = clip.clone();
    let out = input.handle_key_edit(
        "a",
        true,
        false,
        false,
        false,
        None,
        || read,
        |s| clip = Some(s),
    );
    assert_eq!(out, LineEditOutcome::Changed);
    assert!(input.has_selection());

    let read = clip.clone();
    let out = input.handle_key_edit(
        "c",
        true,
        false,
        false,
        false,
        None,
        || read,
        |s| clip = Some(s),
    );
    assert_eq!(out, LineEditOutcome::Copied);
    assert_eq!(clip.as_deref(), Some("hello world"));

    let read = clip.clone();
    let out = input.handle_key_edit(
        "x",
        true,
        false,
        false,
        false,
        None,
        || read,
        |s| clip = Some(s),
    );
    assert_eq!(out, LineEditOutcome::Changed);
    assert_eq!(input.text(), "");
    assert_eq!(clip.as_deref(), Some("hello world"));

    input.set_text("prefix middle suffix");
    let read = clip.clone();
    let out = input.handle_key_edit(
        "backspace",
        true,
        false,
        false,
        false,
        None,
        || read,
        |s| clip = Some(s),
    );
    assert_eq!(out, LineEditOutcome::Changed);
    assert_eq!(input.text(), "");
}

#[test]
fn overlay_scrollbar_geometry_scales_proportionally_and_hides_when_fit() {
    assert_eq!(overlay_scrollbar_geometry(0.0, 400.0, 500.0), None);
    assert_eq!(overlay_scrollbar_geometry(0.0, 500.0, 500.0), None);

    let top = overlay_scrollbar_geometry(0.0, 2000.0, 500.0).expect("scrollbar visible");
    let mid = overlay_scrollbar_geometry(750.0, 2000.0, 500.0).expect("scrollbar visible");
    let bot = overlay_scrollbar_geometry(1500.0, 2000.0, 500.0).expect("scrollbar visible");

    assert!(top.thumb_height >= 28.0);
    assert!(top.thumb_top < mid.thumb_top);
    assert!(mid.thumb_top < bot.thumb_top);
    assert!((bot.thumb_top + bot.thumb_height - (bot.track_top + bot.track_height)).abs() < 0.01);
}

#[test]
fn collapsed_display_math_center_offset_matches_painted_centering() {
    let line = VisualLineLayout {
        range: VisualLine::new(0, 12),
        logical_line: 0,
        runs: vec![InlineRun {
            range: 0..12,
            kind: RunKind::InlineBox(BoxKind::DisplayMath {
                tex: "E = mc^2".to_owned(),
            }),
            x: 0.0,
            width: 120.0,
        }],
        stops: Vec::new(),
        y: 0.0,
        width: 120.0,
        height: 48.0,
        is_collapsed: true,
        block_style: Default::default(),
        strike: None,
    };
    assert_eq!(collapsed_display_math_center_offset(&line, 520.0), 200.0);
    assert_eq!(collapsed_display_math_center_offset(&line, 100.0), 0.0);
}

#[gpui::test]
fn cmd_click_and_cmd_shift_click_links_work_while_plain_click_never_navigates(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "projects/hub.md");
    cx.update(|window, _| window.activate_window());
    cx.simulate_window_resize(cx.window_handle(), gpui::size(px(1000.0), px(700.0)));
    cx.run_until_parked();

    let text = focused_text(&workspace, cx);
    let daily_off = text.find("Daily").expect("Daily label");
    let daily_pt = screen_point_for_offset(&workspace, cx, daily_off);

    cx.simulate_mouse_down(daily_pt, MouseButton::Left, Modifiers::none());
    cx.simulate_mouse_up(daily_pt, MouseButton::Left, Modifiers::none());
    cx.run_until_parked();
    assert!(
        focused_path(&workspace, cx)
            .expect("path")
            .ends_with("projects/hub.md"),
        "plain click must never navigate away"
    );

    let revealed_pt = screen_point_for_offset(&workspace, cx, daily_off);
    cx.simulate_mouse_down(revealed_pt, MouseButton::Left, Modifiers::command());
    cx.simulate_mouse_up(revealed_pt, MouseButton::Left, Modifiers::command());
    cx.run_until_parked();
    assert!(
        focused_path(&workspace, cx)
            .expect("path")
            .ends_with("journal/daily.md"),
        "cmd-click on revealed link must open target note in active pane"
    );
    assert_eq!(workspace.read_with(cx, |ws, _| ws.pane_count()), 1);

    workspace.update_in(cx, |ws, window, cx| {
        ws.open_note_path(Path::new("projects/hub.md"), false, None, window, cx);
    });
    cx.run_until_parked();

    let collapsed_pt = screen_point_for_offset(&workspace, cx, daily_off);
    let cmd_shift = Modifiers {
        platform: true,
        shift: true,
        ..Default::default()
    };
    cx.simulate_mouse_down(collapsed_pt, MouseButton::Left, cmd_shift);
    cx.simulate_mouse_up(collapsed_pt, MouseButton::Left, cmd_shift);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.pane_count()),
        2,
        "cmd+shift+click on internal link must open in split"
    );
    assert!(
        focused_path(&workspace, cx)
            .expect("path")
            .ends_with("journal/daily.md")
    );
}

#[gpui::test]
fn cmd_click_external_url_and_wikilink_and_cmd_hover_cursor(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "projects/hub.md");
    cx.update(|window, _| window.activate_window());
    cx.simulate_window_resize(cx.window_handle(), gpui::size(px(1000.0), px(700.0)));
    cx.run_until_parked();

    let text = focused_text(&workspace, cx);
    let rust_off = text.find("Rust").expect("Rust link");
    let rust_pt = screen_point_for_offset(&workspace, cx, rust_off);

    cx.simulate_mouse_move(rust_pt, None, Modifiers::command());
    cx.run_until_parked();
    let (cursor_on, has_hint) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.hovered_cursor(), ed.hovered_link().is_some())
    });
    assert_eq!(cursor_on, CursorStyle::PointingHand);
    assert!(has_hint);

    cx.simulate_mouse_move(rust_pt, None, Modifiers::none());
    cx.run_until_parked();
    let (cursor_off, has_hint_off) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.hovered_cursor(), ed.hovered_link().is_some())
    });
    assert_eq!(cursor_off, CursorStyle::IBeam);
    assert!(!has_hint_off);

    cx.simulate_mouse_down(rust_pt, MouseButton::Left, Modifiers::command());
    cx.simulate_mouse_up(rust_pt, MouseButton::Left, Modifiers::command());
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.last_external_url().map(str::to_owned)),
        Some("https://www.rust-lang.org".to_owned())
    );

    let wiki_off = text.find("[[daily]]").expect("wikilink") + 3;
    let wiki_pt = screen_point_for_offset(&workspace, cx, wiki_off);
    cx.simulate_mouse_down(wiki_pt, MouseButton::Left, Modifiers::command());
    cx.simulate_mouse_up(wiki_pt, MouseButton::Left, Modifiers::command());
    cx.run_until_parked();
    assert!(
        focused_path(&workspace, cx)
            .expect("path")
            .ends_with("journal/daily.md"),
        "cmd-click on [[wikilink]] must open matching vault note"
    );
}

#[gpui::test]
fn cmd_v_paste_works_in_link_picker_and_quick_open_modals(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "journal/daily.md");

    cx.update(|_, cx| {
        cx.write_to_clipboard(ClipboardItem::new_string(
            "https://example.com/docs".to_owned(),
        ));
    });

    cx.dispatch_action(OpenLinkPicker);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::LinkPicker)
    );

    cx.simulate_keystrokes("cmd-v");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.modal_query().map(str::to_owned)),
        Some("https://example.com/docs".to_owned())
    );

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(
        focused_text(&workspace, cx).contains("https://example.com/docs"),
        "confirming pasted URL in link picker must insert markdown URL link"
    );

    cx.dispatch_action(OpenFileFinder);
    cx.run_until_parked();
    cx.simulate_keystrokes("d a i l y");
    cx.run_until_parked();
    cx.simulate_keystrokes("cmd-a cmd-c cmd-backspace");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.modal_query().map(str::to_owned)),
        Some(String::new())
    );
    cx.simulate_keystrokes("cmd-v");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.modal_query().map(str::to_owned)),
        Some("daily".to_owned())
    );
}

#[gpui::test]
fn versions_panel_scrolls_and_modal_wheel_scroll_moves_selection(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "projects/hub.md");
    cx.update(|window, _| window.activate_window());
    cx.simulate_window_resize(cx.window_handle(), gpui::size(px(1000.0), px(700.0)));
    cx.run_until_parked();

    cx.dispatch_action(ToggleVersionsPanel);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.versions_panel_open()));
    cx.simulate_keystrokes("j j k");
    cx.run_until_parked();

    cx.dispatch_action(OpenFileFinder);
    cx.run_until_parked();
    let initial_sel = workspace
        .read_with(cx, |ws, _| ws.modal_selected_index())
        .expect("selected");
    assert_eq!(initial_sel, 0);

    cx.simulate_event(ScrollWheelEvent {
        position: point(px(500.0), px(220.0)),
        delta: ScrollDelta::Pixels(point(px(0.0), px(-80.0))),
        modifiers: Modifiers::none(),
        touch_phase: TouchPhase::Moved,
    });
    cx.run_until_parked();
    let after_sel = workspace
        .read_with(cx, |ws, _| ws.modal_selected_index())
        .expect("selected");
    assert!(after_sel > initial_sel);
}

#[gpui::test]
fn date_popover_tabs_switch_kind_and_support_paste_editing(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "projects/hub.md");
    cx.update(|window, _| window.activate_window());
    cx.simulate_window_resize(cx.window_handle(), gpui::size(px(1000.0), px(700.0)));
    cx.run_until_parked();

    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");
    let text = focused_text(&workspace, cx);
    let task_end = text.find("Review PR").expect("task") + "Review PR".len();
    editor.update(cx, |ed, cx| {
        ed.jump_to_offset(task_end, cx);
        ed.open_date_popover(cx);
    });
    cx.run_until_parked();

    assert_eq!(
        editor.read_with(cx, |ed, _| ed.inline_popover_date_kind()),
        Some(DatePopoverKind::Scheduled)
    );

    editor.update(cx, |ed, cx| {
        ed.set_inline_date_popover_kind(DatePopoverKind::Due, cx);
    });
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.inline_popover_date_kind()),
        Some(DatePopoverKind::Due)
    );

    cx.update(|_, cx| {
        cx.write_to_clipboard(ClipboardItem::new_string("tomorrow".to_owned()));
    });
    cx.simulate_keystrokes("cmd-v");
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |ed, _| ed
            .inline_popover_date_query()
            .map(str::to_owned)),
        Some("tomorrow".to_owned())
    );

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(focused_text(&workspace, cx).contains("@due(2026-12-16)"));
}

#[gpui::test]
fn modal_restores_file_tree_focus_and_confirm_close_supports_cmd_d(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "journal/daily.md");

    cx.dispatch_action(ToggleSidebar);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        ws.focus_file_tree(window);
        cx.notify();
    });
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_sidebar_open()));

    cx.dispatch_action(OpenFileFinder);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    let tree_still_focused = cx
        .update_window(cx.window_handle(), |_, window, app| {
            workspace.read(app).is_file_tree_focused(window)
        })
        .expect("check focus");
    assert!(
        tree_still_focused,
        "closing modal opened from file tree must restore file tree focus"
    );

    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");
    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        let len = ed.state().text().len();
        ed.state().replace_range_with_edits(len..len, "unsaved");
        cx.notify();
    });
    cx.run_until_parked();

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::ConfirmCloseTab)
    );

    cx.simulate_keystrokes("cmd-d");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
}

#[gpui::test]
fn cmd_hover_state_clears_on_cmd_click_pointer_leave_and_blur(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "projects/hub.md");
    cx.update(|window, _| window.activate_window());
    cx.simulate_window_resize(cx.window_handle(), gpui::size(px(1000.0), px(700.0)));
    cx.run_until_parked();

    let text = focused_text(&workspace, cx);
    let rust_off = text.find("Rust").expect("Rust link");
    let rust_pt = screen_point_for_offset(&workspace, cx, rust_off);

    cx.simulate_mouse_move(rust_pt, None, Modifiers::command());
    cx.run_until_parked();
    let (cursor, has_hint) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.hovered_cursor(), ed.hovered_link().is_some())
    });
    assert_eq!(cursor, CursorStyle::PointingHand);
    assert!(has_hint);

    cx.simulate_mouse_down(rust_pt, MouseButton::Left, Modifiers::command());
    cx.simulate_mouse_up(rust_pt, MouseButton::Left, Modifiers::command());
    cx.run_until_parked();
    let (cursor_after_click, has_hint_after_click) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.hovered_cursor(), ed.hovered_link().is_some())
    });
    assert_eq!(cursor_after_click, CursorStyle::IBeam);
    assert!(!has_hint_after_click);

    cx.simulate_mouse_move(rust_pt, None, Modifiers::command());
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .expect("editor")
            .read(cx)
            .hovered_link()
            .is_some()
    }));

    cx.simulate_mouse_move(point(px(2.0), px(2.0)), None, Modifiers::command());
    cx.run_until_parked();
    let (cursor_after_leave, has_hint_after_leave) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.hovered_cursor(), ed.hovered_link().is_some())
    });
    assert_eq!(cursor_after_leave, CursorStyle::IBeam);
    assert!(!has_hint_after_leave);

    cx.simulate_mouse_move(rust_pt, None, Modifiers::command());
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .expect("editor")
            .read(cx)
            .hovered_link()
            .is_some()
    }));

    cx.dispatch_action(ToggleSidebar);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        ws.focus_file_tree(window);
        cx.notify();
    });
    cx.run_until_parked();
    let (cursor_after_blur, has_hint_after_blur) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.hovered_cursor(), ed.hovered_link().is_some())
    });
    assert_eq!(cursor_after_blur, CursorStyle::IBeam);
    assert!(!has_hint_after_blur);
}

#[gpui::test]
fn fenced_code_block_click_hit_testing_matches_padded_content_origin(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let note = "Intro line\n\n```rust\nfn main() {\n    println!(\"hi\");\n}\n```\n";
    fs::write(dir.path().join("code.md"), note).expect("write note");
    let (workspace, cx) = open_workspace(cx, dir.path(), "code.md");

    let main_off = note.find("main").expect("main");
    let (click_pt, content_offset) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        let bounds = ed.last_bounds().expect("painted bounds");
        let layout = ed.last_layout().expect("painted layout");
        let line = layout.visual_line_layout_at(main_off);
        let x = ed.content_left_offset() + layout.x_of(main_off) + 2.0;
        let y = line.y - ed.note().text().scroll_y() + line.height * 0.5;
        (
            point(bounds.left() + px(x), bounds.top() + px(y)),
            ed.content_left_offset(),
        )
    });
    assert!(content_offset >= 14.0);

    cx.simulate_mouse_down(click_pt, MouseButton::Left, Modifiers::none());
    cx.simulate_mouse_up(click_pt, MouseButton::Left, Modifiers::none());
    cx.run_until_parked();

    let caret = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .expect("editor")
            .read(cx)
            .note()
            .text()
            .cursor_offset()
    });
    assert!(
        caret >= main_off && caret <= main_off + 2,
        "expected caret near main ({main_off}), got {caret}"
    );
}
