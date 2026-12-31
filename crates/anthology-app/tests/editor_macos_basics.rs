use std::fs;
use std::path::Path;

use anthology_app::list_editing::{enter, outdent_lines, try_indent_lines};
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    CommandRegistry, EditorState, EditorView, FindBarField, FindBarState, LinkDestination,
    NoteView, WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys, find_all_matches,
};
use gpui::{
    ClipboardItem, Entity, Focusable, Modifiers, MouseButton, TestAppContext, VisualTestContext,
    point, px,
};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn open_editor<'a>(
    cx: &'a mut TestAppContext,
    text: &str,
) -> (Entity<EditorView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let (editor, cx) = cx.add_window_view(|window, cx| {
        let mut view = EditorView::new(NoteView::open(EditorState::from_text(text)), cx);
        view.set_today_override(TODAY);
        window.focus(&view.focus_handle(cx));
        view
    });
    cx.run_until_parked();
    (editor, cx)
}

fn type_str(editor: &Entity<EditorView>, cx: &mut VisualTestContext, text: &str) {
    for ch in text.chars() {
        let s = ch.to_string();
        editor.update_in(cx, |view, window, cx| {
            gpui::EntityInputHandler::replace_text_in_range(view, None, &s, window, cx);
        });
    }
    cx.run_until_parked();
}

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("notes")).expect("mkdir");
    fs::write(
        dir.path().join("notes/hub.md"),
        "Read [Daily](<./daily.md>) and [Rust](https://www.rust-lang.org).\n",
    )
    .expect("write hub");
    fs::write(dir.path().join("notes/daily.md"), "# Daily\n\nBody.\n").expect("write daily");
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
fn word_and_document_navigation_and_deletion_are_unicode_aware() {
    let mut state = EditorState::from_text("café naïve-word\nsecond line");
    state.set_caret(0);

    state.move_word_right(false);
    assert_eq!(state.selection().head, "café".len());

    state.move_word_right(true);
    assert_eq!(state.selected_text().as_deref(), Some(" naïve"));

    state.move_word_left(false);
    assert_eq!(state.selection().head, "café ".len());

    state.move_document_end(false);
    assert_eq!(state.selection().head, state.text().len());

    state.move_document_start(true);
    assert_eq!(state.selected_range(), 0..state.text().len());

    state.move_document_start(false);
    assert_eq!(state.selection().head, 0);

    let line2_start = "café naïve-word\n".len();
    state.set_caret(line2_start + "second ".len());
    assert!(state.delete_word_backward_with_edits().is_some());
    assert_eq!(state.text(), "café naïve-word\nline");

    state.set_caret(0);
    assert!(state.delete_word_forward_with_edits().is_some());
    assert_eq!(state.text(), " naïve-word\nline");

    state.set_caret(" naïve".len());
    assert!(state.delete_to_line_start_with_edits().is_some());
    assert_eq!(state.text(), "-word\nline");

    state.set_caret(1);
    assert!(state.delete_to_line_end_with_edits().is_some());
    assert_eq!(state.text(), "-\nline");
}

#[test]
fn markdown_formatting_toggles_bold_italic_code_and_strikethrough() {
    let mut state = EditorState::from_text("hello world");
    state.set_selection(0, 5);
    assert!(state.toggle_inline_format("**").is_some());
    assert_eq!(state.text(), "**hello** world");
    assert_eq!(state.selected_text().as_deref(), Some("hello"));

    assert!(state.toggle_inline_format("*").is_some());
    assert_eq!(state.text(), "***hello*** world");
    assert_eq!(state.selected_text().as_deref(), Some("hello"));

    assert!(state.toggle_inline_format("*").is_some());
    assert_eq!(state.text(), "**hello** world");

    assert!(state.toggle_inline_format("**").is_some());
    assert_eq!(state.text(), "hello world");

    state.set_caret(8);
    assert!(state.toggle_inline_format("`").is_some());
    assert_eq!(state.text(), "hello `world`");

    assert!(state.toggle_inline_format("`").is_some());
    assert_eq!(state.text(), "hello world");

    state.set_selection(6, 11);
    assert!(state.toggle_inline_format("~~").is_some());
    assert_eq!(state.text(), "hello ~~world~~");
    assert!(state.toggle_inline_format("~~").is_some());
    assert_eq!(state.text(), "hello world");

    let registry = CommandRegistry::new();
    let names: Vec<&str> = registry.names().map(|n| n.as_str()).collect();
    assert!(names.contains(&"format.bold"));
    assert!(names.contains(&"format.italic"));
    assert!(names.contains(&"format.code"));
    assert!(names.contains(&"format.strikethrough"));
    assert!(names.contains(&"search.find"));
    assert!(names.contains(&"search.find_replace"));
}

#[test]
fn tab_and_shift_tab_indent_and_outdent_lists_and_selections() {
    let mut state = EditorState::from_text("- first\n- second\n");
    state.set_caret(4);
    assert!(try_indent_lines(&mut state).is_some());
    assert_eq!(state.text(), "  - first\n- second\n");
    assert_eq!(state.selection().head, 6);

    assert!(outdent_lines(&mut state).is_some());
    assert_eq!(state.text(), "- first\n- second\n");
    assert_eq!(state.selection().head, 4);

    state.set_selection(2, 16);
    assert!(try_indent_lines(&mut state).is_some());
    assert_eq!(state.text(), "  - first\n  - second\n");
    assert_eq!(state.selected_text().as_deref(), Some("first\n  - second"));

    assert!(outdent_lines(&mut state).is_some());
    assert_eq!(state.text(), "- first\n- second\n");

    let mut plain = EditorState::from_text("plain line");
    plain.set_caret(5);
    assert!(try_indent_lines(&mut plain).is_none());
}

#[test]
fn ordered_list_enter_increments_and_clears_on_empty_item() {
    let mut state = EditorState::from_text("1. first");
    state.set_caret(state.text().len());
    assert!(enter(&mut state).is_some());
    assert_eq!(state.text(), "1. first\n2. ");
    assert_eq!(state.selection().head, state.text().len());

    assert!(enter(&mut state).is_some());
    assert_eq!(state.text(), "1. first\n");

    let mut paren = EditorState::from_text("2) item");
    paren.set_caret(paren.text().len());
    assert!(enter(&mut paren).is_some());
    assert_eq!(paren.text(), "2) item\n3) ");
}

#[test]
fn find_bar_state_matches_case_sensitivity_and_wrapping() {
    let text = "Alpha beta ALPHA alpha";
    assert_eq!(find_all_matches(text, "alpha", false).len(), 3);
    assert_eq!(find_all_matches(text, "alpha", true), vec![17..22]);

    let mut fb = FindBarState::new(Some("alpha"), false);
    fb.recompute_matches(text, 0);
    assert_eq!(fb.match_count_label(), "1 of 3");
    assert_eq!(fb.active_match_range(), Some(0..5));

    assert_eq!(fb.next_match(), Some(11..16));
    assert_eq!(fb.match_count_label(), "2 of 3");
    assert_eq!(fb.prev_match(), Some(0..5));
    assert_eq!(fb.prev_match(), Some(17..22));

    fb.toggle_case_sensitive();
    fb.recompute_matches(text, 0);
    assert_eq!(fb.match_count_label(), "1 of 1");
    assert_eq!(fb.active_match_range(), Some(17..22));

    fb.set_query("missing");
    fb.recompute_matches(text, 0);
    assert_eq!(fb.match_count_label(), "No matches");
}

#[gpui::test]
fn macos_shortcuts_and_paste_url_over_selection(cx: &mut TestAppContext) {
    let (editor, cx) = open_editor(cx, "hello world\nsecond line");

    editor.update(cx, |view, _| {
        view.state().set_caret(0);
    });
    cx.simulate_keystrokes("alt-right");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().cursor_offset()),
        5
    );

    cx.simulate_keystrokes("alt-shift-right");
    assert_eq!(
        editor.update(cx, |v, _| v.state().selected_text()),
        Some(" world".to_owned())
    );

    cx.simulate_keystrokes("cmd-b");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "hello** world**\nsecond line"
    );

    cx.simulate_keystrokes("cmd-b");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "hello world\nsecond line"
    );

    editor.update(cx, |view, _| {
        view.state().set_selection(0, 5);
    });
    cx.write_to_clipboard(ClipboardItem::new_string(
        "https://example.com/docs".to_owned(),
    ));
    cx.simulate_keystrokes("cmd-v");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "[hello](https://example.com/docs) world\nsecond line"
    );

    cx.simulate_keystrokes("cmd-z");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "hello world\nsecond line"
    );

    editor.update(cx, |view, _| {
        view.state().set_caret("hello world".len());
    });
    cx.simulate_keystrokes("alt-backspace");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "hello \nsecond line"
    );

    cx.simulate_keystrokes("cmd-backspace");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "\nsecond line"
    );
}

#[gpui::test]
fn auto_closing_pairs_overtype_pair_backspace_and_wikilink_trigger(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/daily.md");
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));

    editor.update(cx, |view, _| {
        let len = view.note().text().text().len();
        view.state().set_caret(len);
    });

    type_str(&editor, cx, "(");
    assert!(editor.read_with(cx, |v, _| v.note().text().text().ends_with("()")));
    let caret_between = editor.read_with(cx, |v, _| v.note().text().cursor_offset());
    let len_after_pair = editor.read_with(cx, |v, _| v.note().text().text().len());
    assert_eq!(caret_between, len_after_pair - 1);

    type_str(&editor, cx, "x)");
    assert!(editor.read_with(cx, |v, _| v.note().text().text().ends_with("(x)")));
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().cursor_offset()),
        editor.read_with(cx, |v, _| v.note().text().text().len())
    );

    type_str(&editor, cx, "\"");
    assert!(editor.read_with(cx, |v, _| v.note().text().text().ends_with("\"\"")));
    cx.simulate_keystrokes("backspace");
    assert!(editor.read_with(cx, |v, _| v.note().text().text().ends_with("(x)")));

    let end = editor.read_with(cx, |v, _| v.note().text().text().len());
    editor.update(cx, |view, _| {
        view.state().set_selection(end - 3, end);
    });
    type_str(&editor, cx, "[");
    assert!(editor.read_with(cx, |v, _| v.note().text().text().ends_with("[(x)]")));

    let end2 = editor.read_with(cx, |v, _| v.note().text().text().len());
    editor.update(cx, |view, _| {
        view.state().set_caret(end2);
    });
    type_str(&editor, cx, " [[");
    assert!(editor.read_with(cx, |v, _| v.inline_link_popover().is_some()));
    assert!(editor.read_with(cx, |v, _| v.note().text().text().ends_with(" [[")));
}

#[gpui::test]
fn find_and_replace_all_with_single_undo(cx: &mut TestAppContext) {
    let (editor, cx) = open_editor(cx, "foo bar FOO baz foo");

    editor.update(cx, |view, _| {
        view.state().set_selection(0, 3);
    });
    cx.simulate_keystrokes("cmd-f");
    assert_eq!(
        editor.read_with(cx, |v, _| v.find_bar().map(|f| f.query().to_owned())),
        Some("foo".to_owned())
    );
    assert_eq!(
        editor.read_with(cx, |v, _| v.find_bar().map(FindBarState::match_count_label)),
        Some("1 of 3".to_owned())
    );
    assert_eq!(
        editor.read_with(cx, |v, _| v.search_match_ranges().len()),
        3
    );

    cx.simulate_keystrokes("cmd-g");
    assert_eq!(
        editor.read_with(cx, |v, _| v.find_bar().map(FindBarState::match_count_label)),
        Some("2 of 3".to_owned())
    );

    cx.simulate_keystrokes("cmd-alt-f");
    assert!(editor.read_with(cx, |v, _| {
        v.find_bar().is_some_and(FindBarState::is_replace_open)
    }));

    editor.update(cx, |view, cx| {
        if let Some(fb) = view.find_bar_mut() {
            fb.set_active_field(FindBarField::Replacement);
            fb.set_replacement("qux");
        }
        let replaced = view.replace_all_matches(cx);
        assert_eq!(replaced, 3);
    });
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "qux bar qux baz qux"
    );

    cx.simulate_keystrokes("escape");
    assert!(editor.read_with(cx, |v, _| v.find_bar().is_none()));

    cx.simulate_keystrokes("cmd-z");
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "foo bar FOO baz foo"
    );
}

#[gpui::test]
fn right_click_context_menu_opens_and_dismisses_on_escape(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/hub.md");
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));

    let bounds = editor
        .read_with(cx, |v, _| v.last_bounds())
        .expect("editor bounds");
    let click_pt = point(bounds.left() + px(24.0), bounds.top() + px(12.0));
    cx.simulate_mouse_down(click_pt, MouseButton::Right, Modifiers::none());
    cx.run_until_parked();
    assert!(editor.read_with(cx, |v, _| v.has_context_menu()));

    cx.simulate_keystrokes("escape");
    assert!(!editor.read_with(cx, |v, _| v.has_context_menu()));

    editor.update(cx, |view, cx| {
        view.open_context_menu_at(
            40.0,
            40.0,
            Some(anthology_app::ResolvedLinkAt {
                span: 5..25,
                destination: LinkDestination::External("https://www.rust-lang.org".to_owned()),
            }),
            cx,
        );
    });
    cx.run_until_parked();
    assert!(editor.read_with(cx, |v, _| {
        v.context_menu()
            .and_then(|m| m.link.as_ref())
            .is_some_and(|l| matches!(l.destination, LinkDestination::External(_)))
    }));

    cx.simulate_keystrokes("escape");
    assert!(!editor.read_with(cx, |v, _| v.has_context_menu()));
}

#[test]
fn ordered_list_enter_after_single_multi_and_trailing_newline_paste() {
    let mut single = EditorState::from_text("1. ");
    single.set_caret(3);
    assert!(single.replace_range(3..3, "pasted item"));
    assert!(enter(&mut single).is_some());
    assert_eq!(single.text(), "1. pasted item\n2. ");
    assert_eq!(single.selection().head, single.text().len());

    let mut multi = EditorState::from_text("1. ");
    multi.set_caret(3);
    assert!(multi.replace_range(3..3, "first line\nsecond line"));
    assert!(enter(&mut multi).is_some());
    assert_eq!(multi.text(), "1. first line\nsecond line\n2. ");
    assert_eq!(multi.selection().head, multi.text().len());

    let mut indented_multi = EditorState::from_text("  1. ");
    indented_multi.set_caret(5);
    assert!(indented_multi.replace_range(5..5, "alpha\nbeta"));
    assert!(enter(&mut indented_multi).is_some());
    assert_eq!(indented_multi.text(), "  1. alpha\nbeta\n  2. ");
    assert_eq!(indented_multi.selection().head, indented_multi.text().len());

    let mut trailing = EditorState::from_text("1. ");
    trailing.set_caret(3);
    assert!(trailing.replace_range(3..3, "pasted item\n"));
    assert!(enter(&mut trailing).is_some());
    assert_eq!(trailing.text(), "1. pasted item\n\n");
    assert_eq!(trailing.selection().head, trailing.text().len());

    let mut heading = EditorState::from_text("1. ");
    heading.set_caret(3);
    assert!(heading.replace_range(3..3, "# Heading"));
    assert!(enter(&mut heading).is_some());
    assert_eq!(heading.text(), "1. # Heading\n2. ");
    assert_eq!(heading.selection().head, heading.text().len());
}

#[gpui::test]
fn ordered_list_gpui_paste_single_multi_crlf_and_trailing_newline_then_enter(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    fs::write(dir.path().join("notes/list.md"), "1. ").expect("write list");
    let (workspace, cx) = open_workspace(cx, dir.path(), "notes/list.md");
    let editor = workspace.read_with(cx, |w, _| w.focused_editor().cloned().expect("editor"));
    editor.update(cx, |v, cx| {
        v.set_vim_enabled(false, cx);
        v.state().set_caret(3);
    });

    cx.write_to_clipboard(ClipboardItem::new_string("single item".to_owned()));
    cx.simulate_keystrokes("cmd-v");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "1. single item\n2. "
    );

    cx.write_to_clipboard(ClipboardItem::new_string("line one\r\nline two".to_owned()));
    cx.simulate_keystrokes("cmd-v");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "1. single item\n2. line one\nline two\n3. "
    );

    cx.write_to_clipboard(ClipboardItem::new_string("trailing\r\n".to_owned()));
    cx.simulate_keystrokes("cmd-v");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |v, _| v.note().text().text()),
        "1. single item\n2. line one\nline two\n3. trailing\n\n"
    );
}
