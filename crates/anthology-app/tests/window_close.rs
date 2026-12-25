use std::fs;

use anthology_app::workspace_view::{CONFLICTED_CLOSE, UNSAVED_CLOSE, UNSAVED_CLOSE_VIM};
use anthology_app::{
    EditorState, EditorView, Quit, SplitRight, WorkspaceView, allows_quit, bind_editor_keys,
    bind_quit, bind_workspace_keys,
};
use gpui::{Entity, Focusable, TestAppContext, VisualTestContext};

fn open_workspace(
    cx: &mut TestAppContext,
    state: EditorState,
) -> (Entity<WorkspaceView>, &mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let view = WorkspaceView::new(None, Some(state), None, window, cx);
        view.focus_current(window, cx);
        view
    });
    let note = editor(&workspace, cx);
    note.update(cx, |editor, cx| editor.set_vim_enabled(false, cx));
    cx.run_until_parked();
    (workspace, cx)
}

fn editor(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Entity<EditorView> {
    workspace.read_with(cx, |workspace, _| {
        workspace
            .focused_editor()
            .cloned()
            .expect("a tab is focused")
    })
}

fn status(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> String {
    editor.read_with(cx, |editor, _| {
        editor.note().text().status_message().to_owned()
    })
}

fn make_dirty(editor: &Entity<EditorView>, cx: &mut VisualTestContext) {
    editor.update(cx, |editor, _| editor.state().insert_text("x"));
    assert!(editor.read_with(cx, |editor, _| editor.note().text().is_dirty()));
}

fn unfocus_tabs(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) {
    workspace.update_in(cx, |workspace, window, cx| {
        window.focus(&workspace.focus_handle(cx))
    });
    cx.run_until_parked();
}

fn editor_focused(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> bool {
    editor.update_in(cx, |editor, window, cx| {
        editor.focus_handle(cx).is_focused(window)
    })
}

fn window_open(cx: &mut VisualTestContext) -> bool {
    cx.update(|window, cx| cx.windows().contains(&window.window_handle()))
}

#[gpui::test]
fn the_close_button_closes_a_window_of_clean_tabs(cx: &mut TestAppContext) {
    let (_, cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    assert!(cx.simulate_close());
}

#[gpui::test]
fn the_close_button_on_an_unsaved_tab_keeps_the_window_and_focuses_the_tab(
    cx: &mut TestAppContext,
) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    let note = editor(&workspace, cx);
    make_dirty(&note, cx);
    unfocus_tabs(&workspace, cx);
    assert!(!editor_focused(&note, cx));

    assert!(!cx.simulate_close());

    assert!(window_open(cx));
    assert!(editor_focused(&note, cx));
    assert_eq!(status(&note, cx), UNSAVED_CLOSE);
}

#[gpui::test]
fn the_close_button_refuses_even_when_a_split_also_holds_the_unsaved_note(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    make_dirty(&editor(&workspace, cx), cx);
    cx.dispatch_action(SplitRight);
    let split = editor(&workspace, cx);
    unfocus_tabs(&workspace, cx);

    assert!(!cx.simulate_close());

    assert!(editor_focused(&split, cx));
    assert_eq!(status(&split, cx), UNSAVED_CLOSE);
}

#[gpui::test]
fn the_close_button_uses_the_vim_wording_with_vim_on(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    let note = editor(&workspace, cx);
    note.update(cx, |editor, cx| editor.set_vim_enabled(true, cx));
    make_dirty(&note, cx);

    assert!(!cx.simulate_close());

    assert_eq!(status(&note, cx), UNSAVED_CLOSE_VIM);
}

#[gpui::test]
fn the_close_button_on_a_conflicted_tab_shows_the_conflict_notice(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("note.md");
    fs::write(&path, "hello\n").expect("write note");
    let (workspace, cx) = open_workspace(cx, EditorState::open_file(&path).expect("open note"));
    let note = editor(&workspace, cx);
    make_dirty(&note, cx);
    fs::write(&path, "changed on disk\n").expect("write note");
    assert!(note.update(cx, |editor, _| editor.state().save().is_err()));

    assert!(!cx.simulate_close());

    assert_eq!(status(&note, cx), CONFLICTED_CLOSE);
}

#[gpui::test]
fn quit_on_an_unsaved_tab_is_refused_and_focuses_the_tab(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    let note = editor(&workspace, cx);
    make_dirty(&note, cx);
    unfocus_tabs(&workspace, cx);

    cx.dispatch_action(Quit);

    assert!(window_open(cx));
    assert_eq!(status(&note, cx), UNSAVED_CLOSE);
    assert!(editor_focused(&note, cx));
    assert!(!cx.cx.update(allows_quit));
}

#[gpui::test]
fn quit_is_allowed_when_every_window_is_clean(cx: &mut TestAppContext) {
    let (_, cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    assert!(cx.cx.update(allows_quit));
}

#[gpui::test]
fn quit_is_refused_by_an_unsaved_tab_in_another_window(cx: &mut TestAppContext) {
    let (dirty, dirty_cx) = open_workspace(cx, EditorState::from_text("hello\n"));
    let note = editor(&dirty, dirty_cx);
    make_dirty(&note, dirty_cx);
    let dirty_window = dirty_cx.update(|window, _| window.window_handle());
    let (_, clean_cx) = cx.add_window_view(|window, cx| {
        WorkspaceView::new(
            None,
            Some(EditorState::from_text("clean\n")),
            None,
            window,
            cx,
        )
    });

    let clean_window = clean_cx.update(|window, _| window.window_handle());
    clean_cx.update(|window, _| window.activate_window());
    assert!(clean_cx.cx.update(|cx| cx.active_window()) == Some(clean_window));

    assert!(!clean_cx.cx.update(allows_quit));

    assert!(clean_cx.cx.update(|cx| cx.active_window()) == Some(dirty_window));

    assert_eq!(status(&note, clean_cx), UNSAVED_CLOSE);
}

#[gpui::test]
fn vim_ex_quit_flushes_dirty_file_and_closes_tab(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let ok_path = dir.path().join("flush_ok.md");
    fs::write(&ok_path, "hello\n").expect("write ok note");
    let (workspace, cx) = open_workspace(cx, EditorState::open_file(&ok_path).expect("open ok"));
    let note = editor(&workspace, cx);
    note.update(cx, |editor, cx| editor.set_vim_enabled(true, cx));
    make_dirty(&note, cx);
    cx.simulate_keystrokes(": q enter");
    cx.run_until_parked();

    assert_eq!(
        fs::read_to_string(&ok_path).expect("read flushed"),
        "xhello\n"
    );
    assert!(workspace.read_with(cx, |ws, _| ws.focused_editor().is_none()));
}

#[gpui::test]
fn vim_ex_quit_keeps_tab_open_and_shows_error_when_flush_fails(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let err_path = dir.path().join("flush_err.md");
    fs::write(&err_path, "hello\n").expect("write err note");
    let (err_ws, err_cx) = open_workspace(cx, EditorState::open_file(&err_path).expect("open err"));
    let err_note = editor(&err_ws, err_cx);
    err_note.update(err_cx, |editor, cx| editor.set_vim_enabled(true, cx));
    make_dirty(&err_note, err_cx);
    fs::remove_file(&err_path).expect("remove err note");
    fs::create_dir(&err_path).expect("block save with dir");

    err_cx.simulate_keystrokes(": q enter");
    err_cx.run_until_parked();

    assert!(err_ws.read_with(err_cx, |ws, _| ws.focused_editor().is_some()));
    assert!(status(&err_note, err_cx).contains("Save failed"));
}
