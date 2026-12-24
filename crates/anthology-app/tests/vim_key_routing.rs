use std::fs;
use std::path::Path;

use anthology_app::workspace_view::UNSAVED_CLOSE_VIM;
use anthology_app::{
    EditorState, EditorView, WorkspaceView, bind_editor_keys, bind_workspace_keys,
};
use gpui::{Entity, EntityInputHandler, TestAppContext, VisualTestContext};

fn open_workspace(
    cx: &mut TestAppContext,
    state: EditorState,
    vim: bool,
) -> (Entity<WorkspaceView>, &mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
    });
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let view = WorkspaceView::new(None, Some(state), None, window, cx);
        view.focus_current(window, cx);
        view
    });
    let editor = focused_editor(&workspace, cx).expect("the opened note has a tab");
    editor.update(cx, |editor, cx| editor.set_vim_enabled(vim, cx));
    cx.run_until_parked();
    (workspace, cx)
}

fn focused_editor(
    workspace: &Entity<WorkspaceView>,
    cx: &mut VisualTestContext,
) -> Option<Entity<EditorView>> {
    workspace.read_with(cx, |workspace, _| workspace.focused_editor().cloned())
}

fn editor(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Entity<EditorView> {
    focused_editor(workspace, cx).expect("a tab is focused")
}

fn text(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> String {
    editor(workspace, cx).read_with(cx, |editor, _| editor.note().text().text())
}

fn command_line(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Option<String> {
    editor(workspace, cx).read_with(cx, |editor, _| editor.vim().command_line_display())
}

fn note_on_disk(dir: &Path, body: &str) -> (std::path::PathBuf, EditorState) {
    let path = dir.join("note.md");
    fs::write(&path, body).expect("write note");
    let state = EditorState::open_file(&path).expect("open note");
    (path, state)
}

#[gpui::test]
fn colon_w_then_enter_saves_and_leaves_the_text_alone(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (path, state) = note_on_disk(dir.path(), "hello\n");
    let (workspace, cx) = open_workspace(cx, state, true);

    cx.simulate_keystrokes("g g x");
    assert_eq!(text(&workspace, cx), "ello\n");
    cx.simulate_keystrokes(": w enter");

    assert_eq!(fs::read_to_string(&path).expect("read"), "ello\n");
    assert_eq!(text(&workspace, cx), "ello\n");
    assert_eq!(command_line(&workspace, cx), None);
    let dirty = editor(&workspace, cx).read_with(cx, |editor, _| editor.note().text().is_dirty());
    assert!(!dirty);
}

#[gpui::test]
fn colon_q_then_enter_closes_a_clean_tab(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (_, state) = note_on_disk(dir.path(), "hello\n");
    let (workspace, cx) = open_workspace(cx, state, true);

    cx.simulate_keystrokes(": q enter");

    assert!(focused_editor(&workspace, cx).is_none());
}

#[gpui::test]
fn colon_q_then_enter_on_an_unsaved_scratch_tab_is_refused_by_the_guard(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("hello\n"), true);

    cx.simulate_keystrokes("g g x : q enter");

    let editor = focused_editor(&workspace, cx).expect("the unsaved tab stays open");
    let status = editor.read_with(cx, |editor, _| {
        editor.note().text().status_message().to_owned()
    });
    assert_eq!(status, UNSAVED_CLOSE_VIM);
    assert_eq!(text(&workspace, cx), "ello\n");
}

#[gpui::test]
fn colon_q_then_enter_on_a_dirty_file_flushes_and_closes(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (path, state) = note_on_disk(dir.path(), "hello\n");
    let (workspace, cx) = open_workspace(cx, state, true);

    cx.simulate_keystrokes("g g x : q enter");

    assert!(focused_editor(&workspace, cx).is_none());
    assert_eq!(fs::read_to_string(&path).expect("read"), "ello\n");
}

#[gpui::test]
fn backspace_on_the_command_line_edits_the_command(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("hello\n"), true);

    cx.simulate_keystrokes(": w x backspace");
    assert_eq!(command_line(&workspace, cx), Some(":w".to_owned()));
    assert_eq!(text(&workspace, cx), "hello\n");

    cx.simulate_keystrokes("backspace backspace");
    assert_eq!(command_line(&workspace, cx), None);
    assert_eq!(text(&workspace, cx), "hello\n");
}

#[gpui::test]
fn tab_and_backspace_in_search_stay_out_of_the_note(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("one two\n"), true);

    cx.simulate_keystrokes("/ t tab");
    assert_eq!(command_line(&workspace, cx), Some("/t".to_owned()));
    assert_eq!(text(&workspace, cx), "one two\n");

    cx.simulate_keystrokes("w x backspace enter");
    assert_eq!(command_line(&workspace, cx), None);
    assert_eq!(text(&workspace, cx), "one two\n");
    let caret = editor(&workspace, cx).update(cx, |editor, _| editor.state().selection().head);
    assert_eq!(caret, 4);
}

#[gpui::test]
fn insert_mode_enter_is_repeated_by_dot(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("a\nb\n"), true);

    cx.simulate_keystrokes("i x enter escape");
    assert_eq!(text(&workspace, cx), "x\na\nb\n");

    cx.simulate_keystrokes("j 0 .");
    assert_eq!(text(&workspace, cx), "x\na\nx\nb\n");
}

#[gpui::test]
fn insert_mode_tab_types_through_vim_and_is_repeated_by_dot(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("a\nb\n"), true);

    cx.simulate_keystrokes("i tab escape");
    assert_eq!(text(&workspace, cx), "    a\nb\n");

    cx.simulate_keystrokes("j 0 .");
    assert_eq!(text(&workspace, cx), "    a\n    b\n");
}

#[gpui::test]
fn insert_mode_tab_over_a_selection_replaces_it_with_the_editor_indent(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("abc\nxyz\n"), true);

    cx.simulate_keystrokes("i shift-right shift-right tab");
    assert_eq!(text(&workspace, cx), "    c\nxyz\n");
    let caret = editor(&workspace, cx).update(cx, |editor, _| editor.state().selection().head);
    assert_eq!(caret, 4);

    cx.simulate_keystrokes("escape j 0 .");
    assert_eq!(text(&workspace, cx), "    c\n    z\n");
}

#[gpui::test]
fn vim_on_and_off_tab_over_a_selection_type_the_same_text(cx: &mut TestAppContext) {
    let mut typed = Vec::new();
    for vim in [false, true] {
        let mut cx = cx.clone();
        let (workspace, cx) = open_workspace(&mut cx, EditorState::from_text("abc\n"), vim);
        if vim {
            cx.simulate_keystrokes("i");
        }
        cx.simulate_keystrokes("shift-right tab");
        typed.push(text(&workspace, cx));
        cx.simulate_keystrokes("tab");
        typed.push(text(&workspace, cx));
    }
    assert_eq!(typed[..2], typed[2..]);
}

#[gpui::test]
fn enter_while_an_ime_composition_is_marked_stays_with_the_editor(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("ab\n"), true);
    let editor = editor(&workspace, cx);

    cx.simulate_keystrokes("R");
    cx.update(|window, cx| {
        editor.update(cx, |editor, cx| {
            editor.replace_and_mark_text_in_range(None, "k", None, window, cx);
        });
    });
    cx.simulate_keystrokes("enter");

    assert_eq!(text(&workspace, cx), "k\nab\n");
}

#[gpui::test]
fn replace_mode_backspace_restores_and_stops_at_session_start(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("ab\n"), true);

    cx.simulate_keystrokes("l R x backspace backspace");

    assert_eq!(text(&workspace, cx), "ab\n");
    let caret = editor(&workspace, cx).update(cx, |editor, _| editor.state().selection().head);
    assert_eq!(caret, 1);
}

#[gpui::test]
fn normal_mode_enter_tab_and_backspace_leave_the_note_alone(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("ab\n"), true);

    cx.simulate_keystrokes("l enter tab backspace");

    assert_eq!(text(&workspace, cx), "ab\n");
}

#[gpui::test]
fn with_vim_off_enter_tab_and_backspace_edit_the_note(cx: &mut TestAppContext) {
    let (workspace, cx) = open_workspace(cx, EditorState::from_text("ab"), false);

    cx.simulate_keystrokes("right enter");
    assert_eq!(text(&workspace, cx), "a\nb");

    cx.simulate_keystrokes("tab");
    assert_eq!(text(&workspace, cx), "a\n    b");

    cx.simulate_keystrokes("backspace backspace");
    assert_eq!(text(&workspace, cx), "a\n  b");
}
