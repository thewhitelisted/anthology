use anthology_app::{
    EditorState, EditorView, SplitRight, WorkspaceView, bind_editor_keys, bind_workspace_keys,
};
use gpui::{Entity, TestAppContext, VisualTestContext};

fn focused(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Entity<EditorView> {
    workspace.read_with(cx, |workspace, _| {
        workspace
            .focused_editor()
            .cloned()
            .expect("a tab is focused")
    })
}

fn caret(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> usize {
    editor.update(cx, |editor, _| editor.state().selection().head)
}

#[gpui::test]
fn cmd_l_in_one_split_shows_in_the_other_and_carries_its_caret(cx: &mut TestAppContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
    });
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let view = WorkspaceView::new(
            None,
            Some(EditorState::from_text("foo\nbar\n")),
            None,
            window,
            cx,
        );
        view.focus_current(window, cx);
        view
    });
    let original = focused(&workspace, cx);
    original.update(cx, |editor, cx| {
        editor.set_vim_enabled(false, cx);
        editor.state().set_caret(5);
    });
    cx.dispatch_action(SplitRight);
    let split = focused(&workspace, cx);
    assert_ne!(split, original);
    split.update(cx, |editor, cx| {
        editor.set_vim_enabled(false, cx);
        editor.state().set_caret(1);
    });

    cx.simulate_keystrokes("cmd-l");

    assert_eq!(
        split.update(cx, |editor, _| editor.state().text()),
        "- [ ] foo\nbar\n"
    );
    assert_eq!(caret(&split, cx), 7);
    assert_eq!(
        original.update(cx, |editor, _| editor.state().text()),
        "- [ ] foo\nbar\n"
    );
    assert_eq!(caret(&original, cx), 11);
}
