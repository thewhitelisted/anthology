use std::fs;
use std::io::Cursor;
use std::path::Path;

use anthology_app::vault::DiskVault;
use anthology_app::{
    CloseActiveTab, EditorState, EditorView, NoteView, OpenLinkPicker, Paste, Save, SplitRight,
    WorkspaceView, allows_quit, bind_editor_keys, bind_workspace_keys, derive_draft_stem,
    prepare_app_quit, resolve_draft_save_path,
};
use gpui::{
    ClipboardItem, Entity, Focusable, Image, ImageFormat, TestAppContext, VisualTestContext,
};
use image::{ImageBuffer, ImageFormat as ImgFmt, Rgba};
use tempfile::{TempDir, tempdir};

fn make_png() -> Vec<u8> {
    let img: ImageBuffer<Rgba<u8>, Vec<u8>> =
        ImageBuffer::from_pixel(8, 8, Rgba([40, 140, 220, 255]));
    let mut bytes = Vec::new();
    image::DynamicImage::ImageRgba8(img)
        .write_to(&mut Cursor::new(&mut bytes), ImgFmt::Png)
        .expect("encode png");
    bytes
}

fn seed(files: &[(&str, &str)]) -> TempDir {
    let dir = tempdir().expect("tempdir");
    for (rel, text) in files {
        let path = dir.path().join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("seed note");
    }
    dir
}

fn open_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|app| {
        bind_editor_keys(app);
        bind_workspace_keys(app);
    });
    let vault = DiskVault::open(root).expect("open vault");
    let (workspace, cx) = cx.add_window_view(move |window, cx| {
        let view = WorkspaceView::new(Some(Box::new(vault)), None, None, window, cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn focused(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Entity<EditorView> {
    workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor")
}

fn new_draft_in(
    workspace: &Entity<WorkspaceView>,
    folder: &str,
    text: &str,
    cx: &mut VisualTestContext,
) -> Entity<EditorView> {
    workspace.update_in(cx, |ws, window, cx| {
        ws.new_note_in_folder(Path::new(folder), window, cx)
            .expect("new draft");
    });
    cx.run_until_parked();
    let editor = focused(workspace, cx);
    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        ed.state().insert_text(text);
        cx.notify();
    });
    cx.run_until_parked();
    editor
}

fn text_of(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> String {
    editor.read_with(cx, |ed, _| ed.note().text().text())
}

fn is_draft(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> bool {
    editor.read_with(cx, |ed, _| ed.note().text().is_draft())
}

fn names_in(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(dir)
        .expect("read dir")
        .map(|entry| {
            entry
                .expect("entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

#[gpui::test]
fn images_pasted_and_dropped_into_a_draft_are_attached_without_saving_the_draft(
    cx: &mut TestAppContext,
) {
    let desktop = tempdir().expect("tempdir");
    let source = desktop.path().join("shot.png");
    fs::write(&source, make_png()).expect("write source");
    let dir = seed(&[("notes/old.md", "# Old\n")]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = new_draft_in(&workspace, "notes", "# Pics\n", cx);

    let image = Image::from_bytes(ImageFormat::Png, make_png());
    cx.write_to_clipboard(ClipboardItem::new_image(&image));
    cx.dispatch_action(Paste);
    cx.run_until_parked();
    editor.update(cx, |ed, cx| {
        assert!(ed.handle_external_image_drop(std::slice::from_ref(&source), cx));
    });
    cx.run_until_parked();

    let text = text_of(&editor, cx);
    let pasted = text
        .strip_prefix("# Pics\n![](")
        .and_then(|rest| rest.strip_suffix(")![shot](attachments/shot.png)"))
        .unwrap_or_else(|| panic!("unexpected draft text {text:?}"));
    assert!(pasted.starts_with("attachments/image-"));
    assert!(dir.path().join(pasted).is_file());
    assert!(dir.path().join("attachments/shot.png").is_file());
    assert!(is_draft(&editor, cx));
    assert_eq!(names_in(&dir.path().join("notes")), vec!["old.md"]);

    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert_eq!(
        fs::read_to_string(dir.path().join("notes/Pics.md")).expect("saved draft"),
        text
    );
}

#[gpui::test]
fn links_made_and_followed_in_a_draft_are_relative_to_its_target_folder(cx: &mut TestAppContext) {
    let dir = seed(&[
        ("journal/daily.md", "# Daily\n"),
        ("projects/sibling.md", "# Projects sibling\n"),
        ("sibling.md", "# Root sibling\n"),
    ]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = new_draft_in(&workspace, "projects", "See ", cx);

    cx.dispatch_action(OpenLinkPicker);
    cx.run_until_parked();
    cx.simulate_keystrokes("d a i l y enter");
    cx.run_until_parked();
    let text = text_of(&editor, cx);
    assert!(
        text.starts_with("See [") && text.ends_with("](<../journal/daily.md>)"),
        "unexpected link in {text:?}"
    );

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("\n");
        cx.notify();
    });
    cx.simulate_input("[[daily");
    cx.run_until_parked();
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert_eq!(
        text_of(&editor, cx)
            .matches("](<../journal/daily.md>)")
            .count(),
        2
    );
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_link_target("sibling.md", false, window, cx));
    });
    cx.run_until_parked();
    let opened = focused(&workspace, cx);
    assert_eq!(text_of(&opened, cx), "# Projects sibling\n");
    assert!(is_draft(&editor, cx));
}

#[gpui::test]
fn renaming_other_entries_keeps_drafts_in_memory_and_moves_their_target_folder(
    cx: &mut TestAppContext,
) {
    let dir = seed(&[("work/a.md", "# A\n")]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = new_draft_in(&workspace, "work", "# Plan\nbody", cx);

    workspace.update_in(cx, |ws, window, cx| {
        ws.rename_note_path(Path::new("work/a.md"), "b", window, cx)
            .expect("rename note");
    });
    cx.run_until_parked();
    assert!(is_draft(&editor, cx));
    assert_eq!(names_in(&dir.path().join("work")), vec!["b.md"]);

    workspace.update_in(cx, |ws, window, cx| {
        ws.undo_last_rename(window, cx).expect("undo rename");
        ws.new_folder_in_folder(Path::new(""), window, cx)
            .expect("new folder");
    });
    cx.run_until_parked();
    assert!(is_draft(&editor, cx));
    assert_eq!(names_in(&dir.path().join("work")), vec!["a.md"]);

    let folder = names_in(dir.path())
        .into_iter()
        .find(|name| name != "work" && !name.starts_with('.'))
        .expect("created folder");
    workspace.update_in(cx, |ws, window, cx| {
        ws.move_entry_to_folder(
            Path::new("work"),
            true,
            false,
            Path::new(&folder),
            window,
            cx,
        )
        .expect("move folder");
    });
    cx.run_until_parked();
    let moved = dir.path().join(&folder).join("work");
    assert_eq!(names_in(&moved), vec!["a.md"]);

    editor.update(cx, |ed, _| {
        ed.state().save().expect("save draft");
    });
    assert_eq!(names_in(&moved), vec!["Plan.md", "a.md"]);
    assert!(!dir.path().join("work").exists());
}

#[gpui::test]
fn split_views_of_a_draft_are_one_note_and_are_saved_once(cx: &mut TestAppContext) {
    let dir = seed(&[]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    let left = new_draft_in(&workspace, "", "# Shared\n", cx);
    cx.dispatch_action(SplitRight);
    cx.run_until_parked();
    let right = focused(&workspace, cx);
    assert_ne!(left, right);
    let (left_id, right_id) = (
        left.read_with(cx, |ed, _| ed.note_id()),
        right.read_with(cx, |ed, _| ed.note_id()),
    );
    assert_eq!(left_id, right_id);

    right.update(cx, |ed, cx| {
        let end = ed.state().text().len();
        ed.state().set_caret(end);
        ed.state().insert_text("from the right");
        cx.notify();
    });
    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.active_modal().is_none()));
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);
    assert_eq!(text_of(&left, cx), "# Shared\nfrom the right");

    cx.dispatch_action(SplitRight);
    cx.run_until_parked();
    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert!(!is_draft(&left, cx));
    assert_eq!(names_in(dir.path()), vec!["Shared.md"]);
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("Shared.md"), true, None, window, cx));
    });
    cx.run_until_parked();
    let again = focused(&workspace, cx);
    assert_eq!(again.read_with(cx, |ed, _| ed.note_id()), left_id);

    left.update(cx, |ed, cx| {
        ed.state().insert_text("more ");
        assert!(ed.flush_autosave(cx));
    });
    cx.run_until_parked();
    assert_eq!(names_in(dir.path()), vec!["Shared.md"]);
}

#[gpui::test]
fn saving_a_draft_never_overwrites_a_note_with_the_same_name(cx: &mut TestAppContext) {
    let dir = seed(&[
        ("project ideas.md", "keep one"),
        ("Project Ideas 2.md", "keep two"),
    ]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = new_draft_in(&workspace, "", "# Project Ideas\nmine", cx);
    cx.dispatch_action(Save);
    cx.run_until_parked();

    let read = |name: &str| fs::read_to_string(dir.path().join(name)).expect("read note");
    assert_eq!(read("project ideas.md"), "keep one");
    assert_eq!(read("Project Ideas 2.md"), "keep two");
    assert_eq!(read("Project Ideas 3.md"), "# Project Ideas\nmine");
    assert!(!is_draft(&editor, cx));
}

#[gpui::test]
fn closing_the_window_or_quitting_is_refused_while_a_draft_has_text(cx: &mut TestAppContext) {
    let dir = seed(&[]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = new_draft_in(&workspace, "", "do not lose me", cx);

    workspace.update_in(cx, |ws, window, cx| {
        assert!(!ws.allows_window_close(window, cx));
    });
    assert!(!cx.cx.update(allows_quit));
    assert!(is_draft(&editor, cx));
    assert_eq!(text_of(&editor, cx), "do not lose me");
    assert_eq!(names_in(dir.path()), Vec::<String>::new());
}

#[gpui::test]
fn a_quit_that_cannot_be_refused_saves_drafts_with_text(cx: &mut TestAppContext) {
    let dir = seed(&[]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    new_draft_in(&workspace, "", "   \n", cx);
    new_draft_in(&workspace, "", "# First\none", cx);
    new_draft_in(&workspace, "", "# First\ntwo", cx);

    assert!(cx.cx.update(prepare_app_quit));

    assert_eq!(names_in(dir.path()), vec!["First 2.md", "First.md"]);
    let read = |name: &str| fs::read_to_string(dir.path().join(name)).expect("read note");
    let mut bodies = [read("First.md"), read("First 2.md")];
    bodies.sort();
    assert_eq!(bodies, ["# First\none", "# First\ntwo"]);
}

#[gpui::test]
fn sessions_and_the_agenda_only_know_a_draft_once_it_is_saved(cx: &mut TestAppContext) {
    let dir = seed(&[("a.md", "# A\n")]);
    let (workspace, cx) = open_workspace(cx, dir.path());
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("a.md"), false, None, window, cx));
        ws.toggle_agenda(window, cx);
    });
    cx.run_until_parked();
    let editor = new_draft_in(&workspace, "", "# Chores\n- [ ] sweep\n", cx);

    let session_paths = |cx: &mut VisualTestContext| {
        workspace.read_with(cx, |ws, cx| {
            let session = ws.session_snapshot(cx).expect("session");
            session
                .panes
                .iter()
                .flat_map(|pane| pane.tabs.iter().map(|tab| tab.path.clone()))
                .collect::<Vec<_>>()
        })
    };
    let agenda_has = |cx: &mut VisualTestContext| {
        workspace.read_with(cx, |ws, _| {
            ws.agenda_state()
                .expect("agenda")
                .indexed_bytes(Path::new("Chores.md"))
        })
    };
    assert_eq!(session_paths(cx), vec!["a.md"]);
    assert_eq!(agenda_has(cx), None);

    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert!(!is_draft(&editor, cx));
    assert_eq!(session_paths(cx), vec!["a.md", "Chores.md"]);
    assert_eq!(
        agenda_has(cx).as_deref(),
        Some(b"# Chores\n- [ ] sweep\n".as_slice())
    );
}

#[gpui::test]
fn the_versions_panel_follows_a_draft_from_no_history_to_its_saved_file(cx: &mut TestAppContext) {
    let dir = seed(&[("a.md", "# A\n")]);
    let snapshots = tempdir().expect("tempdir");
    let (workspace, cx) = open_workspace(cx, dir.path());
    workspace.update_in(cx, |ws, window, cx| {
        ws.init_snapshots_in_memory(&snapshots.path().join("repo.git"), window, cx)
            .expect("init snapshots");
        assert!(ws.open_note_path(Path::new("a.md"), false, None, window, cx));
        ws.mark_path_dirty("a.md", cx);
        ws.save_version(window, cx);
        ws.toggle_versions_panel(window, cx);
    });
    cx.run_until_parked();
    let listed = |cx: &mut VisualTestContext| {
        workspace.read_with(cx, |ws, _| ws.versions_panel().snapshots().len())
    };
    assert_eq!(listed(cx), 1);

    new_draft_in(&workspace, "", "# Fresh\n", cx);
    assert_eq!(listed(cx), 0);

    let editor = focused(&workspace, cx);
    editor.update(cx, |ed, cx| {
        let name = anthology_vim::CommandName::new("file.save").expect("command");
        ed.execute_command(&name, cx);
    });
    workspace.update_in(cx, |ws, window, cx| ws.save_version(window, cx));
    cx.run_until_parked();
    assert_eq!(listed(cx), 1);
}

#[test]
fn a_smart_name_is_cut_between_graphemes_and_matches_decomposed_names() {
    let family = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
    let title = format!("# {}{family}", "a".repeat(58));
    assert_eq!(derive_draft_stem(&title), "a".repeat(58));

    let dir = seed(&[("Cafe\u{301}.md", "keep")]);
    assert_eq!(
        resolve_draft_save_path(dir.path(), "# caf\u{e9}"),
        dir.path().join("caf\u{e9} 2.md")
    );
}

fn paste_into(
    cx: &mut TestAppContext,
    text: &str,
    selection: (usize, usize),
    clipboard: &str,
) -> String {
    cx.update(bind_editor_keys);
    let text = text.to_owned();
    let (editor, cx) = cx.add_window_view(move |window, cx| {
        let view = EditorView::new(NoteView::open(EditorState::from_text(text)), cx);
        window.focus(&view.focus_handle(cx));
        view
    });
    editor.update(cx, |ed, _| {
        ed.state().set_selection(selection.0, selection.1);
    });
    cx.write_to_clipboard(ClipboardItem::new_string(clipboard.to_owned()));
    cx.dispatch_action(Paste);
    cx.run_until_parked();
    text_of(&editor, cx)
}

#[gpui::test]
fn url_paste_shares_the_line_ending_rules_of_every_other_paste(cx: &mut TestAppContext) {
    let url = "https://example.com";
    assert_eq!(
        paste_into(cx, "a\r\nb\r\n", (3, 3), "https://example.com\n"),
        format!("a\r\n<{url}>b\r\n")
    );
    assert_eq!(
        paste_into(cx, "a\r\nb\r\n", (3, 4), url),
        format!("a\r\n[b]({url})\r\n")
    );
    assert_eq!(
        paste_into(cx, "a\r\nb\r\n", (3, 3), "https://x.y\nz\n"),
        "a\r\nhttps://x.y\r\nz\r\nb\r\n"
    );
    assert_eq!(
        paste_into(cx, "```\r\n\r\n```\r\n", (5, 5), "https://example.com\n"),
        format!("```\r\n{url}\r\n\r\n```\r\n")
    );
}
