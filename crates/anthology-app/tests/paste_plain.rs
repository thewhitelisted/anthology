use std::fs;
use std::io::Cursor;
use std::path::Path;

use anthology_app::vault::DiskVault;
use anthology_app::{
    CommandRegistry, EditorState, EditorView, LineEditOutcome, LineInput, NoteView,
    OpenCommandPalette, OpenFileFinder, WorkspaceView, bind_editor_keys, bind_workspace_keys,
    editor_key_bindings,
};
use anthology_vim::{CommandCatalogue, CommandName, Mode};
use gpui::{
    ClipboardItem, Entity, Focusable, Image, ImageFormat, Keystroke, TestAppContext,
    VisualTestContext,
};
use image::{DynamicImage, ImageBuffer, Rgba};

const URL: &str = "https://example.com";
const PLAIN: &str = "cmd-alt-shift-v";
const SMART: &str = "cmd-v";

fn make_png() -> Vec<u8> {
    let pixel = ImageBuffer::from_pixel(8, 8, Rgba([40u8, 140, 220, 255]));
    let mut bytes = Cursor::new(Vec::new());
    DynamicImage::ImageRgba8(pixel)
        .write_to(&mut bytes, image::ImageFormat::Png)
        .expect("encode png");
    bytes.into_inner()
}

fn open<'a>(
    cx: &'a mut TestAppContext,
    dir: &Path,
    body: &[u8],
    vim: bool,
) -> (Entity<EditorView>, &'a mut VisualTestContext) {
    let path = dir.join("note.md");
    fs::write(&path, body).expect("write note");
    cx.update(bind_editor_keys);
    let (editor, cx) = cx.add_window_view(|window, cx| {
        let state = EditorState::open_file(&path).expect("open note");
        let mut view = EditorView::new(NoteView::open(state), cx);
        view.set_vault_root(dir.to_path_buf());
        view.set_vim_enabled(vim, cx);
        view.focus_handle(cx).focus(window);
        view
    });
    cx.run_until_parked();
    (editor, cx)
}

fn copy(cx: &mut VisualTestContext, text: &str) {
    cx.write_to_clipboard(ClipboardItem::new_string(text.to_owned()));
}

fn text(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> String {
    editor.update(cx, |view, _| view.state().text())
}

fn select(editor: &Entity<EditorView>, cx: &mut VisualTestContext, from: usize, to: usize) {
    editor.update(cx, |view, _| view.state().set_selection(from, to));
}

fn snapshot(
    editor: &Entity<EditorView>,
    cx: &mut VisualTestContext,
) -> (String, usize, usize, Mode) {
    editor.update(cx, |view, _| {
        let mode = view.vim().mode();
        let state = view.state();
        let selection = state.selection();
        (state.text(), selection.anchor, selection.head, mode)
    })
}

fn pasted(
    cx: &mut TestAppContext,
    body: &str,
    selection: (usize, usize),
    clipboard: &str,
    keys: &str,
) -> String {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), body.as_bytes(), false);
    select(&editor, cx, selection.0, selection.1);
    copy(cx, clipboard);
    cx.simulate_keystrokes(keys);
    text(&editor, cx)
}

#[test]
fn shift_option_cmd_v_has_exactly_one_binding() {
    let keystroke = Keystroke::parse(PLAIN).expect("keystroke");
    let bound: Vec<&str> = editor_key_bindings()
        .iter()
        .filter(|b| b.keystrokes().iter().any(|k| k.inner() == &keystroke))
        .map(|b| b.action().name())
        .collect();
    assert_eq!(bound.len(), 1, "{bound:?}");
    assert!(bound[0].ends_with("PasteWithoutFormatting"), "{bound:?}");
}

#[test]
fn the_palette_lists_paste_without_formatting_with_its_shortcut() {
    let registry = CommandRegistry::new();
    let name = CommandName::new("edit.paste_plain").expect("command");
    assert_eq!(
        registry.label(&name).as_deref(),
        Some("Paste Without Formatting")
    );
    assert_eq!(registry.shortcut(&name), Some("\u{21E7}\u{2325}\u{2318}V"));
}

#[gpui::test]
fn a_url_is_pasted_raw_while_cmd_v_still_links_it(cx: &mut TestAppContext) {
    assert_eq!(pasted(cx, "ab\n", (1, 1), URL, PLAIN), format!("a{URL}b\n"));
    assert_eq!(pasted(cx, "ab\n", (0, 2), URL, PLAIN), format!("{URL}\n"));
    assert_eq!(
        pasted(cx, "ab\n", (1, 1), URL, SMART),
        format!("a<{URL}>b\n")
    );
    assert_eq!(
        pasted(cx, "ab\n", (0, 2), URL, SMART),
        format!("[ab]({URL})\n")
    );
}

#[gpui::test]
fn line_endings_follow_the_rules_of_cmd_v(cx: &mut TestAppContext) {
    for keys in [PLAIN, SMART] {
        assert_eq!(
            pasted(cx, "a\r\nb\r\n", (3, 4), "p\nq\r\nr\r", keys),
            "a\r\np\r\nq\r\nr\r\n\r\n",
            "{keys}"
        );
    }
    assert_eq!(
        pasted(cx, "a\r\nb\r\n", (3, 3), "https://example.com\n", PLAIN),
        format!("a\r\n{URL}\r\nb\r\n")
    );
}

#[gpui::test]
fn one_undo_restores_the_replaced_selection(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), b"foo bar\n", false);
    select(&editor, cx, 4, 7);
    copy(cx, URL);
    cx.simulate_keystrokes(PLAIN);
    assert_eq!(text(&editor, cx), format!("foo {URL}\n"));
    cx.simulate_keystrokes("cmd-z");
    assert_eq!(text(&editor, cx), "foo bar\n");
    assert!(!editor.update(cx, |view, _| view.state().can_undo()));
}

#[gpui::test]
fn every_vim_mode_pastes_as_cmd_v_does_apart_from_the_link(cx: &mut TestAppContext) {
    for (setup, want) in [
        ("l", Some("fhttps://example.comoo bar\nz\n")),
        ("l i", Some("fhttps://example.comoo bar\nz\n")),
        ("v e", None),
        ("shift-v", None),
    ] {
        let mut ends = Vec::new();
        for (keys, clipboard) in [(PLAIN, URL), (PLAIN, "plain text"), (SMART, "plain text")] {
            let dir = tempfile::tempdir().expect("tempdir");
            let (editor, cx) = open(cx, dir.path(), b"foo bar\nz\n", true);
            cx.simulate_keystrokes(setup);
            copy(cx, clipboard);
            cx.simulate_keystrokes(keys);
            ends.push(snapshot(&editor, cx));
        }
        if let Some(want) = want {
            assert_eq!(ends[0].0, want, "{setup}");
        }
        assert_eq!(ends[0].0.replace(URL, "plain text"), ends[1].0, "{setup}");
        assert_eq!(ends[1], ends[2], "{setup}");
    }
}

#[gpui::test]
fn dot_repeats_an_insert_session_with_a_raw_url(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), b"a\nb\n", true);
    copy(cx, URL);
    cx.simulate_keystrokes("i x");
    cx.simulate_keystrokes(PLAIN);
    cx.simulate_keystrokes("y escape j 0 .");
    assert_eq!(text(&editor, cx), format!("x{URL}ya\nx{URL}yb\n"));
}

#[gpui::test]
fn a_read_only_note_refuses_it(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), b"caf\xe9\n", false);
    let before = text(&editor, cx);
    assert!(editor.update(cx, |view, _| view.state().is_read_only()));
    copy(cx, URL);
    cx.simulate_keystrokes(PLAIN);
    assert_eq!(text(&editor, cx), before);
    assert_eq!(
        fs::read(dir.path().join("note.md")).expect("read"),
        b"caf\xe9\n"
    );
}

#[gpui::test]
fn an_image_without_text_pastes_nothing_and_saves_no_file(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), b"ab\n", false);
    let image = Image::from_bytes(ImageFormat::Png, make_png());
    cx.write_to_clipboard(ClipboardItem::new_image(&image));
    cx.simulate_keystrokes(PLAIN);
    assert_eq!(text(&editor, cx), "ab\n");
    assert!(!dir.path().join("attachments").exists());
}

#[gpui::test]
fn the_find_bar_takes_it_instead_of_the_note(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), b"ab\n", false);
    copy(cx, "b");
    cx.simulate_keystrokes("cmd-f");
    cx.simulate_keystrokes(PLAIN);
    assert_eq!(text(&editor, cx), "ab\n");
    assert_eq!(
        editor.read_with(cx, |view, _| view
            .find_bar()
            .map(|bar| bar.active_input().text().to_owned())),
        Some("b".to_owned())
    );
}

#[gpui::test]
fn the_date_popover_takes_it_instead_of_the_note(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (editor, cx) = open(cx, dir.path(), b"- [ ] a\n", false);
    editor.update(cx, |view, cx| {
        view.jump_to_offset(7, cx);
        view.open_date_popover(cx);
    });
    copy(cx, "tomorrow");
    cx.simulate_keystrokes(PLAIN);
    assert_eq!(text(&editor, cx), "- [ ] a\n");
    assert_eq!(
        editor.read_with(cx, |view, _| view
            .inline_popover_date_query()
            .map(str::to_owned)),
        Some("tomorrow".to_owned())
    );
}

#[test]
fn a_line_input_pastes_on_shift_option_cmd_v_but_not_on_option_cmd_v() {
    for (alt, shift, want) in [
        (true, true, LineEditOutcome::Changed),
        (false, false, LineEditOutcome::Changed),
        (true, false, LineEditOutcome::Ignored),
    ] {
        let mut input = LineInput::default();
        let outcome = input.handle_key_edit(
            "v",
            true,
            alt,
            false,
            shift,
            None,
            || Some("clip".to_owned()),
            |_| {},
        );
        assert_eq!(outcome, want, "alt {alt} shift {shift}");
        let text = if want == LineEditOutcome::Changed {
            "clip"
        } else {
            ""
        };
        assert_eq!(input.text(), text, "alt {alt} shift {shift}");
    }
}

fn open_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|app| {
        bind_editor_keys(app);
        bind_workspace_keys(app);
    });
    let path = root.join("note.md");
    fs::write(&path, "foo bar\n").expect("write note");
    let vault = DiskVault::open(root).expect("open vault");
    let initial = EditorState::open_file(&path).expect("open note");
    let (workspace, cx) = cx.add_window_view(move |window, cx| {
        let view = WorkspaceView::new(Some(Box::new(vault)), Some(initial), None, window, cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

#[gpui::test]
fn the_palette_entry_pastes_into_the_note_over_its_selection(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor");
    select(&editor, cx, 4, 7);
    copy(cx, URL);
    cx.dispatch_action(OpenCommandPalette);
    cx.run_until_parked();
    cx.simulate_input("paste without");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.active_modal().is_none()));
    assert_eq!(text(&editor, cx), format!("foo {URL}\n"));
    cx.simulate_keystrokes("cmd-z");
    assert_eq!(text(&editor, cx), "foo bar\n");
}

#[gpui::test]
fn a_modal_field_takes_it_instead_of_the_note(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let (workspace, cx) = open_workspace(cx, dir.path());
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor");
    copy(cx, "note");
    cx.dispatch_action(OpenFileFinder);
    cx.run_until_parked();
    cx.simulate_keystrokes(PLAIN);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.modal_query().map(str::to_owned)),
        Some("note".to_owned())
    );
    assert_eq!(text(&editor, cx), "foo bar\n");
}
