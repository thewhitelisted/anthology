use std::fs;
use std::io::Cursor;
use std::path::Path;

use anthology_app::{
    EditorState, EditorView, IMAGE_MARGIN_Y, IMAGE_MAX_HEIGHT, IMAGE_PLACEHOLDER_HEIGHT,
    ImageLookup, NoteView, Paste, ToggleSourceMode, bind_editor_keys, image_placeholder_label,
};
use anthology_layout::{BoxKind, RunKind};
use gpui::{
    AppContext, ClipboardItem, Entity, Focusable, Image, ImageFormat, TestAppContext,
    VisualContext, VisualTestContext, px, size,
};
use image::{ImageBuffer, ImageFormat as ImgFmt, Rgba};
use tempfile::tempdir;

fn make_png(width: u32, height: u32) -> Vec<u8> {
    let img: ImageBuffer<Rgba<u8>, Vec<u8>> =
        ImageBuffer::from_pixel(width, height, Rgba([40, 140, 220, 255]));
    let mut bytes = Vec::new();
    image::DynamicImage::ImageRgba8(img)
        .write_to(&mut Cursor::new(&mut bytes), ImgFmt::Png)
        .expect("encode png");
    bytes
}

#[gpui::test]
fn inline_image_reserves_height_reveals_on_caret_and_handles_missing_fallback(
    cx: &mut TestAppContext,
) {
    let tmp = tempdir().expect("tempdir");
    let vault = tmp.path().join("vault");
    let attach = vault.join("attachments");
    fs::create_dir_all(&attach).expect("mkdir attachments");
    fs::write(attach.join("hero.png"), make_png(400, 200)).expect("write hero");
    fs::write(attach.join("tall.png"), make_png(300, 1200)).expect("write tall");

    let note_path = vault.join("note.md");
    let initial = "Top\n![hero](attachments/hero.png)\n![tall](attachments/tall.png)\n![gone](attachments/missing.png)\nBottom";
    fs::write(&note_path, initial).expect("write note");

    cx.update(bind_editor_keys);
    let (editor, cx): (gpui::Entity<EditorView>, &mut VisualTestContext) =
        cx.add_window_view(|_, cx| {
            let state = EditorState::open_file(&note_path).expect("open note");
            let mut view = EditorView::new(NoteView::open(state), cx);
            view.set_vault_root(vault.clone());
            view
        });
    let handle = cx.window_handle();
    cx.simulate_window_resize(handle, size(px(800.0), px(900.0)));
    cx.run_until_parked();

    editor.read_with(cx, |view, _| {
        let layout = view.last_layout().expect("layout built");
        let hero_line = layout
            .lines()
            .iter()
            .find(|l| l.logical_line == 1)
            .expect("hero line");
        assert!(
            (hero_line.height - (200.0 + IMAGE_MARGIN_Y * 2.0)).abs() < 1.0,
            "expected ~220px for 400x200 image, got {}",
            hero_line.height
        );
        assert!(hero_line.runs.iter().any(|r| matches!(
            &r.kind,
            RunKind::InlineBox(BoxKind::Image { target, .. }) if target == "attachments/hero.png"
        )));

        let tall_line = layout
            .lines()
            .iter()
            .find(|l| l.logical_line == 2)
            .expect("tall line");
        assert!(
            (tall_line.height - (IMAGE_MAX_HEIGHT + IMAGE_MARGIN_Y * 2.0)).abs() < 1.0,
            "expected clamped max height, got {}",
            tall_line.height
        );

        let missing_line = layout
            .lines()
            .iter()
            .find(|l| l.logical_line == 3)
            .expect("missing line");
        assert!(
            (missing_line.height - (IMAGE_PLACEHOLDER_HEIGHT + IMAGE_MARGIN_Y * 2.0)).abs() < 1.0,
            "expected placeholder height, got {}",
            missing_line.height
        );

        let lookup = view.image_cache().lookup_or_queue(
            Some(&note_path),
            Some(&vault),
            "attachments/missing.png",
        );
        assert!(matches!(lookup, ImageLookup::NotFound { .. }));
        assert_eq!(
            image_placeholder_label(&lookup),
            "Image not found: attachments/missing.png"
        );
    });

    let hero_offset = initial.find("![hero]").expect("hero offset");
    editor.update(cx, |view, cx| {
        view.state().set_caret(hero_offset + 2);
        cx.notify();
    });
    cx.run_until_parked();

    editor.read_with(cx, |view, _| {
        let layout = view.last_layout().expect("revealed layout");
        let hero_line = layout
            .lines()
            .iter()
            .find(|l| l.logical_line == 1)
            .expect("hero line");
        assert!(hero_line.height < 60.0);
        assert!(
            !hero_line
                .runs
                .iter()
                .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Image { .. })))
        );
    });

    editor.update(cx, |view, cx| {
        view.state().set_caret(0);
        cx.notify();
    });
    cx.update_window(handle, |_, window, cx| {
        editor.update(cx, |view, cx| {
            view.focus_handle(cx).focus(window);
        });
    })
    .expect("focus window");
    cx.dispatch_action(ToggleSourceMode);
    cx.run_until_parked();

    editor.read_with(cx, |view, _| {
        let layout = view.last_layout().expect("source layout");
        let hero_line = layout
            .lines()
            .iter()
            .find(|l| l.logical_line == 1)
            .expect("hero line in source mode");
        assert!(hero_line.height < 60.0);
        assert!(
            !hero_line
                .runs
                .iter()
                .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Image { .. })))
        );
    });
}

#[gpui::test]
fn clipboard_image_paste_and_external_drop_insert_markdown_and_save_attachments(
    cx: &mut TestAppContext,
) {
    let tmp = tempdir().expect("tempdir");
    let vault = tmp.path().join("vault");
    let desktop = tmp.path().join("desktop");
    fs::create_dir_all(&vault).expect("mkdir vault");
    fs::create_dir_all(&desktop).expect("mkdir desktop");

    let note_path = vault.join("Sprint Plan.md");
    fs::write(&note_path, "").expect("write note");
    let dropped_src = desktop.join("wireframe.png");
    fs::write(&dropped_src, make_png(32, 24)).expect("write dropped");

    cx.update(bind_editor_keys);
    let (editor, cx): (gpui::Entity<EditorView>, &mut VisualTestContext) =
        cx.add_window_view(|_, cx| {
            let state = EditorState::open_file(&note_path).expect("open note");
            let mut view = EditorView::new(NoteView::open(state), cx);
            view.set_vault_root(vault.clone());
            view
        });
    let handle = cx.window_handle();
    cx.update_window(handle, |_, window, cx| {
        editor.update(cx, |view, cx| {
            view.focus_handle(cx).focus(window);
        });
    })
    .expect("focus window");

    let clip_img = Image::from_bytes(ImageFormat::Png, make_png(24, 16));
    cx.write_to_clipboard(ClipboardItem::new_image(&clip_img));
    cx.dispatch_action(Paste);
    cx.run_until_parked();

    let after_paste = editor.update(cx, |view, _| view.state().text());
    assert!(
        after_paste.starts_with("![](attachments/sprint-plan-") && after_paste.ends_with(".png)"),
        "unexpected paste markdown: {after_paste}"
    );
    let rel_pasted = after_paste.trim_start_matches("![](").trim_end_matches(')');
    assert!(vault.join(rel_pasted).is_file());

    editor.update(cx, |view, cx| {
        let range = view.state().selected_range();
        view.state().replace_range_with_edits(range, "\n");
        let handled = view.handle_external_image_drop(std::slice::from_ref(&dropped_src), cx);
        assert!(handled);
    });

    let after_drop = editor.update(cx, |view, _| view.state().text());
    assert!(
        after_drop.ends_with("\n![wireframe](attachments/wireframe.png)"),
        "unexpected drop markdown: {after_drop}"
    );
    assert!(vault.join("attachments/wireframe.png").is_file());
}

fn open_focused<'a>(
    cx: &'a mut TestAppContext,
    vault: &Path,
    body: &str,
    vim: bool,
) -> (Entity<EditorView>, &'a mut VisualTestContext) {
    let note_path = vault.join("note.md");
    fs::write(&note_path, body).expect("write note");
    cx.update(bind_editor_keys);
    let (editor, cx) = cx.add_window_view(|window, cx| {
        let state = EditorState::open_file(&note_path).expect("open note");
        let mut view = EditorView::new(NoteView::open(state), cx);
        view.set_vault_root(vault.to_path_buf());
        view.set_vim_enabled(vim, cx);
        view.focus_handle(cx).focus(window);
        view
    });
    cx.run_until_parked();
    (editor, cx)
}

fn assert_insert_session_repeats_with_dot(
    cx: &mut TestAppContext,
    insert: impl FnOnce(&Entity<EditorView>, &mut VisualTestContext),
) -> String {
    let vault = tempdir().expect("tempdir");
    let (editor, cx) = open_focused(cx, vault.path(), "a\nb\n", true);
    cx.simulate_keystrokes("i x");
    insert(&editor, cx);
    cx.simulate_keystrokes("y escape");
    let once = editor.update(cx, |view, _| view.state().text());
    let session = once
        .strip_suffix("a\nb\n")
        .expect("inserted before the first line")
        .to_owned();
    let external = session
        .strip_prefix('x')
        .and_then(|rest| rest.strip_suffix('y'))
        .expect("typed text surrounds the external text")
        .to_owned();

    cx.simulate_keystrokes("j 0 .");
    let twice = editor.update(cx, |view, _| view.state().text());
    assert_eq!(twice, format!("{session}a\n{session}b\n"));
    external
}

#[gpui::test]
fn dot_repeats_an_insert_session_containing_pasted_text(cx: &mut TestAppContext) {
    let external = assert_insert_session_repeats_with_dot(cx, |_, cx| {
        cx.write_to_clipboard(ClipboardItem::new_string("clip".to_owned()));
        cx.dispatch_action(Paste);
    });
    assert_eq!(external, "clip");
}

#[gpui::test]
fn dot_repeats_an_insert_session_containing_a_pasted_image(cx: &mut TestAppContext) {
    let external = assert_insert_session_repeats_with_dot(cx, |_, cx| {
        let image = Image::from_bytes(ImageFormat::Png, make_png(24, 16));
        cx.write_to_clipboard(ClipboardItem::new_image(&image));
        cx.dispatch_action(Paste);
    });
    assert!(
        external.starts_with("![](attachments/note-") && external.ends_with(".png)"),
        "unexpected paste markdown: {external}"
    );
}

#[gpui::test]
fn dot_repeats_an_insert_session_containing_a_dropped_image(cx: &mut TestAppContext) {
    let desktop = tempdir().expect("tempdir");
    let source = desktop.path().join("shot.png");
    fs::write(&source, make_png(32, 24)).expect("write dropped");
    let external = assert_insert_session_repeats_with_dot(cx, |editor, cx| {
        editor.update(cx, |view, cx| {
            assert!(view.handle_external_image_drop(std::slice::from_ref(&source), cx));
        });
    });
    assert_eq!(external, "![shot](attachments/shot.png)");
}

#[gpui::test]
fn text_paste_and_multi_image_drop_use_the_line_ending_of_the_note(cx: &mut TestAppContext) {
    let desktop = tempdir().expect("tempdir");
    let sources = ["one.png", "two.png"].map(|name| desktop.path().join(name));
    for source in &sources {
        fs::write(source, make_png(8, 8)).expect("write dropped");
    }
    let vault = tempdir().expect("tempdir");
    let (editor, cx) = open_focused(cx, vault.path(), "a\r\nb\r\n", false);

    cx.write_to_clipboard(ClipboardItem::new_string("p\nq\r\nr\r".to_owned()));
    cx.dispatch_action(Paste);
    editor.update(cx, |view, cx| {
        assert!(view.handle_external_image_drop(&sources, cx));
    });

    assert_eq!(
        editor.update(cx, |view, _| view.state().text()),
        "p\r\nq\r\nr\r\n![one](attachments/one.png)\r\n![two](attachments/two.png)a\r\nb\r\n"
    );
}
