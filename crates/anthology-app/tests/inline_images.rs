use std::fs;
use std::io::Cursor;

use anthology_app::{
    EditorState, EditorView, IMAGE_MARGIN_Y, IMAGE_MAX_HEIGHT, IMAGE_PLACEHOLDER_HEIGHT,
    ImageLookup, NoteView, Paste, ToggleSourceMode, bind_editor_keys, image_placeholder_label,
};
use anthology_layout::{BoxKind, RunKind};
use gpui::{
    AppContext, ClipboardItem, Focusable, Image, ImageFormat, TestAppContext, VisualContext,
    VisualTestContext, px, size,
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
