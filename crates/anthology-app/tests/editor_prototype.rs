use std::fs;

use anthology_app::{
    DocumentSource, EditorSaveError, EditorState, VimLayoutAdapter, resolve_ime_selection,
    utf8_offset_to_utf16, utf16_offset_to_utf8,
};
use anthology_layout::{CaretShape, LayoutConfig, MonospaceShaper, RunKind, RunStyle};
use anthology_vim::check_layout;

#[test]
fn file_load_edit_save_preserves_bom_and_crlf() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("note.md");
    let initial = b"\xEF\xBB\xBF# Title\r\nHello world\r\n";
    fs::write(&path, initial).expect("write initial note");

    let mut editor = EditorState::open_file(&path).expect("open note");
    assert!(!editor.is_read_only());
    assert!(!editor.is_dirty());
    assert_eq!(editor.text(), "# Title\r\nHello world\r\n");

    editor.set_caret("# Title\r\nHello".len());
    assert!(editor.insert_text(" Anthology"));
    assert!(editor.insert_newline());
    assert!(editor.is_dirty());

    let outcome = editor.save().expect("save guarded note");
    assert!(!editor.is_dirty());
    assert_eq!(editor.disk_hash(), Some(outcome.disk_hash));

    let saved_bytes = fs::read(&path).expect("read saved note");
    assert!(saved_bytes.starts_with(b"\xEF\xBB\xBF"));
    assert_eq!(
        &saved_bytes[3..],
        b"# Title\r\nHello Anthology\r\n world\r\n"
    );
}

#[test]
fn disk_guard_detects_external_modification_and_reload_recovers() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("conflict.md");
    fs::write(&path, "Initial text\n").expect("seed file");

    let mut editor = EditorState::open_file(&path).expect("open file");
    editor.set_caret(editor.text().len());
    assert!(editor.insert_text("Local edit\n"));

    fs::write(&path, "External edit on disk\n").expect("external write");

    let err = editor.save().expect_err("save must fail on disk conflict");
    assert!(matches!(err, EditorSaveError::Conflict(_)));
    assert!(editor.conflict().is_some());
    assert_eq!(
        fs::read_to_string(&path).expect("read external"),
        "External edit on disk\n"
    );

    assert!(editor.reload_from_disk().expect("reload from disk"));
    assert!(editor.conflict().is_none());
    assert!(!editor.is_dirty());
    assert_eq!(editor.text(), "External edit on disk\n");

    assert!(editor.undo());
    assert_eq!(editor.text(), "Initial text\nLocal edit\n");
}

#[test]
fn non_utf8_file_opens_read_only_and_refuses_edits_and_saves() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("binary.md");
    fs::write(&path, [0x68, 0x69, 0xFF, 0xFE]).expect("write invalid utf8");

    let mut editor = EditorState::open_file(&path).expect("open non-utf8 file");
    assert!(editor.is_read_only());
    assert!(editor.read_only_text().is_some());
    assert!(!editor.insert_text("nope"));
    assert!(!editor.backspace());
    assert!(!editor.undo());
    assert!(matches!(editor.save(), Err(EditorSaveError::ReadOnly)));
}

#[test]
fn live_editing_undo_redo_and_parse_sync() {
    let mut editor = EditorState::from_text("Hello world");
    editor.set_caret(5);
    assert!(editor.insert_text(" `code`"));
    assert_eq!(editor.text(), "Hello `code` world");
    assert!(editor.can_undo());
    assert!(!editor.can_redo());

    editor.set_caret(editor.text().len());
    assert!(editor.backspace());
    assert_eq!(editor.text(), "Hello `code` worl");

    assert!(editor.undo());
    assert_eq!(editor.text(), "Hello `code` world");
    assert!(editor.can_redo());

    assert!(editor.undo());
    assert_eq!(editor.text(), "Hello world");
    assert!(!editor.can_undo());

    assert!(editor.redo());
    assert_eq!(editor.text(), "Hello `code` world");

    let shaper = MonospaceShaper::default();
    let layout = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("editable layout");
    let content = editor.content().expect("editable content");
    assert_eq!(
        check_layout(&VimLayoutAdapter::new(&layout), content, editor.document()),
        Ok(())
    );
}

#[test]
fn reveal_on_enter_distinguishes_bar_and_block_carets_and_selections() {
    let text = "See `code` here";
    let tick_start = text.find('`').expect("opening backtick");
    let inside = tick_start + 1;
    let shaper = MonospaceShaper::default();

    let mut editor = EditorState::from_text(text);
    editor.set_caret(tick_start);
    editor.set_caret_shape(CaretShape::Bar);
    let bar_edge = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert!(
        bar_edge.revealed().is_empty(),
        "bar caret on outer edge must not reveal inline syntax"
    );

    editor.set_caret_shape(CaretShape::Block);
    let block_edge = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(block_edge.revealed(), vec![tick_start..tick_start + 6]);

    editor.set_caret_shape(CaretShape::Bar);
    editor.set_caret(inside);
    let bar_inside = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(bar_inside.revealed(), vec![tick_start..tick_start + 6]);
    assert!(
        bar_inside.lines()[0]
            .runs
            .iter()
            .any(|run| run.kind == RunKind::Text(RunStyle::SyntaxRevealed))
    );

    editor.set_caret(0);
    editor.extend_selection_to(inside);
    let selected = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(selected.revealed(), vec![tick_start..tick_start + 6]);
}

#[test]
fn mouse_hit_testing_and_vertical_motion_preserve_goal_x() {
    let text = "01234567890123456789\nab\n01234567890123456789";
    let mut editor = EditorState::from_text(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let config = LayoutConfig {
        max_width: Some(120.0),
        viewport_height: 200.0,
    };

    let layout = editor.build_layout(&shaper, config).expect("layout");
    assert!(layout.line_count() >= 4);

    let clicked = editor.hit_test_point(&layout, 50.0, 10.0);
    assert_eq!(clicked, 5);
    editor.set_caret(clicked);

    let layout = editor.build_layout(&shaper, config).expect("layout");
    editor.move_down_in_layout(&layout, false);
    assert_eq!(editor.goal_x(), Some(50.0));
    let second_line = layout.visual_line_at(editor.selection().head);
    assert_eq!(second_line, layout.lines()[1].range);

    editor.move_down_in_layout(&layout, false);
    let short_line_head = editor.selection().head;
    assert_eq!(
        layout.visual_line_at(short_line_head),
        layout.lines()[2].range
    );

    editor.move_down_in_layout(&layout, false);
    let fourth_line_head = editor.selection().head;
    assert_eq!(
        layout.visual_line_at(fourth_line_head),
        layout.lines()[3].range
    );
    assert!((layout.x_of(fourth_line_head) - 50.0).abs() < 1e-3);
}

#[test]
fn save_as_succeeds_and_failure_preserves_prior_source_and_hash() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let original_path = dir.path().join("original.md");
    let existing_path = dir.path().join("existing.md");
    let new_path = dir.path().join("saved_copy.md");
    fs::write(&original_path, "Original content\n").expect("seed original");
    fs::write(&existing_path, "Already exists\n").expect("seed existing");

    let mut editor = EditorState::open_file(&original_path).expect("open original");
    let original_source = editor.source().clone();
    let original_hash = editor.disk_hash().expect("initial disk hash");
    editor.set_caret(editor.text().len());
    assert!(editor.insert_text("More text\n"));

    let err = editor
        .save_as(existing_path.clone())
        .expect_err("save_as to existing file must fail");
    assert!(matches!(err, EditorSaveError::Save(_)));
    assert_eq!(editor.source(), &original_source);
    assert_eq!(editor.disk_hash(), Some(original_hash));
    assert!(editor.is_dirty());
    assert_eq!(
        fs::read_to_string(&existing_path).expect("existing untouched"),
        "Already exists\n"
    );

    let outcome = editor.save_as(new_path.clone()).expect("save_as new file");
    assert!(!editor.is_dirty());
    assert_eq!(
        editor.source(),
        &DocumentSource::File {
            path: new_path.clone(),
            disk_hash: Some(outcome.disk_hash),
        }
    );
    assert_eq!(
        fs::read_to_string(&new_path).expect("read new file"),
        "Original content\nMore text\n"
    );
}

#[test]
fn reload_error_surfaces_in_status_message() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("vanished.md");
    fs::write(&path, "hello\n").expect("seed file");

    let mut editor = EditorState::open_file(&path).expect("open file");
    fs::remove_file(&path).expect("remove file");

    let err = editor
        .reload_from_disk()
        .expect_err("reload of deleted file must fail");
    assert!(editor.status_message().contains("Reload failed:"));
    assert!(editor.status_message().contains(&err.to_string()));
}

#[test]
fn ime_utf16_conversion_and_relative_selection_handle_emoji_and_cjk() {
    let sample = "😀日本語a";
    assert_eq!(utf16_offset_to_utf8(sample, 0), 0);
    assert_eq!(utf16_offset_to_utf8(sample, 2), 4);
    assert_eq!(utf16_offset_to_utf8(sample, 3), 7);
    assert_eq!(utf16_offset_to_utf8(sample, 5), 13);
    assert_eq!(utf16_offset_to_utf8(sample, 6), 14);
    assert_eq!(utf16_offset_to_utf8(sample, 99), 14);

    assert_eq!(utf8_offset_to_utf16(sample, 0), 0);
    assert_eq!(utf8_offset_to_utf16(sample, 4), 2);
    assert_eq!(utf8_offset_to_utf16(sample, 7), 3);
    assert_eq!(utf8_offset_to_utf16(sample, 13), 5);
    assert_eq!(utf8_offset_to_utf16(sample, 14), 6);

    let insert_start = 10;
    let caret_sel = resolve_ime_selection(insert_start, sample, 3..3);
    assert_eq!(caret_sel, 17..17);

    let range_sel = resolve_ime_selection(insert_start, sample, 2..5);
    assert_eq!(range_sel, 14..23);
}
