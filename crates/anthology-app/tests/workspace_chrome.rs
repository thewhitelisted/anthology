use std::path::Path;

use anthology_app::EditorState;

use anthology_app::workspace_view::{
    INACTIVE_PANE_OPACITY, LIVE_PREVIEW, NO_SNAPSHOTS, PANE_TAB_H, STATUSBAR_H, TITLEBAR_H,
    UNSAVED_CLOSE, status_fields, tab_title,
};

fn tokens() -> serde_json::Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    serde_json::from_str(&std::fs::read_to_string(path).expect("tokens")).expect("json")
}

#[test]
fn status_bar_lists_vault_snapshot_position_and_mode_in_order() {
    assert_eq!(
        status_fields(Some("vault"), 3, 14, ""),
        vec!["vault", "No snapshots yet", "Ln 3, Col 14", "Live preview"]
    );
    assert_eq!(NO_SNAPSHOTS, "No snapshots yet");
    assert_eq!(LIVE_PREVIEW, "Live preview");
    assert_eq!(
        UNSAVED_CLOSE,
        "Unsaved changes (use :w to save or :q! to discard)"
    );
}

#[test]
fn status_bar_appends_the_editor_message_and_omits_a_missing_vault() {
    assert_eq!(
        status_fields(None, 1, 1, "Saved note.md"),
        vec![
            "No snapshots yet",
            "Ln 1, Col 1",
            "Live preview",
            "Saved note.md"
        ]
    );
}

#[test]
fn tab_titles_drop_only_a_trailing_md() {
    assert_eq!(tab_title(Some(Path::new("/v/Long note.md"))), "Long note");
    assert_eq!(tab_title(Some(Path::new("/v/diagram.png"))), "diagram.png");
    assert_eq!(
        tab_title(Some(Path::new("/v/notes.md.txt"))),
        "notes.md.txt"
    );
    assert_eq!(tab_title(Some(Path::new("/v/.md"))), "");
    assert_eq!(tab_title(None), "Scratch");
}

#[test]
fn chrome_sizes_match_the_tokens() {
    let size = &tokens()["size"];
    assert_eq!(size["titlebar_h"].as_f64(), Some(f64::from(TITLEBAR_H)));
    assert_eq!(size["pane_tab_h"].as_f64(), Some(f64::from(PANE_TAB_H)));
    assert_eq!(size["statusbar_h"].as_f64(), Some(f64::from(STATUSBAR_H)));
    assert_eq!(INACTIVE_PANE_OPACITY, 0.92);
}

fn line_column_at(text: &str, offset: usize) -> Option<(usize, usize)> {
    let mut state = EditorState::from_text(text);
    state.set_caret(offset);
    assert_eq!(state.selection().head, offset);
    state.caret_line_column()
}

#[test]
fn the_status_position_counts_characters_from_one() {
    assert_eq!(line_column_at("", 0), Some((1, 1)));
    assert_eq!(line_column_at("abc", 0), Some((1, 1)));
    assert_eq!(line_column_at("abc", 3), Some((1, 4)));
    assert_eq!(line_column_at("ab\ncd", 3), Some((2, 1)));
    assert_eq!(line_column_at("ab\ncd", 5), Some((2, 3)));
    assert_eq!(line_column_at("ab\r\ncd", 5), Some((2, 2)));
}

#[test]
fn the_status_column_counts_an_accented_or_cjk_character_once() {
    assert_eq!(line_column_at("caf\u{e9} x", 5), Some((1, 5)));
    assert_eq!(line_column_at("cafe\u{301} x", 6), Some((1, 5)));
    assert_eq!(
        line_column_at("x\n\u{65e5}\u{672c}\u{8a9e}", 8),
        Some((2, 3))
    );
    assert_eq!(
        line_column_at("\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}!", 18),
        Some((1, 2))
    );
}

#[test]
fn a_read_only_note_has_no_status_position() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("bad.md");
    std::fs::write(&path, b"bad \xFF bytes").expect("write");
    let state = EditorState::open_file(&path).expect("open");
    assert!(state.is_read_only());
    assert_eq!(state.caret_line_column(), None);
}
