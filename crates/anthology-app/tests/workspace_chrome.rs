use std::path::Path;

use anthology_app::workspace_view::{
    CONFLICTED_CLOSE, INACTIVE_PANE_OPACITY, LIVE_PREVIEW, NO_SNAPSHOTS, PANE_TAB_H, SIDE_PANEL_W,
    STATUSBAR_H, TITLEBAR_H, TITLEBAR_LEFT_CHROME_W, TITLEBAR_RIGHT_CHROME_W,
    TITLEBAR_SPLIT_TAB_PAD, UNSAVED_CLOSE, UNSAVED_CLOSE_VIM, refused_close_message,
    split_titlebar_geometry, status_fields, tab_title,
};
use anthology_app::{Closing, EditorState, NoteView, TabState};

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
}

#[test]
fn a_refused_unsaved_close_names_the_save_of_the_current_mode() {
    let unsaved = Closing::KeepUnsaved { pane: 0, index: 1 };
    assert_eq!(
        refused_close_message(unsaved, false),
        Some("Unsaved changes. Save with \u{2318}S")
    );
    assert_eq!(
        refused_close_message(unsaved, true),
        Some("Unsaved changes (use :w to save or :q! to discard)")
    );
    assert_eq!(UNSAVED_CLOSE, "Unsaved changes. Save with \u{2318}S");
    assert_eq!(
        UNSAVED_CLOSE_VIM,
        "Unsaved changes (use :w to save or :q! to discard)"
    );
}

#[test]
fn a_refused_conflicted_close_names_the_banner_in_both_modes() {
    let conflicted = Closing::KeepConflicted { pane: 1, index: 0 };
    for vim in [false, true] {
        assert_eq!(
            refused_close_message(conflicted, vim),
            Some("Cannot close: unresolved conflict banner")
        );
    }
    assert_eq!(CONFLICTED_CLOSE, "Cannot close: unresolved conflict banner");
}

#[test]
fn an_allowed_close_has_no_refusal_message() {
    for vim in [false, true] {
        assert_eq!(
            refused_close_message(Closing::Tab { pane: 0, index: 0 }, vim),
            None
        );
        assert_eq!(refused_close_message(Closing::Window, vim), None);
    }
}

#[test]
fn every_view_of_a_note_sees_its_close_state_move_clean_unsaved_conflicted_clean() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("note.md");
    std::fs::write(&path, "first\n").expect("seed");
    let mut a = NoteView::open(EditorState::open_file(&path).expect("open"));
    let b = a.another_view();
    assert_eq!(b.text().close_state(), TabState::Clean);
    assert!(a.state().insert_text("x"));
    assert_eq!(b.text().close_state(), TabState::Unsaved);
    std::fs::write(&path, "changed on disk\n").expect("external write");
    assert!(a.state().save().is_err());
    assert_eq!(a.text().close_state(), TabState::Conflicted);
    assert_eq!(b.text().close_state(), TabState::Conflicted);
    assert!(a.state().reload_from_disk().expect("reload"));
    assert_eq!(b.text().close_state(), TabState::Clean);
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

#[test]
fn split_titlebar_geometry_aligns_midpoint_across_all_panel_states() {
    let window_w = 1320.0;
    let sidebar_w = 220.0;
    let cases = [
        (
            false,
            false,
            0.0,
            0.0,
            TITLEBAR_LEFT_CHROME_W,
            TITLEBAR_RIGHT_CHROME_W,
        ),
        (
            true,
            false,
            sidebar_w,
            0.0,
            TITLEBAR_SPLIT_TAB_PAD,
            TITLEBAR_RIGHT_CHROME_W,
        ),
        (
            false,
            true,
            0.0,
            SIDE_PANEL_W,
            TITLEBAR_LEFT_CHROME_W,
            TITLEBAR_SPLIT_TAB_PAD,
        ),
        (
            true,
            true,
            sidebar_w,
            SIDE_PANEL_W,
            TITLEBAR_SPLIT_TAB_PAD,
            TITLEBAR_SPLIT_TAB_PAD,
        ),
    ];
    for (sidebar_open, right_panel_open, expected_left, expected_right, expected_pl, expected_pr) in
        cases
    {
        let geom = split_titlebar_geometry(sidebar_open, sidebar_w, right_panel_open);
        assert_eq!(geom.left_spacer_w, expected_left);
        assert_eq!(geom.right_spacer_w, expected_right);
        assert_eq!(geom.first_pane_pl, expected_pl);
        assert_eq!(geom.last_pane_pr, expected_pr);

        let editor_left = if sidebar_open { sidebar_w } else { 0.0 };
        let editor_right = window_w - if right_panel_open { SIDE_PANEL_W } else { 0.0 };
        let editor_mid = (editor_left + editor_right) / 2.0;

        let titlebar_left = geom.left_spacer_w;
        let titlebar_right = window_w - geom.right_spacer_w;
        let titlebar_mid = (titlebar_left + titlebar_right) / 2.0;

        assert_eq!(titlebar_mid, editor_mid);
        assert!(titlebar_left + geom.first_pane_pl >= TITLEBAR_LEFT_CHROME_W);
        assert!(geom.right_spacer_w + geom.last_pane_pr >= TITLEBAR_RIGHT_CHROME_W);
    }
}
