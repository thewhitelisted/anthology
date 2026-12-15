use std::path::Path;

use anthology_app::workspace_view::{
    INACTIVE_PANE_OPACITY, LIVE_PREVIEW, NO_SNAPSHOTS, PANE_TAB_H, STATUSBAR_H, TITLEBAR_H,
    status_fields, tab_title,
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
