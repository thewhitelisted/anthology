use std::fs;
use std::path::{Path, PathBuf};

use anthology_app::launch::{APP_NAME, not_text_notice, start_from, window_title};
use anthology_app::vault::VaultSource;
use anthology_app::workspace_view::{
    CLOSE_CROSS, NO_SNAPSHOTS, UNSAVED_DOT, empty_status_fields, tab_marker,
};

fn fixture_vault() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/vault")
}

#[test]
fn a_binary_file_at_launch_opens_its_folder_with_no_tab_and_a_notice() {
    let started = start_from(&fixture_vault().join("Reading/diagram.png")).expect("start");
    assert_eq!(
        started.vault.root(),
        fs::canonicalize(fixture_vault().join("Reading")).expect("real")
    );
    assert!(started.note.is_none());
    assert_eq!(
        started.notice.as_deref(),
        Some("Can't open diagram.png because it isn't a text file")
    );
}

#[test]
fn a_non_utf8_file_is_refused_whatever_its_extension() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("bad.md"), b"bad \xFF bytes").expect("write");
    let started = start_from(&dir.path().join("bad.md")).expect("start");
    assert!(started.note.is_none());
    assert_eq!(started.notice, Some(not_text_notice("bad.md")));
    assert_eq!(
        fs::read(dir.path().join("bad.md")).expect("read"),
        b"bad \xFF bytes"
    );
}

#[test]
fn hidden_and_plain_text_files_at_launch_open_in_an_editable_tab() {
    let hidden = fixture_vault().join(".hidden.md");
    let started = start_from(&hidden).expect("start");
    let note = started.note.expect("hidden note opens");
    assert!(!note.is_read_only());
    assert_eq!(note.text(), fs::read_to_string(&hidden).expect("read"));
    assert_eq!(started.notice, None);

    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("plain.txt"), "caf\u{e9} \u{65e5}\n").expect("write");
    let started = start_from(&dir.path().join("plain.txt")).expect("start");
    let note = started.note.expect("text file opens");
    assert!(!note.is_read_only());
    assert_eq!(note.text(), "caf\u{e9} \u{65e5}\n");
    assert_eq!(started.notice, None);
}

#[test]
fn a_folder_at_launch_opens_with_no_tab_and_no_notice() {
    let started = start_from(&fixture_vault()).expect("start");
    assert!(started.note.is_none());
    assert_eq!(started.notice, None);
    assert_eq!(started.vault.name(), "vault");
}

#[test]
fn the_window_is_titled_by_the_vault_else_anthology() {
    assert_eq!(window_title(Some("vault")), "vault");
    assert_eq!(window_title(None), "Anthology");
    assert_eq!(APP_NAME, "Anthology");
}

#[test]
fn an_empty_pane_status_shows_vault_and_snapshots_then_any_notice() {
    assert_eq!(
        empty_status_fields(Some("vault"), None),
        vec!["vault", NO_SNAPSHOTS]
    );
    assert_eq!(empty_status_fields(None, None), vec![NO_SNAPSHOTS]);
    assert_eq!(
        empty_status_fields(Some("Reading"), Some("Can't open x")),
        vec!["Reading", "No snapshots yet", "Can't open x"]
    );
}

#[test]
fn an_unsaved_tab_shows_a_dot_in_place_of_the_close_cross() {
    assert_eq!(tab_marker(true), "\u{25CF}");
    assert_eq!(tab_marker(false), "\u{00D7}");
    assert_eq!((UNSAVED_DOT, CLOSE_CROSS), ("\u{25CF}", "\u{00D7}"));
}

fn launch_bytes(bytes: &[u8]) -> (anthology_app::launch::Startup, Vec<u8>) {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("note.md");
    fs::write(&path, bytes).expect("write");
    let started = start_from(&path).expect("start");
    let on_disk = fs::read(&path).expect("read");
    (started, on_disk)
}

fn nul_at(len: usize, at: usize) -> Vec<u8> {
    let mut bytes = vec![b'a'; len];
    bytes[at] = 0;
    bytes
}

#[test]
fn a_nul_in_the_first_8000_bytes_at_launch_is_refused_and_left_on_disk() {
    for bytes in [nul_at(1, 0), nul_at(9000, 0), nul_at(9000, 7999)] {
        let (started, on_disk) = launch_bytes(&bytes);
        assert!(started.note.is_none());
        assert_eq!(started.notice, Some(not_text_notice("note.md")));
        assert_eq!(on_disk, bytes);
    }
}

#[test]
fn a_nul_from_byte_8000_on_at_launch_opens_an_editable_tab() {
    for bytes in [nul_at(8001, 8000), nul_at(9000, 8999)] {
        let (started, _) = launch_bytes(&bytes);
        let note = started.note.expect("opens");
        assert!(!note.is_read_only());
        assert_eq!(note.text().as_bytes(), bytes.as_slice());
        assert_eq!(started.notice, None);
    }
}

#[test]
fn an_empty_file_at_launch_opens_an_editable_tab() {
    let (started, _) = launch_bytes(b"");
    let note = started.note.expect("opens");
    assert!(!note.is_read_only());
    assert_eq!(note.text(), "");
    assert_eq!(started.notice, None);
}
