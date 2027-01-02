use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::{Duration, Instant};

use anthology_app::draft_recovery::{DraftRecoveryStore, RESERVE_FILE_NAME};
use anthology_app::prepare_app_quit;
use anthology_app::vault_versions::VaultVersions;
use anthology_app::versions::QUIT_SNAPSHOT_TIMEOUT;
use anthology_vault::disk_guard::SaveError;
use gpui::{Entity, TestAppContext, VisualTestContext};

use crate::support::{Busy, FIRST, Open, Vault, open};

const NOTES: &str = "notes";
const SAVED_BEFORE_DRAFT: &str = "saved-before-draft";

fn has_last_words(note: &Path) -> bool {
    fs::read_to_string(note).is_ok_and(|text| text.ends_with("last words"))
}

fn write_record_and_look_at_the_notes(path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
    let io_error = |source: io::Error| SaveError::Io {
        path: path.to_path_buf(),
        source,
    };
    if !path.ends_with(RESERVE_FILE_NAME) {
        let home = path.ancestors().nth(2).expect("recovery home");
        let notes = fs::read_to_string(home.join(NOTES)).map_err(io_error)?;
        let saved = notes.lines().filter(|note| has_last_words(Path::new(note)));
        fs::write(home.join(SAVED_BEFORE_DRAFT), saved.count().to_string()).map_err(io_error)?;
    }
    fs::write(path, bytes).map_err(io_error)
}

fn new_draft(open: &Open, folder: &str, text: &str, cx: &mut VisualTestContext) {
    open.workspace.update_in(cx, |ws, window, cx| {
        ws.new_note_in_folder(Path::new(folder), window, cx)
            .expect("new draft");
        let editor = ws.focused_editor().expect("draft").clone();
        editor.update(cx, |editor, _| editor.state().insert_text(text));
    });
}

fn versions_listed(
    versions: &Entity<VaultVersions>,
    rel: &str,
    cx: &TestAppContext,
) -> Vec<String> {
    versions.read_with(cx, |versions, _| {
        let service = versions.service().expect("free");
        let rows = service.db().list_file_versions(rel).expect("versions");
        rows.iter()
            .map(|row| service.read_version_utf8(&row.blob_oid).expect("text"))
            .collect()
    })
}

#[gpui::test]
fn the_first_save_of_a_draft_counts_as_a_change(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    new_draft(&open, "", "# Fresh\n", cx);
    let draft = open
        .workspace
        .read_with(cx, |ws, _| ws.focused_editor().expect("draft").clone());
    draft.update(cx, |editor, cx| {
        let save = anthology_vim::CommandName::new("file.save").expect("command");
        editor.execute_command(&save, cx);
    });
    cx.run_until_parked();
    open.pass(Duration::from_secs(300), cx);
    assert_eq!(
        versions_listed(&open.versions, "Fresh.md", cx),
        ["# Fresh\n"]
    );
}

#[gpui::test]
fn a_quit_keeps_drafts_then_saves_notes_then_makes_versions_then_saves_sessions(
    cx: &mut TestAppContext,
) {
    let vaults: [Vault; 5] = std::array::from_fn(|_| Vault::new());
    let notes = vaults.each_ref().map(Vault::note);
    let homes = vaults
        .each_ref()
        .map(|vault| vault.repo.path().to_path_buf());
    let sessions = homes.each_ref().map(|home| home.join("session.json"));
    let mut busy = Vec::new();
    let mut histories = Vec::new();
    for (vault, (home, session)) in vaults.iter().zip(homes.iter().zip(&sessions)) {
        let list = notes.each_ref().map(|note| note.display().to_string());
        fs::write(home.join(NOTES), list.join("\n")).expect("list of notes");
        fs::create_dir(vault.dir.path().join("work")).expect("folder");
        let store = DraftRecoveryStore::new(home.join("draft-recovery"), None)
            .with_writer(write_record_and_look_at_the_notes);
        let (open, cx) = open(vault, cx);
        open.workspace.update_in(cx, |ws, window, cx| {
            ws.enable_draft_recovery(store, window, cx);
            ws.set_session_path(session.clone());
        });
        open.editor.update(cx, |editor, _| {
            editor.state().set_caret(FIRST.len());
            editor.state().insert_text("last words");
        });
        new_draft(&open, "", "# Fresh\n", cx);
        new_draft(&open, "work", "cannot be saved", cx);
        cx.run_until_parked();
        fs::remove_dir(vault.dir.path().join("work")).expect("remove folder");
        fs::write(vault.dir.path().join("work"), "in the way").expect("block folder");
        busy.push(open.hold_history(Duration::from_secs(10), cx));
        histories.push(open.versions);
    }
    for session in &sessions {
        let _ = fs::remove_file(session);
    }

    let started = Instant::now();
    let watcher = {
        let (notes, sessions) = (notes.clone(), sessions.clone());
        thread::spawn(move || {
            while !notes.iter().all(|note| has_last_words(note)) {
                thread::sleep(Duration::from_millis(5));
                assert!(started.elapsed() < Duration::from_secs(9));
            }
            let saved_after = started.elapsed();
            thread::sleep(Duration::from_millis(200));
            (saved_after, sessions.iter().any(|path| path.exists()))
        })
    };
    cx.update(prepare_app_quit);
    let took = started.elapsed();
    let (saved_after, session_came_early) = watcher.join().expect("every note is saved");
    busy.into_iter().for_each(Busy::end);

    let seen = |home: &PathBuf| fs::read_to_string(home.join(SAVED_BEFORE_DRAFT)).expect("a draft");
    assert_eq!(homes.each_ref().map(seen), ["0"; 5]);
    assert!(saved_after < QUIT_SNAPSHOT_TIMEOUT, "{saved_after:?}");
    assert!(!session_came_early);
    assert!(sessions.iter().all(|session| session.exists()));
    assert!(took < Duration::from_secs(8), "{took:?}");

    cx.update(prepare_app_quit);
    for versions in &histories {
        let note = versions_listed(versions, "note.md", cx);
        assert_eq!(note, [format!("{FIRST}last words")]);
        assert_eq!(versions_listed(versions, "Fresh.md", cx), ["# Fresh\n"]);
    }
}
