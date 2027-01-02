use std::fs;
use std::path::PathBuf;

use anthology_app::{SnapshotService, VaultPaths};
use anthology_git::{DirtyPath, NoopVersionSink, SnapshotEngine, SnapshotOptions, StatCache};
use gpui::TestAppContext;

use crate::support::{Vault, open, open_window_with};

const USER_VERSION_AT: usize = 60;

fn paths(vault: &Vault) -> VaultPaths {
    let cache = vault.repo.path();
    VaultPaths {
        session_path: cache.join("session.json"),
        external_repo_dir: vault.repo(),
        db_path: cache.join("index.db"),
        stat_cache_path: cache.join("stat.json"),
    }
}

fn service(vault: &Vault) -> SnapshotService {
    let paths = paths(vault);
    SnapshotService::open_for_vault(vault.dir.path(), &vault.repo(), &paths.db_path, None)
        .expect("open service")
}

fn record(service: &mut SnapshotService, vault: &Vault, text: &str) {
    fs::write(vault.note(), text).expect("write");
    let outcome = service.record_paths(&["note.md"]).expect("version");
    assert!(outcome.commit_oid.is_some());
}

fn pretend_schema_two(db: &PathBuf) {
    let mut bytes = fs::read(db).expect("read index");
    bytes[USER_VERSION_AT..USER_VERSION_AT + 4].copy_from_slice(&2_i32.to_be_bytes());
    fs::write(db, bytes).expect("write index");
}

fn listed(service: &mut SnapshotService) -> usize {
    let (versions, _) = service
        .load_versions_for_path("note.md", 50)
        .expect("list versions");
    versions.len()
}

#[gpui::test]
fn an_upgrade_keeps_every_old_version_listed(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let mut before = service(&vault);
    for text in ["one\n", "two\n", "three\n"] {
        record(&mut before, &vault, text);
    }
    assert_eq!(listed(&mut before), 3);
    drop(before);
    pretend_schema_two(&paths(&vault).db_path);

    let (workspace, cx) = open_window_with(&vault, cx, |view, window, cx| {
        view.init_vault_snapshots(&paths(&vault), window, cx)
    });
    fs::write(vault.note(), "four\n").expect("write");
    workspace.update_in(cx, |ws, window, cx| {
        ws.mark_path_dirty("note.md", cx);
        ws.save_version(window, cx);
    });
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| ws.toggle_versions_panel(window, cx));
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.versions_panel().snapshots().len(), 4);
    });
}

#[test]
fn a_lost_index_is_rebuilt_even_after_a_new_version() {
    let vault = Vault::new();
    let mut before = service(&vault);
    record(&mut before, &vault, "one\n");
    record(&mut before, &vault, "two\n");
    drop(before);
    fs::remove_file(paths(&vault).db_path).expect("lose the index");
    let mut after = service(&vault);
    record(&mut after, &vault, "three\n");
    assert_eq!(listed(&mut after), 3);
}

#[test]
fn a_commit_that_never_reached_the_index_is_listed_after_a_relaunch() {
    let vault = Vault::new();
    let mut before = service(&vault);
    record(&mut before, &vault, "one\n");
    drop(before);
    let mut engine =
        SnapshotEngine::open_or_init(vault.dir.path(), &vault.repo(), StatCache::new())
            .expect("open engine");
    fs::write(vault.note(), "two\n").expect("write");
    engine
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at_seconds(4_000_000_000),
            &mut NoopVersionSink,
        )
        .expect("commit without rows");
    let mut after = service(&vault);
    assert_eq!(listed(&mut after), 2);
    assert!(!after.ensure_versions_indexed().expect("current"));
    record(&mut after, &vault, "three\n");
    assert!(!after.ensure_versions_indexed().expect("still current"));
    assert_eq!(listed(&mut after), 3);
}

#[test]
fn a_version_whose_rows_could_not_be_written_is_listed_later() {
    let vault = Vault::new();
    let mut service = service(&vault);
    record(&mut service, &vault, "one\n");
    let refuse = "CREATE TRIGGER refuse BEFORE INSERT ON file_versions
                  BEGIN SELECT RAISE(ABORT, 'refused'); END;";
    service
        .db()
        .connection()
        .execute_batch(refuse)
        .expect("refuse");
    fs::write(vault.note(), "two\n").expect("write");
    let outcome = service.record_paths(&["note.md"]).expect("version");
    assert!(outcome.commit_oid.is_some() && outcome.index_error.is_some());
    let allow = "DROP TRIGGER refuse;";
    service
        .db()
        .connection()
        .execute_batch(allow)
        .expect("allow");
    record(&mut service, &vault, "three\n");
    assert_eq!(listed(&mut service), 3);
}

#[test]
fn versions_stay_listed_when_the_history_cannot_be_walked() {
    let vault = Vault::new();
    let mut before = service(&vault);
    for text in ["one\n", "two\n"] {
        record(&mut before, &vault, text);
    }
    let rows = before.db().list_file_versions("note.md").expect("rows");
    let (folder, file) = rows[1].commit_oid.split_at(2);
    fs::remove_file(vault.repo().join("objects").join(folder).join(file)).expect("damage");
    let forget = "DELETE FROM version_index;";
    before
        .db()
        .connection()
        .execute_batch(forget)
        .expect("forget");
    drop(before);
    let mut after = service(&vault);
    assert!(after.ensure_versions_indexed().is_err());
    assert_eq!(listed(&mut after), 2);
}

#[gpui::test]
fn the_panel_lists_versions_after_a_panic_poisoned_the_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("one", cx);
    open.save_version(cx);
    let service = open
        .versions
        .read_with(cx, |versions, _| versions.shared_service());
    let panicked = std::thread::spawn(move || {
        let _service = service.lock().expect("free");
        panic!("poison the history on purpose");
    });
    assert!(panicked.join().is_err());
    open.open_panel(cx);
    assert_eq!(open.listed(cx), 1);
}
