use std::fs;
use std::path::Path;
use std::process::Command;

use anthology_git::{
    DirtyPath, MemoryVersionSink, RepoKind, SNAPSHOT_REF, SnapshotEngine, SnapshotOptions,
    StatCache, external_repo_path, list_file_snapshots, read_blob_utf8,
};
use tempfile::TempDir;

const BASE_TIME_SECS: i64 = 1_750_000_000;

fn run_git(dir: &Path, args: &[&str]) -> String {
    let output = Command::new("git")
        .args(args)
        .current_dir(dir)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .output()
        .expect("run git");
    assert!(
        output.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("git output utf8")
}

fn write_file(root: &Path, rel: &str, bytes: &[u8]) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(&full, bytes).expect("write file");
}

#[test]
fn interrupted_snapshot_lock_and_corrupt_ref_in_external_repo_leave_notes_untouched_and_recover() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "crash-v1");
    fs::create_dir_all(&vault).expect("vault dir");

    write_file(&vault, "note.md", b"# Note\nversion 1\n");
    write_file(&vault, "sub/other.md", b"# Other\nbody\n");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open external");
    assert!(matches!(
        engine.snapshot_repo().kind(),
        RepoKind::ExternalBare { .. }
    ));
    let mut sink = MemoryVersionSink::new();
    let first = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("initial snapshot");
    assert!(first.commit_oid.is_some());

    let ref_path = external.join(SNAPSHOT_REF);
    let lock_path = external.join(format!("{SNAPSHOT_REF}.lock"));
    fs::write(&lock_path, b"stale lock from crash").expect("write stale lock");

    write_file(&vault, "note.md", b"# Note\nversion 2\n");
    let blocked = engine.snapshot_dirty(
        &[DirtyPath::file("note.md")],
        &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
        &mut sink,
    );
    assert!(blocked.is_err(), "stale ref lock should reject commit");
    assert_eq!(
        fs::read(vault.join("note.md")).expect("note intact"),
        b"# Note\nversion 2\n"
    );
    assert_eq!(
        fs::read(vault.join("sub/other.md")).expect("other intact"),
        b"# Other\nbody\n"
    );

    fs::remove_file(&lock_path).expect("clear stale lock");
    let after_lock = engine
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 20),
            &mut sink,
        )
        .expect("snapshot recovers after lock removal");
    assert!(after_lock.commit_oid.is_some());

    fs::write(&ref_path, b"corrupt-non-hex-oid\n").expect("corrupt snapshot ref");
    let mut reopened =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("reopen external");
    let corrupt_err =
        reopened.snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS + 30), &mut sink);
    assert!(corrupt_err.is_err(), "corrupt snapshot ref should error");
    assert_eq!(
        fs::read(vault.join("note.md")).expect("note still intact"),
        b"# Note\nversion 2\n"
    );

    fs::remove_file(&ref_path).expect("remove corrupt ref");
    let recovered = reopened
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS + 40), &mut sink)
        .expect("snapshot recovers after removing corrupt ref");
    let recovered_oid = recovered.commit_oid.expect("recovered commit oid");
    let versions = list_file_snapshots(reopened.snapshot_repo(), "note.md", 10).expect("list");
    assert_eq!(versions.len(), 1);
    assert_eq!(versions[0].commit_oid, recovered_oid);
    assert_eq!(
        read_blob_utf8(reopened.snapshot_repo(), &versions[0].blob_oid).expect("read blob"),
        "# Note\nversion 2\n"
    );
}

#[test]
fn wiped_or_corrupt_external_repo_leaves_notes_untouched_and_reinitializes_cleanly() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "crash-v2");
    fs::create_dir_all(&vault).expect("vault dir");
    write_file(&vault, "alpha.md", b"# Alpha\nimportant text\n");
    write_file(&vault, "beta.md", b"# Beta\nmore text\n");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open external");
    let mut sink = MemoryVersionSink::new();
    engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("first snapshot");
    drop(engine);

    fs::write(external.join("objects/pack/corrupt.pack"), b"PACKtruncated").expect("write pack");
    fs::remove_dir_all(&external).expect("wipe corrupt external repo");

    assert_eq!(
        fs::read(vault.join("alpha.md")).expect("alpha intact"),
        b"# Alpha\nimportant text\n"
    );
    assert_eq!(
        fs::read(vault.join("beta.md")).expect("beta intact"),
        b"# Beta\nmore text\n"
    );

    let mut fresh =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("reinit external");
    let outcome = fresh
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS + 50), &mut sink)
        .expect("fresh snapshot");
    assert!(outcome.commit_oid.is_some());
    let versions = list_file_snapshots(fresh.snapshot_repo(), "alpha.md", 10).expect("list");
    assert_eq!(versions.len(), 1);
    assert_eq!(
        read_blob_utf8(fresh.snapshot_repo(), &versions[0].blob_oid).expect("read blob"),
        "# Alpha\nimportant text\n"
    );
}

#[test]
fn existing_repo_head_index_and_status_survive_corrupt_snapshot_ref_and_recovery() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "unused");
    fs::create_dir_all(&vault).expect("vault dir");

    run_git(&vault, &["init", "-b", "main"]);
    run_git(&vault, &["config", "user.name", "Vault User"]);
    run_git(&vault, &["config", "user.email", "vault@example.com"]);

    write_file(&vault, "tracked.md", b"# Tracked\nbase\n");
    run_git(&vault, &["add", "tracked.md"]);
    run_git(&vault, &["commit", "-m", "initial"]);

    write_file(&vault, "staged.md", b"# Staged\n");
    run_git(&vault, &["add", "staged.md"]);
    write_file(&vault, "tracked.md", b"# Tracked\nbase\nlocal edit\n");
    write_file(&vault, "untracked.md", b"# Untracked\n");

    let head_before = fs::read(vault.join(".git/HEAD")).expect("HEAD");
    let index_before = fs::read(vault.join(".git/index")).expect("index");
    let status_before = run_git(&vault, &["status", "--porcelain=v1"]);

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open existing");
    let mut sink = MemoryVersionSink::new();
    engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("initial snapshot");

    let ref_path = vault.join(".git").join(SNAPSHOT_REF);
    fs::write(&ref_path, b"not-a-valid-sha\n").expect("corrupt snapshot ref");
    let err = engine.snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS + 10), &mut sink);
    assert!(err.is_err());

    assert_eq!(
        fs::read(vault.join(".git/HEAD")).expect("HEAD"),
        head_before
    );
    assert_eq!(
        fs::read(vault.join(".git/index")).expect("index"),
        index_before
    );
    assert_eq!(
        run_git(&vault, &["status", "--porcelain=v1"]),
        status_before
    );

    fs::remove_file(&ref_path).expect("clear corrupt snapshot ref");
    let recovered = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS + 20), &mut sink)
        .expect("recover snapshot");
    assert!(recovered.commit_oid.is_some());

    assert_eq!(
        fs::read(vault.join(".git/HEAD")).expect("HEAD"),
        head_before
    );
    assert_eq!(
        fs::read(vault.join(".git/index")).expect("index"),
        index_before
    );
    assert_eq!(
        run_git(&vault, &["status", "--porcelain=v1"]),
        status_before
    );
    assert_eq!(
        fs::read(vault.join("tracked.md")).expect("tracked intact"),
        b"# Tracked\nbase\nlocal edit\n"
    );
}
