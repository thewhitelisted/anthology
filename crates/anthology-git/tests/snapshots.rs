use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use anthology_git::{
    DEFAULT_AUTHOR_EMAIL, DEFAULT_AUTHOR_NAME, DEFAULT_HEAD_HISTORY_LIMIT, DirtyPath, GitError,
    LineDiffStats, MAX_NON_MARKDOWN_BYTES, MemoryVersionSink, NoopVersionSink, RepoKind,
    SNAPSHOT_REF, SkipReason, SnapshotEngine, SnapshotOptions, SnapshotRepo, StatCache, TreeChange,
    VersionSource, apply_tree_changes, commit_tree_cas, diff_blob_stats, external_repo_path,
    is_racy_clean, list_file_snapshots, list_head_commits, lookup_blob_in_tree, read_blob,
    read_blob_utf8, rebuild_versions_from_ref, update_snapshot_ref_cas,
};
use tempfile::TempDir;

const BASE_TIME_SECS: i64 = 1_750_000_000;
const NANOS_PER_SEC: i128 = 1_000_000_000;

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
fn existing_repo_head_index_and_status_are_byte_identical_after_snapshots() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "v1");
    fs::create_dir_all(&vault).expect("create vault");

    run_git(&vault, &["init", "-b", "main"]);
    run_git(&vault, &["config", "user.name", "Vault User"]);
    run_git(&vault, &["config", "user.email", "vault@example.com"]);

    write_file(&vault, ".gitignore", b"ignored.tmp\n");
    write_file(&vault, "notes/a.md", b"# Alpha\nline 1\n");
    run_git(&vault, &["add", ".gitignore", "notes/a.md"]);
    run_git(&vault, &["commit", "-m", "initial commit"]);

    write_file(&vault, "notes/staged.md", b"staged content\n");
    run_git(&vault, &["add", "notes/staged.md"]);
    write_file(&vault, "notes/a.md", b"# Alpha\nline 1\nunstaged edit\n");
    write_file(&vault, "notes/untracked.md", b"untracked note\n");
    write_file(&vault, "ignored.tmp", b"should be ignored\n");

    let head_bytes_before = fs::read(vault.join(".git/HEAD")).expect("read HEAD");
    let index_bytes_before = fs::read(vault.join(".git/index")).expect("read index");
    let head_oid_before = run_git(&vault, &["rev-parse", "HEAD"]);
    let status_before = run_git(&vault, &["status", "--porcelain=v1"]);

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open engine");
    assert!(matches!(
        engine.snapshot_repo().kind(),
        RepoKind::Existing { .. }
    ));
    assert!(!external.exists());

    let mut sink = MemoryVersionSink::new();
    let first = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("first snapshot");
    assert!(first.commit_oid.is_some());
    assert!(
        first
            .skipped
            .iter()
            .any(|s| s.path == "ignored.tmp" && s.reason == SkipReason::Ignored)
    );

    write_file(&vault, "notes/untracked.md", b"untracked note v2\n");
    let second = engine
        .snapshot_dirty(
            &[DirtyPath::file("notes/untracked.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut sink,
        )
        .expect("second snapshot");
    assert!(second.commit_oid.is_some());
    assert_ne!(first.commit_oid, second.commit_oid);

    let head_bytes_after = fs::read(vault.join(".git/HEAD")).expect("read HEAD after");
    let index_bytes_after = fs::read(vault.join(".git/index")).expect("read index after");
    let head_oid_after = run_git(&vault, &["rev-parse", "HEAD"]);
    let status_after = run_git(&vault, &["status", "--porcelain=v1"]);

    assert_eq!(head_bytes_before, head_bytes_after);
    assert_eq!(index_bytes_before, index_bytes_after);
    assert_eq!(head_oid_before, head_oid_after);
    assert_eq!(status_before, status_after);

    let snap_ref = run_git(&vault, &["rev-parse", SNAPSHOT_REF]);
    assert_eq!(
        snap_ref.trim(),
        second.commit_oid.as_deref().expect("second commit oid")
    );
}

#[test]
fn external_bare_repo_incremental_snapshots_and_identity_fallback() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("fresh-vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "vault-uuid-123");
    fs::create_dir_all(&vault).expect("create vault");

    write_file(&vault, "dir1/note1.md", b"hello 1\n");
    write_file(&vault, "dir2/note2.md", b"hello 2\n");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open external");
    assert!(matches!(
        engine.snapshot_repo().kind(),
        RepoKind::ExternalBare { .. }
    ));
    assert!(!vault.join(".git").exists());
    assert!(external.exists());
    assert!(engine.snapshot_repo().precompose_unicode());

    {
        let mut cfg = engine.snapshot_repo().repo().config().expect("repo config");
        cfg.set_str("user.name", "").expect("clear local user.name");
        cfg.set_str("user.email", "")
            .expect("clear local user.email");
    }
    let (name, email) = engine.snapshot_repo().resolve_identity();
    assert_eq!(name, DEFAULT_AUTHOR_NAME);
    assert_eq!(email, DEFAULT_AUTHOR_EMAIL);

    let mut sink = MemoryVersionSink::new();
    let s1 = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("s1");
    assert!(s1.commit_oid.is_some());
    assert_eq!(s1.files_hashed, 2);

    let tree1_oid = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree1")
        .expect("some tree1");
    let dir2_oid_before = engine
        .snapshot_repo()
        .repo()
        .find_tree(tree1_oid)
        .expect("find tree1")
        .get_name("dir2")
        .expect("dir2 entry")
        .id();

    let noop = engine
        .snapshot_dirty(
            &[DirtyPath::file("dir1/note1.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 5),
            &mut sink,
        )
        .expect("noop");
    assert!(noop.commit_oid.is_none());

    write_file(&vault, "dir1/note1.md", b"hello 1 updated\n");
    let s2 = engine
        .snapshot_dirty(
            &[DirtyPath::file("dir1/note1.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut sink,
        )
        .expect("s2");
    assert!(s2.commit_oid.is_some());
    assert_eq!(s2.files_hashed, 1);

    let tree2_oid = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree2")
        .expect("some tree2");
    let dir2_oid_after = engine
        .snapshot_repo()
        .repo()
        .find_tree(tree2_oid)
        .expect("find tree2")
        .get_name("dir2")
        .expect("dir2 entry")
        .id();
    assert_eq!(dir2_oid_before, dir2_oid_after);

    fs::remove_file(vault.join("dir2/note2.md")).expect("remove note2");
    let s3 = engine
        .snapshot_dirty(
            &[DirtyPath::deleted("dir2/note2.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 20),
            &mut sink,
        )
        .expect("s3");
    assert!(s3.commit_oid.is_some());
    let tree3_oid = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree3")
        .expect("some tree3");
    let tree3 = engine
        .snapshot_repo()
        .repo()
        .find_tree(tree3_oid)
        .expect("find tree3");
    assert!(tree3.get_name("dir2").is_none());
}

#[test]
fn stat_cache_racy_clean_rule_detects_same_second_edit() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "racy-vault");
    let cache_path = tmp.path().join("cache/stat_cache.json");
    fs::create_dir_all(&vault).expect("create vault");

    write_file(&vault, "note.md", b"aaaa\n");

    let stat = anthology_git::lstat_path(&vault.join("note.md"))
        .expect("lstat")
        .expect("file exists");
    let file_mtime_sec = stat.mtime_ns.div_euclid(NANOS_PER_SEC);
    assert!(is_racy_clean(stat.mtime_ns, stat.mtime_ns));
    assert!(is_racy_clean(
        stat.mtime_ns,
        file_mtime_sec * NANOS_PER_SEC + 999_999_999
    ));
    assert!(!is_racy_clean(
        stat.mtime_ns,
        (file_mtime_sec + 1) * NANOS_PER_SEC
    ));

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let same_second_time = stat.mtime_ns + 1_000;
    let first = engine
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at(same_second_time),
            &mut sink,
        )
        .expect("first snapshot");
    assert!(first.commit_oid.is_some());
    assert_eq!(first.files_hashed, 1);
    assert_eq!(first.cache_hits, 0);

    write_file(&vault, "note.md", b"bbbb\n");
    let second = engine
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at((file_mtime_sec + 5) * NANOS_PER_SEC),
            &mut sink,
        )
        .expect("racy-clean snapshot");
    assert!(second.commit_oid.is_some());
    assert_eq!(second.files_hashed, 1);
    assert_eq!(second.cache_hits, 0);

    let tip_tree = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tip tree")
        .expect("some tree");
    let (blob_oid, _) = lookup_blob_in_tree(engine.snapshot_repo().repo(), tip_tree, "note.md")
        .expect("lookup")
        .expect("blob exists");
    assert_eq!(
        read_blob_utf8(engine.snapshot_repo(), &blob_oid.to_string()).expect("read"),
        "bbbb\n"
    );

    engine.stat_cache().save(&cache_path).expect("save cache");
    let loaded = StatCache::load(&cache_path).expect("load cache");
    assert_eq!(loaded, *engine.stat_cache());

    let mut engine2 =
        SnapshotEngine::open_or_init(&vault, &external, loaded).expect("reopen with cache");
    let third = engine2
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at((file_mtime_sec + 10) * NANOS_PER_SEC),
            &mut sink,
        )
        .expect("clean cache hit");
    assert!(third.commit_oid.is_none());
    assert_eq!(third.files_hashed, 0);
    assert_eq!(third.cache_hits, 1);
}

#[test]
fn skips_symlinks_git_metadata_and_online_only_entries_safely() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "skip-vault");
    fs::create_dir_all(&vault).expect("create vault");

    write_file(&vault, "notes/real.md", b"real content\n");
    write_file(&vault, "notes/evicted.md", b"original local copy\n");
    symlink(vault.join("notes/real.md"), vault.join("notes/link.md")).expect("create symlink");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let s1 = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("s1");
    assert!(s1.commit_oid.is_some());
    assert!(
        s1.skipped
            .iter()
            .any(|s| s.path == "notes/link.md" && s.reason == SkipReason::Symlink)
    );

    let tree1 = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree1")
        .expect("some tree1");
    assert!(
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree1, "notes/link.md")
            .expect("lookup link")
            .is_none()
    );
    let evicted_blob_before =
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree1, "notes/evicted.md")
            .expect("lookup evicted")
            .expect("evicted present");

    write_file(&vault, "notes/real.md", b"updated real content\n");
    let s2 = engine
        .snapshot_dirty(
            &[
                DirtyPath::file(".git/config"),
                DirtyPath::symlink("notes/link.md"),
                DirtyPath::online_only("notes/evicted.md"),
                DirtyPath::file("notes/real.md"),
            ],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut sink,
        )
        .expect("s2");
    assert!(s2.commit_oid.is_some());
    assert!(
        s2.skipped
            .iter()
            .any(|s| s.path == ".git/config" && s.reason == SkipReason::GitMetadata)
    );
    assert!(
        s2.skipped
            .iter()
            .any(|s| s.path == "notes/link.md" && s.reason == SkipReason::Symlink)
    );
    assert!(
        s2.skipped
            .iter()
            .any(|s| s.path == "notes/evicted.md" && s.reason == SkipReason::OnlineOnly)
    );

    let tree2 = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree2")
        .expect("some tree2");
    let evicted_blob_after =
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree2, "notes/evicted.md")
            .expect("lookup evicted after")
            .expect("evicted carried forward");
    assert_eq!(evicted_blob_before, evicted_blob_after);
}

#[test]
fn ten_mib_cap_skips_oversized_non_markdown_and_carries_forward_previous_blob() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "cap-vault");
    fs::create_dir_all(&vault).expect("create vault");

    let oversized_len = usize::try_from(MAX_NON_MARKDOWN_BYTES + 1).expect("usize fits");
    let oversized_bytes = vec![b'x'; oversized_len];

    write_file(&vault, "notes/ok.md", b"hello\n");
    write_file(&vault, "assets/growing.bin", b"small-v1");
    write_file(&vault, "assets/huge.bin", &oversized_bytes);
    write_file(&vault, "notes/large.md", &oversized_bytes);

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let s1 = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("s1");
    assert!(s1.commit_oid.is_some());
    assert!(s1.skipped.iter().any(|s| {
        s.path == "assets/huge.bin"
            && s.reason == SkipReason::ExceedsSizeLimit
            && s.size == Some(MAX_NON_MARKDOWN_BYTES + 1)
    }));

    let tree1 = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree1")
        .expect("some tree1");
    assert!(
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree1, "assets/huge.bin")
            .expect("lookup huge")
            .is_none()
    );
    assert!(
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree1, "notes/large.md")
            .expect("lookup large md")
            .is_some()
    );
    let growing_before =
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree1, "assets/growing.bin")
            .expect("lookup growing")
            .expect("growing present");

    write_file(&vault, "assets/growing.bin", &oversized_bytes);
    let s2 = engine
        .snapshot_dirty(
            &[DirtyPath::file("assets/growing.bin")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut sink,
        )
        .expect("s2 oversized carry-forward");
    assert!(s2.commit_oid.is_none());
    assert!(
        s2.skipped.iter().any(|s| {
            s.path == "assets/growing.bin" && s.reason == SkipReason::ExceedsSizeLimit
        })
    );

    let tree2 = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree2")
        .expect("some tree2");
    let growing_after =
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree2, "assets/growing.bin")
            .expect("lookup growing after")
            .expect("growing still present");
    assert_eq!(growing_before, growing_after);
    assert_eq!(
        read_blob(engine.snapshot_repo(), &growing_after.0.to_string()).expect("read growing"),
        b"small-v1"
    );
}

#[test]
fn cas_ref_update_detects_concurrent_advance() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "cas-vault");
    fs::create_dir_all(&vault).expect("create vault");

    write_file(&vault, "note.md", b"v1\n");
    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let s1 = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("s1");
    let tip1 = engine
        .snapshot_repo()
        .snapshot_tip()
        .expect("tip1")
        .expect("some tip1");
    assert_eq!(tip1.to_string(), s1.commit_oid.expect("s1 oid"));

    let repo = engine.snapshot_repo().repo();
    let blob_a = repo.blob(b"branch-a\n").expect("blob a");
    let blob_b = repo.blob(b"branch-b\n").expect("blob b");

    let mut changes_a = BTreeMap::new();
    changes_a.insert(
        "note.md".to_owned(),
        TreeChange::Upsert {
            oid: blob_a,
            file_mode: 0o100644,
        },
    );
    let tree_a = apply_tree_changes(
        repo,
        Some(repo.find_commit(tip1).expect("c1").tree_id()),
        &changes_a,
    )
    .expect("tree a");

    let mut changes_b = BTreeMap::new();
    changes_b.insert(
        "note.md".to_owned(),
        TreeChange::Upsert {
            oid: blob_b,
            file_mode: 0o100644,
        },
    );
    let tree_b = apply_tree_changes(
        repo,
        Some(repo.find_commit(tip1).expect("c1").tree_id()),
        &changes_b,
    )
    .expect("tree b");

    let tip_a = commit_tree_cas(
        engine.snapshot_repo(),
        Some(tip1),
        tree_a,
        BASE_TIME_SECS + 5,
        "writer a",
    )
    .expect("writer a succeeds");

    let conflict = commit_tree_cas(
        engine.snapshot_repo(),
        Some(tip1),
        tree_b,
        BASE_TIME_SECS + 6,
        "writer b",
    );
    match conflict {
        Err(GitError::CasConflict { expected, actual }) => {
            assert_eq!(expected, Some(tip1.to_string()));
            assert_eq!(actual, Some(tip_a.to_string()));
        }
        other => panic!("expected CasConflict, got {other:?}"),
    }

    assert_eq!(
        engine.snapshot_repo().snapshot_tip().expect("tip after"),
        Some(tip_a)
    );

    let second_conflict = update_snapshot_ref_cas(repo, None, tip1, "stale create");
    assert!(matches!(second_conflict, Err(GitError::CasConflict { .. })));
}

#[test]
fn linked_worktree_is_rejected() {
    let tmp = TempDir::new().expect("tempdir");
    let main_repo = tmp.path().join("main-repo");
    let linked = tmp.path().join("linked-wt");
    let external = external_repo_path(&tmp.path().join("app_support"), "wt-vault");
    fs::create_dir_all(&main_repo).expect("create main");

    run_git(&main_repo, &["init", "-b", "main"]);
    write_file(&main_repo, "README.md", b"hello\n");
    run_git(&main_repo, &["add", "README.md"]);
    run_git(&main_repo, &["commit", "-m", "init"]);
    run_git(
        &main_repo,
        &[
            "worktree",
            "add",
            "-b",
            "feature",
            linked.to_str().expect("utf8 path"),
        ],
    );

    let err = SnapshotRepo::open_or_init(&linked, &external);
    assert!(matches!(err, Err(GitError::LinkedWorktree(_))));
}

#[test]
fn history_diff_stats_blob_restore_head_fallback_and_sink_rebuild() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "hist-vault");
    fs::create_dir_all(&vault).expect("create vault");

    run_git(&vault, &["init", "-b", "main"]);
    run_git(&vault, &["config", "user.name", "History User"]);
    run_git(&vault, &["config", "user.email", "hist@example.com"]);

    write_file(&vault, "doc.md", b"line 1\nline 2\n");
    run_git(&vault, &["add", "doc.md"]);
    run_git(&vault, &["commit", "-m", "git commit 1"]);

    write_file(&vault, "other.md", b"unrelated\n");
    run_git(&vault, &["add", "other.md"]);
    run_git(&vault, &["commit", "-m", "git commit other"]);

    write_file(&vault, "doc.md", b"line 1\nline 2 edited\nline 3\n");
    run_git(&vault, &["add", "doc.md"]);
    run_git(&vault, &["commit", "-m", "git commit 2"]);

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut live_sink = MemoryVersionSink::new();

    engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut live_sink)
        .expect("snap 1");

    write_file(&vault, "other.md", b"unrelated v2\n");
    engine
        .snapshot_dirty(
            &[DirtyPath::file("other.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut live_sink,
        )
        .expect("snap 2 other only");

    write_file(
        &vault,
        "doc.md",
        b"line 1\nline 2 edited\nline 3\nline 4\nline 5\n",
    );
    engine
        .snapshot_dirty(
            &[DirtyPath::file("doc.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 20),
            &mut live_sink,
        )
        .expect("snap 3 doc updated");

    let snap_history =
        list_file_snapshots(engine.snapshot_repo(), "doc.md", 50).expect("snap history");
    assert_eq!(snap_history.len(), 2);
    assert_eq!(snap_history[0].source, VersionSource::Snapshot);
    assert_eq!(snap_history[1].source, VersionSource::Snapshot);
    assert_eq!(snap_history[0].timestamp, BASE_TIME_SECS + 20);
    assert_eq!(snap_history[1].timestamp, BASE_TIME_SECS);

    let head_history =
        list_head_commits(engine.snapshot_repo(), "doc.md", DEFAULT_HEAD_HISTORY_LIMIT)
            .expect("head history");
    assert_eq!(head_history.len(), 2);
    assert_eq!(head_history[0].source, VersionSource::GitCommit);
    assert_eq!(head_history[0].summary, "git commit 2");
    assert_eq!(head_history[1].summary, "git commit 1");

    let stats_initial =
        diff_blob_stats(engine.snapshot_repo(), None, &snap_history[1].blob_oid).expect("initial");
    assert_eq!(
        stats_initial,
        LineDiffStats {
            added: 3,
            removed: 0
        }
    );

    let stats_delta = diff_blob_stats(
        engine.snapshot_repo(),
        Some(&snap_history[1].blob_oid),
        &snap_history[0].blob_oid,
    )
    .expect("delta");
    assert_eq!(
        stats_delta,
        LineDiffStats {
            added: 2,
            removed: 0
        }
    );

    let restored =
        read_blob_utf8(engine.snapshot_repo(), &snap_history[1].blob_oid).expect("read old blob");
    assert_eq!(restored, "line 1\nline 2 edited\nline 3\n");

    let mut rebuilt_sink = MemoryVersionSink::new();
    let count =
        rebuild_versions_from_ref(engine.snapshot_repo(), &mut rebuilt_sink).expect("rebuild sink");
    assert_eq!(count, live_sink.records().len());
    assert_eq!(rebuilt_sink.records(), live_sink.records());
}

#[test]
fn incremental_snapshot_of_five_dirty_files_is_fast() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "perf-vault");
    fs::create_dir_all(&vault).expect("create vault");

    for folder in 0..20 {
        for idx in 0..25 {
            let rel = format!("folder_{folder:02}/note_{idx:02}.md");
            write_file(
                &vault,
                &rel,
                format!("# Note {folder}-{idx}\nbody\n").as_bytes(),
            );
        }
    }

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let initial = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("initial full snapshot");
    assert_eq!(initial.files_hashed, 500);

    let dirty: Vec<DirtyPath> = (0..5)
        .map(|i| {
            let rel = format!("folder_{i:02}/note_00.md");
            write_file(
                &vault,
                &rel,
                format!("# Updated {i}\nnew body\n").as_bytes(),
            );
            DirtyPath::file(rel)
        })
        .collect();

    let start = Instant::now();
    let outcome = engine
        .snapshot_dirty(
            &dirty,
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut sink,
        )
        .expect("incremental snapshot");
    let elapsed = start.elapsed();

    assert!(outcome.commit_oid.is_some());
    assert_eq!(outcome.files_hashed, 5);
    assert!(
        elapsed < Duration::from_millis(250),
        "incremental snapshot of 5 dirty files took {elapsed:?}"
    );
}

#[test]
fn unicode_precomposition_path_validation_and_timeout() {
    let nfd = "cafe\u{0301}/note.md";
    let nfc = "caf\u{00e9}/note.md";
    assert_eq!(
        anthology_git::normalize_vault_rel(nfd, true).expect("nfc"),
        nfc
    );
    assert_eq!(
        anthology_git::normalize_vault_rel(nfd, false).expect("raw"),
        nfd
    );
    assert!(anthology_git::normalize_vault_rel("../escape.md", true).is_err());
    assert!(anthology_git::normalize_vault_rel("/abs.md", true).is_err());
    assert!(anthology_git::normalize_vault_rel("", true).is_err());

    assert!(anthology_git::is_markdown_path("notes/a.md"));
    assert!(anthology_git::is_markdown_path("notes/A.MD"));
    assert!(!anthology_git::is_markdown_path("assets/video.mp4"));
    assert!(!anthology_git::is_markdown_path("README"));

    assert!(anthology_git::is_git_metadata_path(".git"));
    assert!(anthology_git::is_git_metadata_path(".git/HEAD"));
    assert!(anthology_git::is_git_metadata_path("sub/.git/config"));
    assert!(anthology_git::is_git_metadata_path(".GIT/HEAD"));
    assert!(!anthology_git::is_git_metadata_path(".gitignore"));

    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "timeout-vault");
    fs::create_dir_all(&vault).expect("create vault");
    write_file(&vault, "note.md", b"content\n");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;
    let mut opts = SnapshotOptions::at_seconds(BASE_TIME_SECS);
    opts.timeout = Some(Duration::ZERO);
    let err = engine.snapshot_dirty(&[DirtyPath::file("note.md")], &opts, &mut sink);
    assert!(matches!(err, Err(GitError::Timeout)));
    assert!(
        engine
            .snapshot_repo()
            .snapshot_tip()
            .expect("tip")
            .is_none()
    );
}

#[test]
fn replacing_directory_with_same_named_file_preserves_new_file_blob() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "dir-to-file-vault");
    fs::create_dir_all(&vault).expect("create vault");

    write_file(&vault, "foo/bar.md", b"nested content\n");
    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let s1 = engine
        .snapshot_full(&SnapshotOptions::at_seconds(BASE_TIME_SECS), &mut sink)
        .expect("s1");
    assert!(s1.commit_oid.is_some());

    fs::remove_dir_all(vault.join("foo")).expect("remove dir foo");
    write_file(&vault, "foo", b"replacement file content\n");

    let s2 = engine
        .snapshot_dirty(
            &[DirtyPath::deleted("foo/bar.md"), DirtyPath::file("foo")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS + 10),
            &mut sink,
        )
        .expect("s2");
    assert!(s2.commit_oid.is_some());

    let tree2 = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree2")
        .expect("some tree2");
    let (blob_oid, _) = lookup_blob_in_tree(engine.snapshot_repo().repo(), tree2, "foo")
        .expect("lookup foo")
        .expect("foo blob must exist after dir->file replacement");
    assert_eq!(
        read_blob_utf8(engine.snapshot_repo(), &blob_oid.to_string()).expect("read foo"),
        "replacement file content\n"
    );
    assert!(
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree2, "foo/bar.md")
            .expect("lookup old nested")
            .is_none()
    );
}

#[test]
fn intermediate_directory_symlink_is_skipped_and_never_followed() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let outside = tmp.path().join("outside");
    let external = external_repo_path(&tmp.path().join("app_support"), "symlink-dir-vault");
    fs::create_dir_all(&vault).expect("create vault");
    fs::create_dir_all(&outside).expect("create outside");

    write_file(&outside, "secret.txt", b"outside secret\n");
    write_file(&vault, "notes/ok.md", b"ok\n");
    symlink(&outside, vault.join("link_dir")).expect("symlink outside dir");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let outcome = engine
        .snapshot_dirty(
            &[
                DirtyPath::file("link_dir/secret.txt"),
                DirtyPath::file("notes/ok.md"),
            ],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS),
            &mut sink,
        )
        .expect("snapshot dirty");
    assert!(outcome.commit_oid.is_some());
    assert!(
        outcome
            .skipped
            .iter()
            .any(|s| s.path == "link_dir/secret.txt" && s.reason == SkipReason::Symlink)
    );

    let tree = engine
        .snapshot_repo()
        .snapshot_tree_oid()
        .expect("tree")
        .expect("some tree");
    assert!(
        lookup_blob_in_tree(engine.snapshot_repo().repo(), tree, "link_dir/secret.txt")
            .expect("lookup escaped path")
            .is_none()
    );
}

#[test]
fn delete_only_dirty_snapshot_with_no_prior_snapshot_is_noop() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let external = external_repo_path(&tmp.path().join("app_support"), "delete-init-vault");
    fs::create_dir_all(&vault).expect("create vault");

    let mut engine =
        SnapshotEngine::open_or_init(&vault, &external, StatCache::new()).expect("open");
    let mut sink = NoopVersionSink;

    let noop = engine
        .snapshot_dirty(
            &[DirtyPath::deleted("nonexistent.md")],
            &SnapshotOptions::at_seconds(BASE_TIME_SECS),
            &mut sink,
        )
        .expect("delete-only initial");
    assert!(noop.commit_oid.is_none());
    assert!(
        engine
            .snapshot_repo()
            .snapshot_tip()
            .expect("tip")
            .is_none()
    );
}
