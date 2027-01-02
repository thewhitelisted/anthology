use std::fs;
use std::path::Path;
use std::sync::Arc;

use anthology_git::{
    CommitGate, DirtyPath, FileVersionRecord, GitError, MemoryVersionSink, SnapshotEngine,
    SnapshotOptions, SnapshotOutcome, StatCache, VersionSink, read_blob, rebuild_versions_from_ref,
    restore_point_of_message,
};
use tempfile::TempDir;

const BASE: i64 = 1_750_000_000;

struct Vault {
    tmp: TempDir,
    engine: SnapshotEngine,
    sink: MemoryVersionSink,
    now: i64,
}

impl Vault {
    fn new() -> Self {
        Self::at(|root| root.join("vault"))
    }

    fn at(vault: impl Fn(&Path) -> std::path::PathBuf) -> Self {
        let tmp = TempDir::new().expect("tempdir");
        let root = vault(tmp.path());
        fs::create_dir_all(&root).expect("vault");
        let engine =
            SnapshotEngine::open_or_init(&root, &tmp.path().join("repo.git"), StatCache::new())
                .expect("engine");
        Self {
            tmp,
            engine,
            sink: MemoryVersionSink::new(),
            now: BASE,
        }
    }

    fn write(&self, rel: &str, text: &str) {
        let path = self.engine.snapshot_repo().vault_root().join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("parents");
        fs::write(path, text).expect("write");
    }

    fn options(&mut self) -> SnapshotOptions {
        self.now += 10;
        SnapshotOptions::at_seconds(self.now)
    }

    fn snapshot(
        &mut self,
        dirty: &[&str],
        options: &SnapshotOptions,
    ) -> Result<SnapshotOutcome, GitError> {
        let dirty: Vec<DirtyPath> = dirty.iter().map(|&path| DirtyPath::file(path)).collect();
        self.engine.snapshot_dirty(&dirty, options, &mut self.sink)
    }

    fn mark(&mut self, dirty: &[&str], restored: &str) -> Result<SnapshotOutcome, GitError> {
        let mut options = self.options();
        options.restore_point = Some(restored.to_owned());
        self.snapshot(dirty, &options)
    }

    fn rows(&self) -> Vec<(String, bool)> {
        self.sink
            .records()
            .iter()
            .map(|row| (row.path.clone(), row.restore_point))
            .collect()
    }

    fn assert_rebuilt_rows_equal_live_rows(&self) {
        let mut rebuilt = MemoryVersionSink::new();
        rebuild_versions_from_ref(self.engine.snapshot_repo(), &mut rebuilt).expect("rebuild");
        let sorted = |rows: &[FileVersionRecord]| {
            let mut rows = rows.to_vec();
            rows.sort_by(|a, b| (a.timestamp, &a.path).cmp(&(b.timestamp, &b.path)));
            rows
        };
        assert_eq!(sorted(rebuilt.records()), sorted(self.sink.records()));
    }
}

fn row(path: &str, marked: bool) -> (String, bool) {
    (path.to_owned(), marked)
}

#[test]
fn a_restore_point_is_recorded_even_when_nothing_changed() {
    let mut vault = Vault::new();
    vault.write("a/note.md", "one\n");
    let options = vault.options();
    let first = vault.snapshot(&["a/note.md"], &options).expect("first");
    let options = vault.options();
    let unmarked = vault.snapshot(&["a/note.md"], &options).expect("unmarked");
    assert_eq!(unmarked.commit_oid, None);
    let marked = vault.mark(&["a/note.md"], "a/note.md").expect("marked");
    assert!(marked.commit_oid.is_some());
    assert_eq!(marked.tree_oid, first.tree_oid);
    assert_eq!(
        vault.rows(),
        [row("a/note.md", false), row("a/note.md", true)]
    );
    vault.assert_rebuilt_rows_equal_live_rows();
}

#[test]
fn only_the_restored_path_is_marked() {
    let mut vault = Vault::new();
    vault.write("note.md", "one\n");
    vault.write("other.md", "one\n");
    vault
        .mark(&["note.md", "other.md"], "note.md")
        .expect("marked");
    assert_eq!(vault.rows(), [row("note.md", true), row("other.md", false)]);
    vault.assert_rebuilt_rows_equal_live_rows();
}

#[test]
fn a_restored_path_with_odd_characters_survives_the_rebuild() {
    let name = "odd \"name\"\nAnthology-Restore-Point: \"x\"\n\n\u{e9}.md";
    let mut vault = Vault::new();
    vault.write(name, "one\n");
    vault.mark(&[name], name).expect("marked");
    assert_eq!(vault.rows(), [row(name, true)]);
    vault.assert_rebuilt_rows_equal_live_rows();
}

#[test]
fn a_vault_inside_a_repository_marks_its_own_paths() {
    let mut vault = Vault::at(|root| {
        git2::Repository::init(root.join("outer")).expect("outer repository");
        root.join("outer/notes")
    });
    vault.write("note.md", "one\n");
    vault.mark(&["note.md"], "note.md").expect("marked");
    vault.mark(&["note.md"], "note.md").expect("marked again");
    assert_eq!(vault.rows(), [row("note.md", true), row("note.md", true)]);
    vault.assert_rebuilt_rows_equal_live_rows();
    assert!(!vault.tmp.path().join("repo.git").exists());
}

#[test]
fn a_message_without_a_trailer_is_unmarked() {
    for message in [
        "anthology: auto-snapshot",
        "Anthology-Restore-Point: \"a.md\"",
        "title\n\nAnthology-Restore-Point: a.md",
        "title\n\nAnthology-Restore-Point: \"a.md\"\n\nmore",
    ] {
        assert_eq!(restore_point_of_message(message), None, "{message:?}");
    }
    assert_eq!(
        restore_point_of_message("title\n\nAnthology-Restore-Point: \"a.md\"\n"),
        Some("a.md".to_owned())
    );
}

#[test]
fn a_skipped_path_cannot_be_a_restore_point() {
    let mut vault = Vault::new();
    vault.write(".git/note.md", "one\n");
    let result = vault.mark(&[".git/note.md"], ".git/note.md");
    assert!(
        matches!(result, Err(GitError::RestorePointSkipped { .. })),
        "{result:?}"
    );
    assert!(vault.rows().is_empty());
}

#[test]
fn a_path_without_a_file_cannot_be_a_restore_point() {
    let mut vault = Vault::new();
    vault.write("note.md", "one\n");
    let options = vault.options();
    vault.snapshot(&["note.md"], &options).expect("one");
    vault.write("other.md", "other\n");
    let note = vault.engine.snapshot_repo().vault_root().join("note.md");
    fs::remove_file(note).expect("remove");
    let tip = vault.engine.snapshot_repo().snapshot_tip().expect("tip");
    let result = vault.mark(&["note.md", "other.md"], "note.md");
    assert!(
        matches!(result, Err(GitError::RestorePointMissing { .. })),
        "{result:?}"
    );
    assert_eq!(
        vault.engine.snapshot_repo().snapshot_tip().expect("tip"),
        tip
    );
    assert_eq!(vault.rows().len(), 1);
}

#[test]
fn given_text_is_recorded_instead_of_the_file_and_the_file_afterwards() {
    let mut vault = Vault::new();
    vault.write("note.md", "theirs\n");
    let mut options = vault.options();
    options
        .texts
        .insert("note.md".to_owned(), Arc::from(&b"mine\n"[..]));
    vault.snapshot(&["note.md"], &options).expect("mine");
    let options = vault.options();
    vault.snapshot(&["note.md"], &options).expect("theirs");
    let texts: Vec<Vec<u8>> = vault
        .sink
        .records()
        .iter()
        .map(|row| read_blob(vault.engine.snapshot_repo(), &row.blob_oid).expect("blob"))
        .collect();
    assert_eq!(texts, [b"mine\n".to_vec(), b"theirs\n".to_vec()]);
    vault.assert_rebuilt_rows_equal_live_rows();
}

#[test]
fn a_snapshot_that_was_given_up_leaves_no_commit() {
    let mut vault = Vault::new();
    vault.write("note.md", "one\n");
    let gate = Arc::new(CommitGate::new());
    assert!(gate.abandon());
    let mut options = vault.options();
    options.gate = Some(gate);
    let result = vault.snapshot(&["note.md"], &options);
    assert!(matches!(result, Err(GitError::Abandoned)), "{result:?}");
    assert_eq!(
        vault.engine.snapshot_repo().snapshot_tip().expect("tip"),
        None
    );
}

#[derive(Debug, thiserror::Error)]
#[error("the index is unavailable")]
struct Unavailable;

struct BrokenSink;

impl VersionSink for BrokenSink {
    type Error = Unavailable;

    fn record_commit(
        &mut self,
        _: &[FileVersionRecord],
        _: Option<&str>,
        _: &str,
    ) -> Result<(), Unavailable> {
        Err(Unavailable)
    }

    fn replace_all(&mut self, _: &[FileVersionRecord], _: Option<&str>) -> Result<(), Unavailable> {
        Err(Unavailable)
    }
}

#[test]
fn a_commit_whose_rows_could_not_be_written_is_still_a_version() {
    let mut vault = Vault::new();
    vault.write("note.md", "one\n");
    let options = vault.options();
    let outcome = vault
        .engine
        .snapshot_dirty(&[DirtyPath::file("note.md")], &options, &mut BrokenSink)
        .expect("committed");
    assert!(outcome.commit_oid.is_some());
    assert_eq!(
        outcome.index_error.as_deref(),
        Some("the index is unavailable")
    );
}
