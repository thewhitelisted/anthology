use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io;
use std::path::{Path as FsPath, PathBuf};

use anthology_vault::db::{
    FileRecord, LinkRecord, OpenState, SCHEMA_VERSION, TagRecord, TagSource, TaskRecord, VaultDb,
};
use anthology_vault::disk_guard::{DiskHash, SaveError, is_temp_file_name, read_guarded};
use anthology_vault::index::feed::{Feed, path_of};
use anthology_vault::index::files::Files;
use anthology_vault::index::vault::Vault;
use anthology_vault::index::{Env, Index, Kind, Meta, Path};
use anthology_vault::links::Volume;
use anthology_vault::registry::system::{BookmarkError, Bookmarks, Resolved, SystemVolume};
use anthology_vault::registry::{Dirs, LocateOutcome, OpenOutcome, VaultRegistry, VaultStatus};
use anthology_vault::repeat::TaskDates;
use anthology_vault::save_batch::{Disk, HostDisk, SaveBatch};
use anthology_vault::watcher::disk::DiskView;
use anthology_vault::watcher::{Fail, FsView, Observed, Shadow, Touched, normalise};
use rusqlite::Connection;
use rustix::fs::Stat;
use tempfile::TempDir;

fn write_note(root: &FsPath, rel: &str, body: &str) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(&full, body).expect("write note");
}

fn scan_disk(root: &FsPath) -> (Shadow, Vec<(PathBuf, io::ErrorKind)>) {
    let view = DiskView::new(root).expect("disk view");
    let mut shadow = Shadow::new();
    let touched = Touched {
        paths: BTreeSet::new(),
        rescan: BTreeSet::from([PathBuf::new()]),
    };
    let batch = normalise(&mut shadow, &touched, &view.pass());
    (shadow, batch.unreadable)
}

type RowSnapshot = (Option<Vec<u8>>, bool, Vec<(Vec<u8>, Option<Path>)>);

fn snapshot_index_state(index: &Index) -> BTreeMap<Path, RowSnapshot> {
    index
        .rows()
        .map(|(path, row)| {
            (
                path.clone(),
                (
                    row.content.as_ref().map(|c| c.to_vec()),
                    row.stale,
                    row.links
                        .iter()
                        .map(|(l, t)| (l.to_vec(), t.clone()))
                        .collect(),
                ),
            )
        })
        .collect()
}

#[test]
fn watcher_overflow_reconciles_bulk_external_changes_to_match_clean_full_scan() {
    let tmp = TempDir::new().expect("tempdir");
    let root = tmp.path().join("vault");
    fs::create_dir_all(&root).expect("vault dir");

    write_note(
        &root,
        "alpha.md",
        "# Alpha\nSee [Beta](beta.md)\n- [ ] Ship alpha @due(2026-12-20)\n",
    );
    write_note(&root, "beta.md", "# Beta\nBack to [Alpha](alpha.md)\n");
    write_note(&root, "gamma.md", "# Gamma\n- [ ] Old gamma task\n");
    write_note(
        &root,
        "sub/delta.md",
        "# Delta\nLink to [Gamma](../gamma.md)\n",
    );

    let env = Vault {
        volume: Volume {
            case_sensitive: true,
        },
    };
    let files = Files::new(&root).expect("files");
    let (mut shadow, unreadable) = scan_disk(&root);
    let mut feed = Feed::new(env, 1);
    let mut incremental = Index::new();
    let startup_msg = feed.startup(&shadow, &unreadable);
    incremental.step(&env, &files, &startup_msg, 10);

    write_note(
        &root,
        "alpha.md",
        "# Alpha v2\nNow links to [Renamed](sub/renamed.md) and [New](new_note.md)\n- [x] Ship alpha\n- [ ] Follow up\n",
    );
    fs::remove_file(root.join("gamma.md")).expect("remove gamma");
    fs::rename(root.join("beta.md"), root.join("sub/renamed.md")).expect("rename beta");
    write_note(
        &root,
        "new_note.md",
        "# New\nLinks to [Delta](sub/delta.md)\n- [ ] Fresh task\n",
    );
    for i in 0..25 {
        write_note(
            &root,
            &format!("bulk/note_{i:02}.md"),
            &format!("# Bulk {i}\nLink [Alpha](../alpha.md)\n- [ ] Bulk task {i}\n"),
        );
    }

    let view = DiskView::new(&root).expect("disk view");
    let overflow = Touched {
        paths: BTreeSet::new(),
        rescan: BTreeSet::from([PathBuf::new()]),
    };
    let mut batch = normalise(&mut shadow, &overflow, &view.pass());
    batch.table = shadow.iter().map(|(p, m)| (p.clone(), *m)).collect();
    let msg = feed.batch(&batch);
    incremental.step(&env, &files, &msg, 20);

    let (clean_shadow, clean_unreadable) = scan_disk(&root);
    let mut clean_feed = Feed::new(env, 1);
    let mut clean = Index::new();
    let clean_msg = clean_feed.startup(&clean_shadow, &clean_unreadable);
    clean.step(&env, &files, &clean_msg, 20);

    let inc_state = snapshot_index_state(&incremental);
    let clean_state = snapshot_index_state(&clean);
    assert_eq!(inc_state, clean_state);
    assert!(inc_state.contains_key(&path_of(FsPath::new("sub/renamed.md"))));
    assert!(!inc_state.contains_key(&path_of(FsPath::new("beta.md"))));
    assert!(!inc_state.contains_key(&path_of(FsPath::new("gamma.md"))));
    assert!(inc_state.contains_key(&path_of(FsPath::new("bulk/note_24.md"))));
}

struct BulkMemFs {
    entries: BTreeMap<PathBuf, Meta>,
}

impl FsView for BulkMemFs {
    fn observe(&self, rel: &FsPath) -> Observed {
        match self.entries.get(rel) {
            Some(&meta) => Observed::Present {
                exact: rel.to_path_buf(),
                meta,
                nlink: 1,
            },
            None => Observed::Absent,
        }
    }

    fn list(&self, dir: &FsPath) -> Result<Vec<(PathBuf, Meta, u64)>, Fail> {
        let mut out = Vec::new();
        for (path, &meta) in &self.entries {
            let is_child = if dir.as_os_str().is_empty() {
                path.parent().is_none_or(|p| p.as_os_str().is_empty())
            } else {
                path.parent() == Some(dir)
            };
            if is_child {
                out.push((path.clone(), meta, 1));
            }
        }
        Ok(out)
    }

    fn locate(&self, _ino: u64) -> Option<PathBuf> {
        None
    }

    fn fold(&self, rel: &FsPath) -> String {
        rel.to_string_lossy().into_owned()
    }
}

#[test]
fn watcher_normalise_handles_ten_thousand_touched_paths_without_quadratic_blowup() {
    let mut entries = BTreeMap::new();
    let mut shadow = Shadow::new();
    let mut touched = Touched::default();
    let dir_meta = Meta {
        ino: 1,
        kind: Kind::Dir,
        size: 0,
        mtime_ns: 1,
        ctime_ns: 1,
        online_only: false,
    };
    entries.insert(PathBuf::from("notes"), dir_meta);
    shadow.insert(PathBuf::from("notes"), dir_meta);
    for i in 0..10_000u64 {
        let path = PathBuf::from(format!("notes/n{i:05}.md"));
        let old_meta = Meta {
            ino: 100 + i,
            kind: Kind::File,
            size: 10,
            mtime_ns: 1,
            ctime_ns: 1,
            online_only: false,
        };
        let new_meta = Meta {
            size: 20,
            mtime_ns: 2,
            ..old_meta
        };
        shadow.insert(path.clone(), old_meta);
        entries.insert(path.clone(), new_meta);
        touched.paths.insert(path);
    }
    let fs = BulkMemFs { entries };
    let started = std::time::Instant::now();
    let batch = normalise(&mut shadow, &touched, &fs);
    let elapsed = started.elapsed();
    assert_eq!(batch.events.len(), 10_000);
    assert!(
        elapsed.as_secs() < 5,
        "normalise on 10,000 paths took {elapsed:?}"
    );
}

struct PathBookmarks;

impl Bookmarks for PathBookmarks {
    fn create(&self, folder: &FsPath) -> Result<Vec<u8>, BookmarkError> {
        Ok(folder.to_string_lossy().as_bytes().to_vec())
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        let path = PathBuf::from(String::from_utf8_lossy(data).into_owned());
        if path.exists() {
            Ok(Some(Resolved { path, stale: false }))
        } else {
            Ok(None)
        }
    }

    fn start_access(&self, _folder: &FsPath) -> bool {
        true
    }

    fn stop_access(&self, _folder: &FsPath) {}
}

#[test]
fn vault_moved_while_open_is_detected_and_restored_via_locate() {
    let tmp = TempDir::new().expect("tempdir");
    let dirs = Dirs::for_home(tmp.path());
    let original = tmp.path().join("vault-original");
    let moved = tmp.path().join("vault-moved");
    fs::create_dir_all(&original).expect("create vault");
    write_note(&original, "a.md", "# A\nBody A\n");
    write_note(&original, "b.md", "# B\nBody B\n");
    write_note(&original, "sub/c.md", "# C\nBody C\n");

    let mut registry =
        VaultRegistry::load(dirs.clone(), PathBookmarks, SystemVolume).expect("load registry");
    let vault_id = match registry.open_folder(&original, 100).expect("open vault") {
        OpenOutcome::Opened { id, created } => {
            assert!(created);
            id
        }
        other => panic!("expected Opened, got {other:?}"),
    };
    let canonical_original = fs::canonicalize(&original).expect("canonical original");
    assert_eq!(
        registry.statuses().expect("statuses"),
        vec![(
            vault_id,
            VaultStatus::Live {
                path: canonical_original.clone()
            }
        )]
    );

    fs::rename(&original, &moved).expect("move vault while open");
    let statuses = registry.statuses().expect("statuses after move");
    assert_eq!(
        statuses,
        vec![(
            vault_id,
            VaultStatus::Missing {
                last_path: canonical_original
            }
        )]
    );

    let known = vec!["a.md".to_owned(), "b.md".to_owned(), "sub/c.md".to_owned()];
    let outcome = registry
        .locate(vault_id, &moved, &known, false, 200)
        .expect("locate moved vault");
    assert_eq!(outcome, LocateOutcome::Assigned);

    let canonical_moved = fs::canonicalize(&moved).expect("canonical moved");
    let reopened = VaultRegistry::load(dirs, PathBookmarks, SystemVolume).expect("reload registry");
    assert_eq!(reopened.registry().vaults.len(), 1);
    assert_eq!(
        reopened.registry().vaults[&vault_id].last_path,
        canonical_moved
    );
    assert_eq!(
        fs::read_to_string(moved.join("a.md")).expect("read a.md"),
        "# A\nBody A\n"
    );
    assert_eq!(
        fs::read_to_string(moved.join("sub/c.md")).expect("read c.md"),
        "# C\nBody C\n"
    );
}

fn build_record_from_disk(root: &FsPath, rel: &str, inode: u64) -> FileRecord {
    let bytes = fs::read(root.join(rel)).expect("read note");
    let body = String::from_utf8(bytes.clone()).expect("utf8");
    let env = Vault {
        volume: Volume {
            case_sensitive: false,
        },
    };
    let parsed = env.parse(&bytes);
    let links = parsed
        .links
        .into_iter()
        .map(|raw| {
            let target_raw = String::from_utf8_lossy(&raw).into_owned();
            let target_folded = target_raw.to_ascii_lowercase();
            LinkRecord {
                target_raw: target_raw.clone(),
                target_folded,
                label: target_raw,
                byte_start: 0,
                byte_end: 1,
            }
        })
        .collect();
    let tasks = parsed
        .tasks
        .into_iter()
        .map(|t| TaskRecord {
            byte_offset: t.byte_offset,
            line_hash: *blake3::hash(t.text.as_bytes()).as_bytes(),
            status: t.state,
            text: t.text,
            parent_heading: None,
            dates: TaskDates {
                sched: t.dates.sched,
                due: t.dates.due,
            },
            repeat: t.repeat,
            priority: t.priority,
            flagged: false,
            inline_tags: Vec::new(),
        })
        .collect();
    FileRecord {
        path: rel.to_owned(),
        folded_path: rel.to_ascii_lowercase(),
        disk_hash: DiskHash::of_bytes(&bytes),
        mtime_ns: 1_000,
        ctime_ns: 1_000,
        size: bytes.len() as u64,
        inode,
        bom_len: 0,
        stale: false,
        indexed_at: 1_000,
        body,
        aliases: Vec::new(),
        links,
        tags: vec![TagRecord {
            tag: "project".to_owned(),
            source: TagSource::Frontmatter,
            byte_start: None,
            byte_end: None,
        }],
        tasks,
    }
}

fn populate_db(db: &mut VaultDb, root: &FsPath, notes: &[&str]) {
    for (idx, rel) in notes.iter().enumerate() {
        let record = build_record_from_disk(root, rel, 100 + idx as u64);
        db.upsert_file(&record).expect("upsert file");
    }
}

#[test]
fn caches_purged_mid_session_rebuilds_identical_index_tasks_backlinks_and_fts() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    let db_path = tmp.path().join("cache/index.db");
    fs::create_dir_all(&vault).expect("vault dir");

    write_note(
        &vault,
        "alpha.md",
        "# Alpha\nQuantum entanglement notes linking [Beta](beta.md)\n- [ ] Review proofs @due(2026-12-25)\n",
    );
    write_note(
        &vault,
        "beta.md",
        "# Beta\nReferences [Alpha](alpha.md)\n- [ ] Publish draft\n",
    );
    let notes = ["alpha.md", "beta.md"];
    let hashes_before: Vec<DiskHash> = notes
        .iter()
        .map(|rel| DiskHash::of_bytes(&fs::read(vault.join(rel)).expect("read")))
        .collect();

    let (mut db, state) = VaultDb::open(&db_path).expect("open fresh db");
    assert_eq!(state, OpenState::Fresh);
    populate_db(&mut db, &vault, &notes);

    let files_before = db.all_file_metas().expect("files before");
    let tasks_before = db.load_open_tasks().expect("tasks before");
    let backlinks_before = db.backlinks_for("beta.md").expect("backlinks before");
    let fts_before = db.search_fts("entanglement", 10).expect("fts before");
    assert_eq!(files_before.len(), 2);
    assert_eq!(tasks_before.len(), 2);
    assert_eq!(backlinks_before.len(), 1);
    assert_eq!(fts_before.len(), 1);
    drop(db);

    for suffix in ["", "-wal", "-shm"] {
        let file = PathBuf::from(format!("{}{suffix}", db_path.display()));
        if file.exists() {
            fs::remove_file(&file).expect("purge cache file");
        }
    }

    let (mut rebuilt, state_after) = VaultDb::open(&db_path).expect("cold open after purge");
    assert_eq!(state_after, OpenState::Fresh);
    populate_db(&mut rebuilt, &vault, &notes);

    assert_eq!(rebuilt.all_file_metas().expect("files after"), files_before);
    assert_eq!(
        rebuilt.load_open_tasks().expect("tasks after"),
        tasks_before
    );
    assert_eq!(
        rebuilt.backlinks_for("beta.md").expect("backlinks after"),
        backlinks_before
    );
    assert_eq!(
        rebuilt.search_fts("entanglement", 10).expect("fts after"),
        fts_before
    );

    let hashes_after: Vec<DiskHash> = notes
        .iter()
        .map(|rel| DiskHash::of_bytes(&fs::read(vault.join(rel)).expect("read")))
        .collect();
    assert_eq!(hashes_before, hashes_after);
}

#[test]
fn db_schema_bump_and_corrupt_header_trigger_clean_rebuild_without_data_loss() {
    let tmp = TempDir::new().expect("tempdir");
    let vault = tmp.path().join("vault");
    fs::create_dir_all(&vault).expect("vault dir");
    write_note(&vault, "note.md", "# Note\n- [ ] Keep safe\n");
    let note_bytes_before = fs::read(vault.join("note.md")).expect("read note");

    for version in [SCHEMA_VERSION - 1, SCHEMA_VERSION + 1] {
        let db_path = tmp.path().join(format!("schema_v{version}.db"));
        {
            let conn = Connection::open(&db_path).expect("open raw sqlite");
            conn.execute_batch(&format!(
                "PRAGMA user_version = {version}; CREATE TABLE old_table (id INTEGER);"
            ))
            .expect("seed wrong schema");
        }
        let mut may_recreate = true;
        let (mut db, state) =
            VaultDb::open_or_recreate(&db_path, &mut may_recreate).expect("recreate on bump");
        assert!(matches!(state, OpenState::Recreated { .. }), "{state:?}");
        assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
        db.check_integrity().expect("integrity");
        populate_db(&mut db, &vault, &["note.md"]);
        assert_eq!(db.load_open_tasks().expect("tasks").len(), 1);
    }

    let corrupt_path = tmp.path().join("corrupt.db");
    fs::write(&corrupt_path, b"not a valid sqlite header at all!!").expect("write garbage");
    let mut may_recreate = true;
    let (mut db, state) =
        VaultDb::open_or_recreate(&corrupt_path, &mut may_recreate).expect("recreate corrupt");
    assert!(matches!(state, OpenState::Recreated { .. }), "{state:?}");
    assert!(!may_recreate);
    assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
    db.check_integrity().expect("integrity");
    populate_db(&mut db, &vault, &["note.md"]);
    assert_eq!(db.load_open_tasks().expect("tasks").len(), 1);
    assert_eq!(
        fs::read(vault.join("note.md")).expect("read note after"),
        note_bytes_before
    );
}

#[derive(Clone, Copy)]
enum FailAt {
    Write,
    Fsync,
    FullFlush,
    Rename,
}

struct EnospcDisk {
    fail_at: FailAt,
}

impl EnospcDisk {
    fn enospc() -> io::Error {
        io::Error::from_raw_os_error(libc::ENOSPC)
    }
}

impl Disk for EnospcDisk {
    fn open(&self, path: &FsPath) -> io::Result<File> {
        HostDisk.open(path)
    }

    fn open_for_update(&self, path: &FsPath) -> io::Result<File> {
        HostDisk.open_for_update(path)
    }

    fn create_new(&self, path: &FsPath) -> io::Result<File> {
        HostDisk.create_new(path)
    }

    fn stat(&self, file: &File) -> io::Result<Stat> {
        HostDisk.stat(file)
    }

    fn file_system(&self, file: &File) -> io::Result<String> {
        HostDisk.file_system(file)
    }

    fn may_replace(&self, path: &FsPath) -> io::Result<()> {
        HostDisk.may_replace(path)
    }

    fn read(&self, file: &mut File) -> io::Result<Vec<u8>> {
        HostDisk.read(file)
    }

    fn empty(&self, file: &mut File) -> io::Result<()> {
        HostDisk.empty(file)
    }

    fn write(&self, file: &mut File, bytes: &[u8]) -> io::Result<()> {
        if matches!(self.fail_at, FailAt::Write) {
            let half = bytes.len() / 2;
            let _ = HostDisk.write(file, &bytes[..half]);
            return Err(Self::enospc());
        }
        HostDisk.write(file, bytes)
    }

    fn copy_metadata(&self, from: &File, to: &File) -> io::Result<()> {
        HostDisk.copy_metadata(from, to)
    }

    fn set_modified_now(&self, file: &File) -> io::Result<()> {
        HostDisk.set_modified_now(file)
    }

    fn fsync(&self, file: &File) -> io::Result<()> {
        if matches!(self.fail_at, FailAt::Fsync) {
            return Err(Self::enospc());
        }
        HostDisk.fsync(file)
    }

    fn full_flush(&self, file: &File) -> io::Result<()> {
        if matches!(self.fail_at, FailAt::FullFlush) {
            return Err(Self::enospc());
        }
        HostDisk.full_flush(file)
    }

    fn rename(&self, from: &FsPath, to: &FsPath) -> io::Result<()> {
        if matches!(self.fail_at, FailAt::Rename) {
            return Err(Self::enospc());
        }
        HostDisk.rename(from, to)
    }

    fn remove(&self, path: &FsPath) -> io::Result<()> {
        HostDisk.remove(path)
    }
}

fn stray_temp_files(dir: &FsPath) -> Vec<PathBuf> {
    fs::read_dir(dir)
        .expect("read dir")
        .filter_map(|entry| {
            let entry = entry.ok()?;
            is_temp_file_name(&entry.file_name()).then(|| entry.path())
        })
        .collect()
}

#[test]
fn disk_full_during_atomic_save_leaves_original_intact_with_no_stray_temp_files() {
    let tmp = TempDir::new().expect("tempdir");
    let note = tmp.path().join("important.md");
    let original = b"# Important\nDo not lose this content.\n";
    let replacement = b"# Important\nUpdated content that ran out of space.\n";
    fs::write(&note, original).expect("seed note");

    for fail_at in [
        FailAt::Write,
        FailAt::Fsync,
        FailAt::FullFlush,
        FailAt::Rename,
    ] {
        let guarded = read_guarded(&note).expect("read guarded");
        let disk = EnospcDisk { fail_at };
        let mut batch = SaveBatch::new(&disk);
        let result = batch
            .prepare(&note, guarded.disk_hash, replacement)
            .and_then(|()| batch.flush())
            .and_then(|ready| {
                for save in ready {
                    save.put_in_place()?;
                }
                Ok(())
            });
        match result {
            Err(SaveError::Io { source, .. }) => {
                assert_eq!(source.raw_os_error(), Some(libc::ENOSPC));
            }
            other => panic!("expected ENOSPC SaveError::Io, got {other:?}"),
        }
        assert_eq!(fs::read(&note).expect("read original"), original);
        assert!(
            stray_temp_files(tmp.path()).is_empty(),
            "stray temp files remained after disk-full failure"
        );
    }

    let guarded = read_guarded(&note).expect("read guarded after failures");
    let mut batch = SaveBatch::new(&HostDisk);
    batch
        .prepare(&note, guarded.disk_hash, replacement)
        .expect("prepare recovery");
    for save in batch.flush().expect("flush recovery") {
        save.put_in_place().expect("put in place recovery");
    }
    assert_eq!(fs::read(&note).expect("read recovered"), replacement);
    assert!(stray_temp_files(tmp.path()).is_empty());
}
