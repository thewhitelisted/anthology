use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::num::NonZeroU32;
use std::time::Instant;

use anthology_vault::agenda::{Priority, TaskState};
use anthology_vault::dates::{Interval, RepeatRule, Unit};
use anthology_vault::db::{
    DbError, FileRecord, FileVersion, LinkRecord, OpenState, SCHEMA_VERSION, TagRecord, TagSource,
    TaskRecord, VaultDb,
};
use anthology_vault::disk_guard::DiskHash;
use anthology_vault::registry::overlap::path_key;
use anthology_vault::repeat::TaskDates;
use jiff::civil::Date;
use proptest::prelude::*;

fn hash_of(seed: &str) -> DiskHash {
    DiskHash::of_bytes(seed.as_bytes())
}

fn line_hash_of(seed: &str) -> [u8; 32] {
    *DiskHash::of_bytes(seed.as_bytes()).as_bytes()
}

fn date(y: i16, m: i8, d: i8) -> Date {
    Date::new(y, m, d).expect("valid test date")
}

fn minimal_file(path: &str, body: &str) -> FileRecord {
    FileRecord {
        path: path.to_owned(),
        folded_path: path_key(path, false),
        disk_hash: hash_of(body),
        mtime_ns: 1_700_000_000_000_000_000,
        ctime_ns: 1_700_000_000_000_000_123,
        size: body.len() as u64,
        inode: 42_001,
        bom_len: 0,
        stale: false,
        indexed_at: 1_700_000_000,
        body: body.to_owned(),
        aliases: Vec::new(),
        links: Vec::new(),
        tags: Vec::new(),
        tasks: Vec::new(),
    }
}

#[test]
fn open_file_configures_wal_checkpoints_foreign_keys_synchronous_busy_timeout() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("nested").join("index.sqlite");

    let (db, state) = VaultDb::open(&db_path).expect("open fresh");
    assert_eq!(state, OpenState::Fresh);
    assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
    db.check_integrity().expect("integrity ok");

    let conn = db.connection();
    let journal: String = conn
        .query_row("PRAGMA journal_mode", [], |r| r.get(0))
        .expect("journal_mode");
    assert_eq!(journal.to_ascii_lowercase(), "wal");

    let fk: i64 = conn
        .query_row("PRAGMA foreign_keys", [], |r| r.get(0))
        .expect("foreign_keys");
    assert_eq!(fk, 1);

    let sync: i64 = conn
        .query_row("PRAGMA synchronous", [], |r| r.get(0))
        .expect("synchronous");
    assert_eq!(sync, 1);

    let busy: i64 = conn
        .query_row("PRAGMA busy_timeout", [], |r| r.get(0))
        .expect("busy_timeout");
    assert_eq!(busy, 5000);

    let checkpoint: i64 = conn
        .query_row("PRAGMA wal_autocheckpoint", [], |r| r.get(0))
        .expect("wal_autocheckpoint");
    assert_eq!(checkpoint, 100);

    let limit: i64 = conn
        .query_row("PRAGMA journal_size_limit", [], |r| r.get(0))
        .expect("journal_size_limit");
    assert_eq!(limit, 1 << 20);
}

#[test]
fn the_wal_shrinks_back_to_one_mib_after_a_large_write_is_checkpointed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("index.sqlite");
    let wal = dir.path().join("index.sqlite-wal");
    let (mut db, _) = VaultDb::open(&db_path).expect("open fresh");
    let words: String = (0..400_000).map(|n| format!("w{n} ")).collect();
    db.upsert_file(&minimal_file("Big.md", &words))
        .expect("a large note");
    assert!(fs::metadata(&wal).expect("wal").len() > 1 << 21);
    db.upsert_file(&minimal_file("Small.md", "small"))
        .expect("a small note");
    assert!(fs::metadata(&wal).expect("wal").len() <= 1 << 20);
}

#[test]
fn open_lifecycle_fresh_ready_version_mismatch_and_missing_tables_recreate() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("cache.sqlite");

    {
        let (mut db, state) = VaultDb::open(&db_path).expect("fresh open");
        assert_eq!(state, OpenState::Fresh);
        db.upsert_file(&minimal_file("Notes/A.md", "alpha body"))
            .expect("insert A");
    }

    {
        let (db, state) = VaultDb::open(&db_path).expect("ready open");
        assert_eq!(state, OpenState::Ready);
        assert_eq!(db.all_file_metas().expect("metas").len(), 1);
        db.connection()
            .execute_batch("PRAGMA user_version = 99;")
            .expect("bump user_version");
        assert_eq!(db.schema_version().expect("updated version"), 99);
    }

    {
        let (mut db, state) = VaultDb::open(&db_path).expect("recreate on version bump");
        assert_eq!(
            state,
            OpenState::Recreated {
                previous_version: 99
            }
        );
        assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
        assert!(
            db.all_file_metas()
                .expect("empty after recreate")
                .is_empty()
        );
        let fk: i64 = db
            .connection()
            .query_row("PRAGMA foreign_keys", [], |r| r.get(0))
            .expect("fk");
        assert_eq!(fk, 1);
        db.upsert_file(&minimal_file("Notes/B.md", "beta body"))
            .expect("usable after recreate");
        db.connection()
            .execute_batch("DROP TABLE tags;")
            .expect("drop tags");
    }

    {
        let (db, state) = VaultDb::open(&db_path).expect("recreate on missing table");
        assert_eq!(
            state,
            OpenState::Recreated {
                previous_version: SCHEMA_VERSION
            }
        );
        assert!(db.all_file_metas().expect("empty").is_empty());
        db.connection()
            .execute_batch("PRAGMA user_version = 0;")
            .expect("reset user_version");
    }

    {
        let (db, state) = VaultDb::open(&db_path).expect("recreate when version 0 with tables");
        assert_eq!(
            state,
            OpenState::Recreated {
                previous_version: 0
            }
        );
        assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
        db.connection()
            .execute_batch("PRAGMA user_version = -7;")
            .expect("set negative user_version");
        assert_eq!(db.schema_version().expect("negative version"), -7);
    }

    {
        let (db, state) = VaultDb::open(&db_path).expect("recreate on negative user_version");
        assert_eq!(
            state,
            OpenState::Recreated {
                previous_version: -7
            }
        );
        assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
        db.check_integrity().expect("integrity ok");
    }
}

const INDEX_TABLES: [&str; 7] = [
    "index_links",
    "index_rows",
    "index_memory_parts",
    "index_memory",
    "index_unreadable",
    "index_folders",
    "index_files",
];

fn version_one_database(db_path: &std::path::Path, drop_index_tables: bool) {
    let (mut db, _) = VaultDb::open(db_path).expect("fresh open");
    db.upsert_file(&minimal_file("Notes/A.md", "alpha body"))
        .expect("insert A");
    db.record_file_version(&FileVersion {
        path: "Notes/A.md".to_owned(),
        commit_oid: "c".repeat(40),
        blob_oid: "b".repeat(40),
        timestamp: 1,
        restore_point: false,
    })
    .expect("record a version");
    if drop_index_tables {
        for table in INDEX_TABLES {
            db.connection()
                .execute_batch(&format!("DROP TABLE {table};"))
                .expect("drop an index table");
        }
    }
    db.connection()
        .execute_batch("PRAGMA user_version = 1;")
        .expect("set version 1");
}

#[test]
fn a_version_one_database_is_rebuilt_with_or_without_the_index_tables() {
    for drop_index_tables in [true, false] {
        let dir = tempfile::tempdir().expect("tempdir");
        let db_path = dir.path().join("cache.sqlite");
        version_one_database(&db_path, drop_index_tables);
        let (db, state) = VaultDb::open(&db_path).expect("reopen");
        assert_eq!(
            state,
            OpenState::Recreated {
                previous_version: 1
            },
            "index tables dropped: {drop_index_tables}"
        );
        assert_eq!(db.schema_version().expect("version"), SCHEMA_VERSION);
        assert!(db.all_file_metas().expect("metas").is_empty());
        assert!(
            db.list_file_versions("Notes/A.md")
                .expect("versions")
                .is_empty()
        );
        for table in INDEX_TABLES {
            let rows: i64 = db
                .connection()
                .query_row(&format!("SELECT COUNT(*) FROM {table}"), [], |r| r.get(0))
                .expect("an index table exists");
            assert_eq!(rows, 0, "{table}");
        }
    }
}

#[test]
fn corrupt_db_returns_corrupt_error_and_recreate_recovers() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("corrupt.sqlite");
    fs::write(&db_path, b"this is definitely not a sqlite database").expect("write garbage");

    let err = VaultDb::open(&db_path).err().expect("must fail as corrupt");
    assert!(matches!(err, DbError::Corrupt { .. }));

    let (mut db, state) = VaultDb::open_or_recreate(&db_path, &mut true).expect("open_or_recreate");
    assert_eq!(
        state,
        OpenState::Recreated {
            previous_version: 0
        }
    );
    db.upsert_file(&minimal_file("Note.md", "hello"))
        .expect("insert");
    drop(db);

    let mut bytes = fs::read(&db_path).expect("read db");
    for b in bytes.iter_mut().take(100) {
        *b = 0xFF;
    }
    fs::write(&db_path, &bytes).expect("corrupt header");

    let err2 = VaultDb::open(&db_path).err().expect("corrupt header");
    assert!(matches!(err2, DbError::Corrupt { .. }));

    let (db2, state2) = VaultDb::recreate(&db_path).expect("recreate");
    assert_eq!(state2, OpenState::Fresh);
    assert!(db2.all_file_metas().expect("empty").is_empty());
    db2.check_integrity().expect("integrity ok");
}

#[test]
fn check_integrity_detects_corrupted_data_page() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("page_corrupt.sqlite");

    {
        let (mut db, _) = VaultDb::open(&db_path).expect("open");
        for i in 0..40usize {
            let body = format!("payload {i} {}", "x".repeat(400));
            db.upsert_file(&minimal_file(&format!("Note_{i:02}.md"), &body))
                .expect("upsert");
        }
        db.connection()
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
            .expect("checkpoint");
    }

    let mut bytes = fs::read(&db_path).expect("read db");
    let len = bytes.len();
    assert!(len >= 8192);
    for b in &mut bytes[(len - 4096)..len] {
        *b ^= 0xA5;
    }
    fs::write(&db_path, &bytes).expect("write corrupted page");

    let (db, state) = VaultDb::open(&db_path).expect("header still valid");
    assert_eq!(state, OpenState::Ready);
    let err = db.check_integrity().expect_err("must detect corruption");
    assert!(
        matches!(
            err,
            DbError::Corrupt { .. } | DbError::IntegrityFailed { .. }
        ),
        "expected Corrupt or IntegrityFailed, got {err:?}"
    );
    assert!(err.is_damage());
}

#[test]
fn upsert_file_inserts_and_replaces_atomically_preserving_file_id() {
    let (mut db, state) = VaultDb::open_in_memory().expect("in-memory");
    assert_eq!(state, OpenState::Fresh);

    let mut rec = minimal_file("Projects/Roadmap.md", "Ship Anthology v1 with fast search");
    rec.bom_len = 3;
    rec.inode = u64::MAX - 7;
    rec.aliases = vec!["Q4 Plan".to_owned(), "Anthology Roadmap".to_owned()];
    rec.links = vec![LinkRecord {
        target_raw: "../Inbox.md".to_owned(),
        target_folded: path_key("Inbox.md", false),
        label: "Inbox".to_owned(),
        byte_start: 10,
        byte_end: 25,
    }];
    rec.tags = vec![
        TagRecord {
            tag: "planning".to_owned(),
            source: TagSource::Frontmatter,
            byte_start: None,
            byte_end: None,
        },
        TagRecord {
            tag: "urgent".to_owned(),
            source: TagSource::Inline,
            byte_start: Some(40),
            byte_end: Some(47),
        },
    ];
    rec.tasks = vec![
        TaskRecord {
            byte_offset: 50,
            line_hash: line_hash_of("- [ ] Build SQLite schema"),
            status: TaskState::Open,
            text: "Build SQLite schema".to_owned(),
            parent_heading: Some("M1".to_owned()),
            dates: TaskDates {
                sched: Some(date(2026, 12, 5)),
                due: Some(date(2026, 12, 10)),
            },
            repeat: Some(RepeatRule::Every(Interval {
                count: NonZeroU32::new(2).expect("2"),
                unit: Unit::Week,
            })),
            priority: Some(Priority::High),
            flagged: true,
            inline_tags: vec!["db".to_owned(), "m1".to_owned()],
        },
        TaskRecord {
            byte_offset: 120,
            line_hash: line_hash_of("- [x] Finish M0"),
            status: TaskState::Done,
            text: "Finish M0".to_owned(),
            parent_heading: None,
            dates: TaskDates::default(),
            repeat: None,
            priority: None,
            flagged: false,
            inline_tags: Vec::new(),
        },
        TaskRecord {
            byte_offset: 160,
            line_hash: line_hash_of("- [-] Drop legacy"),
            status: TaskState::Cancelled,
            text: "Drop legacy".to_owned(),
            parent_heading: Some("Cut".to_owned()),
            dates: TaskDates {
                sched: None,
                due: Some(date(2026, 12, 1)),
            },
            repeat: Some(RepeatRule::After(Interval {
                count: NonZeroU32::new(1).expect("1"),
                unit: Unit::Month,
            })),
            priority: Some(Priority::Low),
            flagged: false,
            inline_tags: Vec::new(),
        },
    ];

    let id1 = db.upsert_file(&rec).expect("first upsert");
    let meta = db
        .file_by_path("Projects/Roadmap.md")
        .expect("lookup")
        .expect("present");
    assert_eq!(meta.id, id1);
    assert_eq!(meta.bom_len, 3);
    assert_eq!(meta.inode, u64::MAX - 7);
    assert!(!meta.stale);

    assert_eq!(db.aliases_for(id1).expect("aliases"), rec.aliases);
    assert_eq!(db.tags_for(id1).expect("tags"), rec.tags);
    assert_eq!(db.outbound_links(id1).expect("links").len(), 1);
    assert_eq!(db.tasks_for_file(id1).expect("all tasks").len(), 3);

    let open = db.load_open_tasks().expect("open tasks");
    assert_eq!(open.len(), 1);
    assert_eq!(open[0].file_id, id1);
    assert_eq!(open[0].path, "Projects/Roadmap.md");
    assert_eq!(open[0].byte_offset, 50);
    assert_eq!(open[0].text, "Build SQLite schema");
    assert_eq!(open[0].parent_heading.as_deref(), Some("M1"));
    assert_eq!(open[0].dates.sched, Some(date(2026, 12, 5)));
    assert_eq!(open[0].dates.due, Some(date(2026, 12, 10)));
    assert_eq!(open[0].repeat, rec.tasks[0].repeat);
    assert_eq!(open[0].priority, Some(Priority::High));
    assert!(open[0].flagged);
    assert_eq!(open[0].inline_tags, vec!["db", "m1"]);

    let mut replacement = minimal_file("Projects/Roadmap.md", "Updated minimalist note");
    replacement.aliases = vec!["New Alias".to_owned()];
    replacement.tags = vec![TagRecord {
        tag: "fresh".to_owned(),
        source: TagSource::Frontmatter,
        byte_start: None,
        byte_end: None,
    }];
    replacement.tasks = vec![TaskRecord {
        byte_offset: 12,
        line_hash: line_hash_of("- [ ] New task"),
        status: TaskState::Open,
        text: "New task".to_owned(),
        parent_heading: None,
        dates: TaskDates::default(),
        repeat: None,
        priority: Some(Priority::Med),
        flagged: false,
        inline_tags: Vec::new(),
    }];

    let id2 = db.upsert_file(&replacement).expect("second upsert");
    assert_eq!(id2, id1);
    assert_eq!(db.aliases_for(id2).expect("aliases"), vec!["New Alias"]);
    assert_eq!(db.tags_for(id2).expect("tags"), replacement.tags);
    assert!(db.outbound_links(id2).expect("links").is_empty());

    let open_after = db.load_open_tasks().expect("open after replace");
    assert_eq!(open_after.len(), 1);
    assert_eq!(open_after[0].text, "New task");
    assert_eq!(open_after[0].priority, Some(Priority::Med));
    assert!(open_after[0].inline_tags.is_empty());

    assert!(
        db.search_fts("Anthology", 10)
            .expect("old term gone")
            .is_empty()
    );
    let hits = db.search_fts("minimalist", 10).expect("new term found");
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].file_id, id1);
    assert_eq!(hits[0].path, "Projects/Roadmap.md");
}

#[test]
fn empty_spans_of_links_and_tags_are_read_back_as_written() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");
    let mut file = minimal_file("Note.md", "body");
    for at in [0, 4] {
        file.links.push(LinkRecord {
            target_raw: "Note".to_owned(),
            target_folded: file.folded_path.clone(),
            label: String::new(),
            byte_start: at,
            byte_end: at,
        });
        file.tags.push(TagRecord {
            tag: "work".to_owned(),
            source: TagSource::Inline,
            byte_start: Some(at),
            byte_end: Some(at),
        });
    }
    let id = db.upsert_file(&file).expect("upsert");

    let written = [(0, 0), (4, 4)];
    let outbound = db.outbound_links(id).expect("outbound");
    assert!(
        outbound
            .iter()
            .map(|l| (l.byte_start, l.byte_end))
            .eq(written)
    );
    for backlinks in [
        db.backlinks_for(&file.folded_path),
        db.backlinks_for_file_id(id),
    ] {
        let backlinks = backlinks.expect("backlinks");
        assert!(
            backlinks
                .iter()
                .map(|l| (l.byte_start, l.byte_end))
                .eq(written)
        );
    }
    assert_eq!(db.tags_for(id).expect("tags"), file.tags);
}

#[test]
fn delete_file_cascades_all_children_and_clears_fts() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");

    let mut rec = minimal_file("Daily/2026-12-05.md", "quantum entanglement notes");
    rec.aliases = vec!["Today".to_owned()];
    rec.links = vec![LinkRecord {
        target_raw: "../Physics.md".to_owned(),
        target_folded: path_key("Physics.md", false),
        label: "Physics".to_owned(),
        byte_start: 0,
        byte_end: 15,
    }];
    rec.tags = vec![TagRecord {
        tag: "science".to_owned(),
        source: TagSource::Inline,
        byte_start: Some(5),
        byte_end: Some(13),
    }];
    rec.tasks = vec![TaskRecord {
        byte_offset: 20,
        line_hash: line_hash_of("- [ ] Review paper"),
        status: TaskState::Open,
        text: "Review paper".to_owned(),
        parent_heading: None,
        dates: TaskDates::default(),
        repeat: None,
        priority: None,
        flagged: false,
        inline_tags: vec!["reading".to_owned()],
    }];

    db.upsert_file(&rec).expect("insert");
    assert_eq!(db.search_fts("quantum", 10).expect("fts").len(), 1);
    assert!(db.delete_file("Daily/2026-12-05.md").expect("delete"));
    assert!(!db.delete_file("Daily/2026-12-05.md").expect("delete again"));

    let conn = db.connection();
    for table in ["files", "aliases", "links", "tags", "tasks", "fts_notes"] {
        let count: i64 = conn
            .query_row(&format!("SELECT COUNT(*) FROM {table}"), [], |r| r.get(0))
            .expect("count");
        assert_eq!(count, 0, "table {table} should be empty");
    }
}

#[test]
fn set_file_stale_preserves_rows_and_toggles_flag() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");

    let mut rec = minimal_file("Cloud/Evicted.md", "dataless content");
    rec.aliases = vec!["Evicted".to_owned()];
    rec.tasks = vec![TaskRecord {
        byte_offset: 0,
        line_hash: line_hash_of("- [ ] Still tracked"),
        status: TaskState::Open,
        text: "Still tracked".to_owned(),
        parent_heading: None,
        dates: TaskDates::default(),
        repeat: None,
        priority: None,
        flagged: false,
        inline_tags: Vec::new(),
    }];
    let id = db.upsert_file(&rec).expect("insert");

    assert!(!db.set_file_stale("Missing.md", true).expect("missing"));
    assert!(
        db.set_file_stale("Cloud/Evicted.md", true)
            .expect("mark stale")
    );
    assert!(
        db.file_by_path("Cloud/Evicted.md")
            .expect("meta")
            .expect("present")
            .stale
    );
    assert_eq!(db.load_open_tasks().expect("tasks preserved").len(), 1);
    assert_eq!(
        db.aliases_for(id).expect("aliases preserved"),
        vec!["Evicted"]
    );
    assert_eq!(
        db.search_fts("dataless", 5).expect("fts preserved").len(),
        1
    );

    assert!(
        db.set_file_stale("Cloud/Evicted.md", false)
            .expect("clear stale")
    );
    assert!(
        !db.file_by_path("Cloud/Evicted.md")
            .expect("meta")
            .expect("present")
            .stale
    );
}

#[test]
fn links_resolve_forward_backward_self_and_clear_on_target_delete() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");

    let mut a = minimal_file("A.md", "links to B");
    a.links = vec![LinkRecord {
        target_raw: "B.md".to_owned(),
        target_folded: path_key("B.md", false),
        label: "See B".to_owned(),
        byte_start: 0,
        byte_end: 14,
    }];
    let id_a = db.upsert_file(&a).expect("insert A");

    let out_a = db.outbound_links(id_a).expect("outbound A");
    assert_eq!(out_a.len(), 1);
    assert_eq!(out_a[0].target_file_id, None);
    let back_b_before = db
        .backlinks_for(&path_key("B.md", false))
        .expect("backlinks");
    assert_eq!(back_b_before.len(), 1);
    assert_eq!(back_b_before[0].source_path, "A.md");
    assert_eq!(back_b_before[0].target_file_id, None);

    let mut b = minimal_file("B.md", "self link");
    b.links = vec![LinkRecord {
        target_raw: "B.md".to_owned(),
        target_folded: path_key("B.md", false),
        label: "Self".to_owned(),
        byte_start: 5,
        byte_end: 18,
    }];
    let id_b = db.upsert_file(&b).expect("insert B");

    assert_eq!(
        db.outbound_links(id_a).expect("outbound A")[0].target_file_id,
        Some(id_b)
    );
    assert_eq!(
        db.outbound_links(id_b).expect("outbound B")[0].target_file_id,
        Some(id_b)
    );
    let by_id = db.backlinks_for_file_id(id_b).expect("backlinks by id");
    assert_eq!(by_id.len(), 2);
    assert_eq!(by_id[0].source_path, "A.md");
    assert_eq!(by_id[1].source_path, "B.md");

    b.body = "updated B".to_owned();
    let id_b_updated = db.upsert_file(&b).expect("re-upsert B");
    assert_eq!(id_b_updated, id_b);
    assert_eq!(
        db.outbound_links(id_a).expect("still linked")[0].target_file_id,
        Some(id_b)
    );

    b.folded_path = path_key("B-other.md", false);
    db.upsert_file(&b).expect("change B folded_path");
    assert_eq!(
        db.outbound_links(id_a).expect("unlinked on folded change")[0].target_file_id,
        None
    );

    b.folded_path = path_key("B.md", false);
    db.upsert_file(&b).expect("restore B folded_path");
    assert_eq!(
        db.outbound_links(id_a).expect("relinked")[0].target_file_id,
        Some(id_b)
    );

    assert!(db.delete_file("B.md").expect("delete B"));
    let out_a_after_delete = db.outbound_links(id_a).expect("after B delete");
    assert_eq!(out_a_after_delete.len(), 1);
    assert_eq!(out_a_after_delete[0].target_file_id, None);
    assert!(db.backlinks_for_file_id(id_b).expect("none").is_empty());

    let id_b_recreated = db
        .upsert_file(&minimal_file("B.md", "back again"))
        .expect("re-insert B");
    assert_eq!(
        db.outbound_links(id_a).expect("relinked after recreate")[0].target_file_id,
        Some(id_b_recreated)
    );
}

#[test]
fn fts_matches_path_aliases_body_and_handles_special_queries() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");

    let mut note1 = minimal_file("Architecture/Compiler.md", "Incremental parsing engine");
    note1.aliases = vec!["AST Pipeline".to_owned()];
    let mut note2 = minimal_file("Journal/Notes.md", "Engine tuning and C++ interop");
    note2.aliases = vec!["Benchmarks".to_owned()];
    db.upsert_file(&note1).expect("n1");
    db.upsert_file(&note2).expect("n2");

    let by_path = db.search_fts("Compiler", 10).expect("path match");
    assert_eq!(by_path.len(), 1);
    assert_eq!(by_path[0].path, "Architecture/Compiler.md");

    let by_alias = db.search_fts("Pipeline", 10).expect("alias match");
    assert_eq!(by_alias.len(), 1);
    assert_eq!(by_alias[0].path, "Architecture/Compiler.md");

    let by_body = db.search_fts("Engine", 10).expect("body match");
    assert_eq!(by_body.len(), 2);

    let limited = db.search_fts("Engine", 1).expect("limit 1");
    assert_eq!(limited.len(), 1);
    assert!(db.search_fts("Engine", 0).expect("limit 0").is_empty());

    for tricky in [
        "",
        "   ",
        "\0",
        " \0\0 ",
        "Eng\0ine",
        "Engine\0",
        "C++",
        "foo-bar",
        "\"unclosed",
        "AND OR NOT",
        "a:b (c)",
        "***",
        "---",
    ] {
        let res = db.search_fts(tricky, 10);
        assert!(res.is_ok(), "query {tricky:?} failed: {res:?}");
    }
    assert_eq!(
        db.search_fts("Eng\0ine", 10)
            .expect("nul stripped matches")
            .len(),
        2
    );
    assert!(db.search_fts("\0", 10).expect("nul only empty").is_empty());
}

#[test]
fn file_versions_orders_newest_first_and_deduplicates() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");

    let entries = [
        FileVersion {
            path: "Note.md".to_owned(),
            commit_oid: "commit_b".to_owned(),
            blob_oid: "blob_2".to_owned(),
            timestamp: 200,
            restore_point: false,
        },
        FileVersion {
            path: "Note.md".to_owned(),
            commit_oid: "commit_a".to_owned(),
            blob_oid: "blob_1".to_owned(),
            timestamp: 200,
            restore_point: false,
        },
        FileVersion {
            path: "Note.md".to_owned(),
            commit_oid: "commit_c".to_owned(),
            blob_oid: "blob_3".to_owned(),
            timestamp: 300,
            restore_point: false,
        },
        FileVersion {
            path: "Note.md".to_owned(),
            commit_oid: "commit_old".to_owned(),
            blob_oid: "blob_0".to_owned(),
            timestamp: 100,
            restore_point: false,
        },
        FileVersion {
            path: "Other.md".to_owned(),
            commit_oid: "commit_x".to_owned(),
            blob_oid: "blob_x".to_owned(),
            timestamp: 999,
            restore_point: false,
        },
    ];
    for entry in &entries {
        db.record_file_version(entry).expect("record");
    }

    let list = db.list_file_versions("Note.md").expect("list");
    let commits: Vec<&str> = list.iter().map(|v| v.commit_oid.as_str()).collect();
    assert_eq!(
        commits,
        vec!["commit_c", "commit_a", "commit_b", "commit_old"]
    );

    db.record_file_version(&FileVersion {
        path: "Note.md".to_owned(),
        commit_oid: "commit_old".to_owned(),
        blob_oid: "blob_0_updated".to_owned(),
        timestamp: 400,
        restore_point: false,
    })
    .expect("dedup update");

    let list_after = db.list_file_versions("Note.md").expect("list after");
    assert_eq!(list_after.len(), 4);
    assert_eq!(list_after[0].commit_oid, "commit_old");
    assert_eq!(list_after[0].blob_oid, "blob_0_updated");
    assert_eq!(list_after[0].timestamp, 400);
}

#[test]
fn schema_constraints_and_input_validation_reject_invalid_data() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");

    let mut bad_bom = minimal_file("BadBom.md", "x");
    bad_bom.bom_len = 2;
    assert!(matches!(
        db.upsert_file(&bad_bom),
        Err(DbError::InvalidInput { .. })
    ));

    let mut bad_link = minimal_file("BadLink.md", "x");
    bad_link.links.push(LinkRecord {
        target_raw: "A.md".to_owned(),
        target_folded: "a.md".to_owned(),
        label: "A".to_owned(),
        byte_start: 10,
        byte_end: 5,
    });
    assert!(matches!(
        db.upsert_file(&bad_link),
        Err(DbError::InvalidInput { .. })
    ));

    let mut bad_tag_range = minimal_file("BadTag1.md", "x");
    bad_tag_range.tags.push(TagRecord {
        tag: "t".to_owned(),
        source: TagSource::Inline,
        byte_start: Some(10),
        byte_end: Some(5),
    });
    assert!(matches!(
        db.upsert_file(&bad_tag_range),
        Err(DbError::InvalidInput { .. })
    ));

    let mut bad_tag_end = minimal_file("BadTag2.md", "x");
    bad_tag_end.tags.push(TagRecord {
        tag: "t".to_owned(),
        source: TagSource::Frontmatter,
        byte_start: None,
        byte_end: Some(5),
    });
    assert!(matches!(
        db.upsert_file(&bad_tag_end),
        Err(DbError::InvalidInput { .. })
    ));

    let mut bad_tag_start = minimal_file("BadTag3.md", "x");
    bad_tag_start.tags.push(TagRecord {
        tag: "t".to_owned(),
        source: TagSource::Inline,
        byte_start: Some(5),
        byte_end: None,
    });
    assert!(matches!(
        db.upsert_file(&bad_tag_start),
        Err(DbError::InvalidInput { .. })
    ));

    assert!(db.all_file_metas().expect("no partial writes").is_empty());

    let mut zero_len_ranges = minimal_file("ZeroLen.md", "ok");
    zero_len_ranges.links.push(LinkRecord {
        target_raw: "A.md".to_owned(),
        target_folded: "a.md".to_owned(),
        label: String::new(),
        byte_start: 5,
        byte_end: 5,
    });
    zero_len_ranges.tags.push(TagRecord {
        tag: "t".to_owned(),
        source: TagSource::Inline,
        byte_start: Some(5),
        byte_end: Some(5),
    });
    db.upsert_file(&zero_len_ranges)
        .expect("zero-length spans are valid");

    let id = db
        .upsert_file(&minimal_file("Valid.md", "ok"))
        .expect("insert valid");
    let conn = db.connection();

    let bad_sqls = [
        "INSERT INTO files (path, folded_path, disk_hash, mtime_ns, ctime_ns, size, inode, bom_len, stale, indexed_at) VALUES ('x', 'x', zeroblob(32), 0, 0, 0, 0, 1, 0, 0)",
        "INSERT INTO files (path, folded_path, disk_hash, mtime_ns, ctime_ns, size, inode, bom_len, stale, indexed_at) VALUES ('x', 'x', zeroblob(16), 0, 0, 0, 0, 0, 0, 0)",
        "INSERT INTO files (path, folded_path, disk_hash, mtime_ns, ctime_ns, size, inode, bom_len, stale, indexed_at) VALUES ('x', 'x', zeroblob(32), 0, 0, -1, 0, 0, 0, 0)",
        "INSERT INTO files (path, folded_path, disk_hash, mtime_ns, ctime_ns, size, inode, bom_len, stale, indexed_at) VALUES ('x', 'x', zeroblob(32), 0, 0, 0, 0, 0, 2, 0)",
        "INSERT INTO aliases (file_id, alias) VALUES (999999, 'orphan')",
    ];
    for sql in bad_sqls {
        assert!(conn.execute(sql, []).is_err(), "SQL should fail: {sql}");
    }

    let bad_child_sqls = [
        format!(
            "INSERT INTO tags (file_id, tag, source, byte_start, byte_end) VALUES ({id}, 'x', 'body', NULL, NULL)"
        ),
        format!(
            "INSERT INTO tags (file_id, tag, source, byte_start, byte_end) VALUES ({id}, 'x', 'inline', 5, 2)"
        ),
        format!(
            "INSERT INTO tags (file_id, tag, source, byte_start, byte_end) VALUES ({id}, 'x', 'frontmatter', NULL, 2)"
        ),
        format!(
            "INSERT INTO tags (file_id, tag, source, byte_start, byte_end) VALUES ({id}, 'x', 'inline', 2, NULL)"
        ),
        format!(
            "INSERT INTO links (source_file_id, target_raw, target_folded, target_file_id, label, byte_start, byte_end) VALUES ({id}, 'a', 'a', NULL, 'a', 8, 4)"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'bogus', 't', 2, 0, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, repeat_kind, repeat_unit, repeat_count, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'open', 't', 'monthly', 'd', 1, 2, 0, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, repeat_kind, repeat_unit, repeat_count, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'open', 't', 'every', 'h', 1, 2, 0, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, repeat_kind, repeat_unit, repeat_count, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'open', 't', 'every', 'd', 0, 2, 0, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, repeat_kind, repeat_unit, repeat_count, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'open', 't', 'every', NULL, NULL, 2, 0, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'open', 't', 4, 0, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, priority, flagged, inline_tags) VALUES ({id}, 0, zeroblob(32), 'open', 't', 2, 2, '[]')"
        ),
        format!(
            "INSERT INTO tasks (file_id, byte_offset, line_hash, status, text, priority, flagged, inline_tags) VALUES ({id}, -1, zeroblob(32), 'open', 't', 2, 0, '[]')"
        ),
    ];
    for sql in bad_child_sqls {
        assert!(conn.execute(&sql, []).is_err(), "SQL should fail: {sql}");
    }
}

#[test]
fn load_open_tasks_scale_smoke_test() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("scale.sqlite");

    {
        let (mut db, _) = VaultDb::open(&db_path).expect("open");
        let sched = Some(date(2026, 12, 5));
        let due = Some(date(2026, 12, 12));
        for f_idx in 0..500usize {
            let path = format!("Folder{}/Note_{f_idx:04}.md", f_idx % 20);
            let mut rec = minimal_file(&path, "body text for scale smoke test");
            rec.inode = f_idx as u64 + 1;
            for t_idx in 0..20usize {
                let status = if t_idx < 16 {
                    TaskState::Open
                } else if t_idx < 18 {
                    TaskState::Done
                } else {
                    TaskState::Cancelled
                };
                rec.tasks.push(TaskRecord {
                    byte_offset: t_idx * 40,
                    line_hash: line_hash_of(&format!("{f_idx}:{t_idx}")),
                    status,
                    text: format!("Task {t_idx} in note {f_idx}"),
                    parent_heading: Some("Tasks".to_owned()),
                    dates: TaskDates { sched, due },
                    repeat: None,
                    priority: Some(Priority::Med),
                    flagged: false,
                    inline_tags: if t_idx % 4 == 0 {
                        vec!["work".to_owned()]
                    } else {
                        Vec::new()
                    },
                });
            }
            db.upsert_file(&rec).expect("upsert");
        }
    }

    let (db, state) = VaultDb::open(&db_path).expect("reopen");
    assert_eq!(state, OpenState::Ready);
    let started = Instant::now();
    let open = db.load_open_tasks().expect("load open tasks");
    let elapsed = started.elapsed();
    assert_eq!(open.len(), 8_000);
    assert!(
        elapsed.as_millis() < 2_000,
        "load_open_tasks took {elapsed:?} for 8,000 open tasks"
    );
}

#[derive(Debug, Clone)]
enum Op {
    Upsert {
        path_idx: usize,
        body_token: u8,
        bom3: bool,
        stale: bool,
        aliases: Vec<u8>,
        link_targets: Vec<usize>,
        tags: Vec<(u8, bool)>,
        tasks: Vec<(usize, u8, u8)>,
    },
    Delete {
        path_idx: usize,
    },
    SetStale {
        path_idx: usize,
        stale: bool,
    },
}

fn op_strategy() -> impl Strategy<Value = Op> {
    prop_oneof![
        (
            0usize..6,
            0u8..16,
            any::<bool>(),
            any::<bool>(),
            prop::collection::vec(0u8..8, 0..3),
            prop::collection::vec(0usize..6, 0..3),
            prop::collection::vec((0u8..8, any::<bool>()), 0..3),
            prop::collection::vec((0usize..500, 0u8..3, 0u8..4), 0..4),
        )
            .prop_map(
                |(path_idx, body_token, bom3, stale, aliases, link_targets, tags, tasks)| {
                    Op::Upsert {
                        path_idx,
                        body_token,
                        bom3,
                        stale,
                        aliases,
                        link_targets,
                        tags,
                        tasks,
                    }
                }
            ),
        (0usize..6).prop_map(|path_idx| Op::Delete { path_idx }),
        (0usize..6, any::<bool>()).prop_map(|(path_idx, stale)| Op::SetStale { path_idx, stale }),
    ]
}

fn path_for(idx: usize) -> String {
    format!("Dir/Note_{idx}.md")
}

fn state_for(code: u8) -> TaskState {
    match code {
        0 => TaskState::Open,
        1 => TaskState::Done,
        _ => TaskState::Cancelled,
    }
}

fn priority_for(code: u8) -> Option<Priority> {
    match code {
        0 => Some(Priority::High),
        1 => Some(Priority::Med),
        2 => None,
        _ => Some(Priority::Low),
    }
}

proptest! {
    #![proptest_config(test_knobs::cases_replaying_failures(48))]

    #[test]
    fn proptest_arbitrary_file_operations_match_reference_model(
        ops in prop::collection::vec(op_strategy(), 1..30)
    ) {
        let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");
        let mut model: BTreeMap<String, FileRecord> = BTreeMap::new();

        for (step, op) in ops.into_iter().enumerate() {
            match op {
                Op::Upsert {
                    path_idx,
                    body_token,
                    bom3,
                    stale,
                    aliases,
                    link_targets,
                    tags,
                    tasks,
                } => {
                    let path = path_for(path_idx);
                    let body = format!("tok{body_token} step{step}");
                    let mut rec = minimal_file(&path, &body);
                    rec.bom_len = if bom3 { 3 } else { 0 };
                    rec.stale = stale;
                    rec.indexed_at = step as i64;
                    rec.aliases = aliases.into_iter().map(|a| format!("alias{a}")).collect();
                    rec.links = link_targets
                        .into_iter()
                        .enumerate()
                        .map(|(i, target_idx)| {
                            let target_raw = path_for(target_idx);
                            let target_folded = path_key(&target_raw, false);
                            LinkRecord {
                                target_raw,
                                target_folded,
                                label: format!("L{i}"),
                                byte_start: i * 10,
                                byte_end: i * 10 + 5,
                            }
                        })
                        .collect();
                    rec.tags = tags
                        .into_iter()
                        .enumerate()
                        .map(|(i, (t, inline))| TagRecord {
                            tag: format!("tag{t}"),
                            source: if inline {
                                TagSource::Inline
                            } else {
                                TagSource::Frontmatter
                            },
                            byte_start: if inline { Some(i * 4) } else { None },
                            byte_end: if inline { Some(i * 4 + 3) } else { None },
                        })
                        .collect();
                    rec.tasks = tasks
                        .into_iter()
                        .enumerate()
                        .map(|(i, (offset, st, pr))| TaskRecord {
                            byte_offset: offset + i,
                            line_hash: line_hash_of(&format!("{step}:{i}:{offset}")),
                            status: state_for(st),
                            text: format!("Task {step}-{i}"),
                            parent_heading: None,
                            dates: TaskDates::default(),
                            repeat: None,
                            priority: priority_for(pr),
                            flagged: i % 2 == 1,
                            inline_tags: Vec::new(),
                        })
                        .collect();
                    db.upsert_file(&rec).expect("upsert");
                    model.insert(path, rec);
                }
                Op::Delete { path_idx } => {
                    let path = path_for(path_idx);
                    let expected = model.remove(&path).is_some();
                    let actual = db.delete_file(&path).expect("delete");
                    prop_assert_eq!(actual, expected);
                }
                Op::SetStale { path_idx, stale } => {
                    let path = path_for(path_idx);
                    let expected = if let Some(entry) = model.get_mut(&path) {
                        entry.stale = stale;
                        true
                    } else {
                        false
                    };
                    let actual = db.set_file_stale(&path, stale).expect("set_stale");
                    prop_assert_eq!(actual, expected);
                }
            }

            let metas = db.all_file_metas().expect("all_file_metas");
            prop_assert_eq!(metas.len(), model.len());
            for meta in &metas {
                let expected = model.get(&meta.path).expect("model contains path");
                prop_assert_eq!(meta.disk_hash, expected.disk_hash);
                prop_assert_eq!(meta.bom_len, expected.bom_len);
                prop_assert_eq!(meta.stale, expected.stale);
                prop_assert_eq!(meta.indexed_at, expected.indexed_at);
                prop_assert_eq!(db.aliases_for(meta.id).expect("aliases"), expected.aliases.clone());
                prop_assert_eq!(db.tags_for(meta.id).expect("tags"), expected.tags.clone());
            }

            let mut expected_open: BTreeSet<(String, usize, String)> = BTreeSet::new();
            for rec in model.values() {
                for task in &rec.tasks {
                    if task.status == TaskState::Open {
                        expected_open.insert((rec.path.clone(), task.byte_offset, task.text.clone()));
                    }
                }
            }
            let actual_open: BTreeSet<(String, usize, String)> = db
                .load_open_tasks()
                .expect("load_open_tasks")
                .into_iter()
                .map(|t| (t.path, t.byte_offset, t.text))
                .collect();
            prop_assert_eq!(actual_open, expected_open);

            let live_folded: BTreeSet<String> =
                model.values().map(|r| r.folded_path.clone()).collect();
            for target_idx in 0..6usize {
                let target_folded = path_key(&path_for(target_idx), false);
                let backlinks = db.backlinks_for(&target_folded).expect("backlinks");
                let expected_count: usize = model
                    .values()
                    .flat_map(|r| r.links.iter())
                    .filter(|l| l.target_folded == target_folded)
                    .count();
                prop_assert_eq!(backlinks.len(), expected_count);
                let target_exists = live_folded.contains(&target_folded);
                for bl in backlinks {
                    prop_assert_eq!(bl.target_file_id.is_some(), target_exists);
                }
            }
        }

        for hits in (0..16u8).map(|t| db.search_fts(&format!("tok{t}"), 20).expect("fts")) {
            for hit in hits {
                prop_assert!(model.contains_key(&hit.path));
            }
        }

        db.check_integrity().expect("integrity ok");
    }
}

const NOTES: usize = 12;

fn closed_database() -> &'static [u8] {
    static BYTES: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
    BYTES.get_or_init(|| {
        let dir = tempfile::tempdir().expect("tempdir");
        let db_path = dir.path().join("whole.sqlite");
        let (mut db, _) = VaultDb::open(&db_path).expect("open");
        for i in 0..NOTES {
            let body = format!("payload {i} {}", "x".repeat(400));
            db.upsert_file(&minimal_file(&format!("Note_{i:02}.md"), &body))
                .expect("upsert");
        }
        db.connection()
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
            .expect("checkpoint");
        drop(db);
        fs::read(&db_path).expect("read db")
    })
}

const WORDS: &[&str] = &["alpha", "beta", "gamma", "and", "or", "not", "near"];

#[derive(Debug, Clone)]
struct Term {
    word: usize,
    nul_at: Vec<prop::sample::Index>,
    open: &'static str,
    close: &'static str,
    gap: &'static str,
}

impl Term {
    fn typed(&self) -> String {
        let mut typed = format!("{}{}{}", self.open, WORDS[self.word], self.close);
        for at in &self.nul_at {
            typed.insert(at.index(typed.len() + 1), '\0');
        }
        typed + self.gap
    }
}

fn term_strategy() -> impl Strategy<Value = Term> {
    (
        0..WORDS.len(),
        prop::collection::vec(any::<prop::sample::Index>(), 0..3),
        prop::sample::select(&["", "", "\"", "(", "-", "^"][..]),
        prop::sample::select(&["", "", "\"", ")", "*", ":"][..]),
        prop::sample::select(&[" ", "\t\n", " \0 ", " \0\0\u{3000}"][..]),
    )
        .prop_map(|(word, nul_at, open, close, gap)| Term {
            word,
            nul_at,
            open,
            close,
            gap,
        })
}

fn assert_opened_as_its_version_says(version: i32) {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("index.sqlite");
    fs::write(&db_path, closed_database()).expect("write db");
    rusqlite::Connection::open(&db_path)
        .and_then(|conn| conn.execute_batch(&format!("PRAGMA user_version = {version};")))
        .expect("any i32 is a valid user_version");

    let (db, state) = VaultDb::open(&db_path).expect("a whole database opens");
    let (expected, files) = if version == SCHEMA_VERSION {
        (OpenState::Ready, NOTES)
    } else {
        (
            OpenState::Recreated {
                previous_version: version,
            },
            0,
        )
    };
    assert_eq!(state, expected, "version {version}");
    assert_eq!(
        db.schema_version().expect("version"),
        SCHEMA_VERSION,
        "version {version}"
    );
    assert_eq!(
        db.all_file_metas().expect("metas").len(),
        files,
        "version {version}"
    );
}

#[test]
fn every_version_near_zero_and_near_the_schema_version_opens_as_it_says() {
    let near = (-2..=0).chain(SCHEMA_VERSION - 2..=SCHEMA_VERSION + 2);
    let versions: BTreeSet<i32> = near.chain([i32::MIN, i32::MAX]).collect();
    for version in versions {
        assert_opened_as_its_version_says(version);
    }
}

proptest! {
    #![proptest_config(test_knobs::cases(96))]

    #[test]
    fn a_database_of_any_other_version_is_rebuilt_and_reported_with_that_version(
        version in prop_oneof![any::<i32>(), -2i32..=0, SCHEMA_VERSION - 2..=SCHEMA_VERSION + 2],
    ) {
        assert_opened_as_its_version_says(version);
    }

    #[test]
    fn a_search_finds_the_notes_with_every_word_whatever_else_was_typed(
        notes in prop::collection::vec(prop::collection::vec(0..WORDS.len(), 0..5), 1..5),
        terms in prop::collection::vec(term_strategy(), 0..4),
    ) {
        let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");
        for (i, words) in notes.iter().enumerate() {
            let body: Vec<&str> = words.iter().map(|&word| WORDS[word]).collect();
            db.upsert_file(&minimal_file(&format!("n{i}.md"), &body.join(" "))).expect("upsert");
        }
        let query: String = terms.iter().map(Term::typed).collect();
        let found: BTreeSet<String> = db
            .search_fts(&query, 10)
            .map_err(|error| TestCaseError::fail(format!("{query:?}: {error:?}")))?
            .into_iter()
            .map(|hit| hit.path)
            .collect();
        let expected: BTreeSet<String> = notes
            .iter()
            .enumerate()
            .filter(|(_, words)| !terms.is_empty() && terms.iter().all(|term| words.contains(&term.word)))
            .map(|(i, _)| format!("n{i}.md"))
            .collect();
        prop_assert_eq!(found, expected, "{:?}", query);
    }
}

#[test]
fn a_tag_is_stored_exactly_when_it_has_no_span_or_a_whole_one_in_order() {
    let offsets = [None, Some(0), Some(1), Some(2), Some(3), Some(4)];
    let spans: Vec<(Option<usize>, Option<usize>)> = offsets
        .iter()
        .flat_map(|start| offsets.map(|end| (*start, end)))
        .collect();
    let whole = |&(start, end): &(Option<usize>, Option<usize>)| match (start, end) {
        (None, None) => true,
        (Some(start), Some(end)) => start <= end,
        _ => false,
    };
    let one = spans.iter().map(|span| vec![*span]);
    let two = spans
        .iter()
        .flat_map(|first| spans.iter().map(|second| vec![*first, *second]));
    let lists: Vec<_> = one.chain(two).collect();

    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");
    let earlier = minimal_file("a.md", "earlier");
    let id = db.upsert_file(&earlier).expect("a plain file");
    for (source, name) in [
        (TagSource::Inline, "inline"),
        (TagSource::Frontmatter, "frontmatter"),
    ] {
        for (start, end) in &spans {
            let to_i64 = |offset: &Option<usize>| offset.map(|offset| offset as i64);
            let inserted = db.connection().execute(
                "INSERT INTO tags (file_id, tag, source, byte_start, byte_end) VALUES (?1, 'raw', ?2, ?3, ?4)",
                rusqlite::params![id, name, to_i64(start), to_i64(end)],
            );
            assert_eq!(
                inserted.is_ok(),
                whole(&(*start, *end)),
                "{name} {start:?} to {end:?}: {inserted:?}"
            );
        }
        for list in &lists {
            let case = format!("{name} {list:?}");
            assert_eq!(db.upsert_file(&earlier).expect("a plain file"), id);
            let tags: Vec<TagRecord> = list
                .iter()
                .map(|&(byte_start, byte_end)| TagRecord {
                    tag: "t".to_owned(),
                    source,
                    byte_start,
                    byte_end,
                })
                .collect();
            let upserted = db.upsert_file(&FileRecord {
                tags: tags.clone(),
                ..minimal_file("a.md", "later")
            });
            let stored = db.file_by_path("a.md").expect("read").expect("still there");
            let found = db.tags_for(id).expect("tags");
            if list.iter().all(whole) {
                assert_eq!(upserted.expect(&case), id, "{case}");
                assert_eq!(found, tags, "{case}");
                assert_eq!(stored.disk_hash, hash_of("later"), "{case}");
            } else {
                let refused = matches!(upserted, Err(DbError::InvalidInput { .. }));
                assert!(refused, "{case}: {upserted:?}");
                assert_eq!(found, vec![], "{case}");
                assert_eq!(stored.disk_hash, hash_of("earlier"), "{case}");
            }
        }
    }
}

#[test]
fn file_versions_record_limit_count_and_replace() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");
    assert_eq!(db.count_file_versions().expect("empty count"), 0);

    let batch = vec![
        FileVersion {
            path: "notes/a.md".to_owned(),
            commit_oid: "commit1".to_owned(),
            blob_oid: "blob1".to_owned(),
            timestamp: 1_700_000_100,
            restore_point: false,
        },
        FileVersion {
            path: "notes/a.md".to_owned(),
            commit_oid: "commit2".to_owned(),
            blob_oid: "blob2".to_owned(),
            timestamp: 1_700_000_300,
            restore_point: false,
        },
        FileVersion {
            path: "notes/a.md".to_owned(),
            commit_oid: "commit3".to_owned(),
            blob_oid: "blob3".to_owned(),
            timestamp: 1_700_000_200,
            restore_point: false,
        },
        FileVersion {
            path: "notes/b.md".to_owned(),
            commit_oid: "commit2".to_owned(),
            blob_oid: "blob_b".to_owned(),
            timestamp: 1_700_000_300,
            restore_point: false,
        },
    ];
    db.record_commit_versions(&batch, Some("unseen"), "commit3")
        .expect("batch insert");
    assert_eq!(db.count_file_versions().expect("count"), 4);

    let all_a = db.list_file_versions("notes/a.md").expect("list a");
    assert_eq!(all_a.len(), 3);
    assert_eq!(all_a[0].commit_oid, "commit2");
    assert_eq!(all_a[1].commit_oid, "commit3");
    assert_eq!(all_a[2].commit_oid, "commit1");

    let limited = db
        .list_file_versions_limited("notes/a.md", 2)
        .expect("list limited");
    assert_eq!(limited.len(), 2);
    assert_eq!(limited[0].commit_oid, "commit2");
    assert_eq!(limited[1].commit_oid, "commit3");
    assert!(
        db.list_file_versions_limited("notes/a.md", 0)
            .expect("zero limit")
            .is_empty()
    );

    db.record_file_version(&FileVersion {
        path: "notes/a.md".to_owned(),
        commit_oid: "commit2".to_owned(),
        blob_oid: "blob2_updated".to_owned(),
        timestamp: 1_700_000_400,
        restore_point: true,
    })
    .expect("upsert");
    let updated = db.list_file_versions("notes/a.md").expect("after upsert");
    let marked: Vec<bool> = updated.iter().map(|v| v.restore_point).collect();
    assert_eq!(marked.iter().filter(|&&marked| marked).count(), 1);
    assert_eq!(updated.len(), 3);
    assert_eq!(updated[0].blob_oid, "blob2_updated");
    assert_eq!(updated[0].timestamp, 1_700_000_400);

    assert_eq!(db.indexed_version_tip().expect("no tip"), None);
    for (parent, commit, stored) in [
        (None, "first", "first"),
        (Some("first"), "second", "second"),
        (Some("first"), "branched", "second"),
        (None, "unrelated", "second"),
    ] {
        db.record_commit_versions(&[], parent, commit)
            .expect("record");
        let tip = db.indexed_version_tip().expect("tip");
        assert_eq!(tip.as_deref(), Some(stored), "{commit}");
    }

    db.replace_file_versions(&batch[..1], Some("rebuilt"))
        .expect("replace");
    assert_eq!(db.count_file_versions().expect("replaced"), 1);
    let tip = db.indexed_version_tip().expect("tip");
    assert_eq!(tip.as_deref(), Some("rebuilt"));

    db.replace_file_versions(&[], None).expect("clear");
    assert_eq!(db.count_file_versions().expect("after clear"), 0);
    assert_eq!(db.indexed_version_tip().expect("cleared tip"), None);
    assert!(
        db.list_file_versions("notes/a.md")
            .expect("empty")
            .is_empty()
    );
}

#[test]
fn rows_and_tip_are_stored_together_or_not_at_all() {
    let (mut db, _) = VaultDb::open_in_memory().expect("in-memory");
    let version = |commit: &str| FileVersion {
        path: "note.md".to_owned(),
        commit_oid: commit.to_owned(),
        blob_oid: "blob".to_owned(),
        timestamp: 1,
        restore_point: false,
    };
    db.record_commit_versions(&[version("one")], None, "one")
        .expect("record");
    for table in ["version_index", "file_versions"] {
        db.connection()
            .execute_batch(&format!(
                "CREATE TRIGGER refuse BEFORE INSERT ON {table}
                 BEGIN SELECT RAISE(ABORT, 'refused'); END;"
            ))
            .expect("refuse writes");
        let recorded = db.record_commit_versions(&[version("two")], Some("one"), "two");
        assert!(recorded.is_err(), "{table}");
        let replaced = db.replace_file_versions(&[version("two")], Some("two"));
        assert!(replaced.is_err(), "{table}");
        db.connection()
            .execute_batch("DROP TRIGGER refuse;")
            .expect("allow writes");
        let rows = db.list_file_versions("note.md").expect("list");
        assert_eq!(rows, [version("one")], "{table}");
        let tip = db.indexed_version_tip().expect("tip");
        assert_eq!(tip.as_deref(), Some("one"), "{table}");
    }
}
