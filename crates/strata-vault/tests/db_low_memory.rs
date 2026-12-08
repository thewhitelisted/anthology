use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::MetadataExt;

use strata_vault::db::{DbError, FileRecord, OpenState, VaultDb};
use strata_vault::disk_guard::DiskHash;

const NOTES: usize = 700;

fn note(i: usize) -> FileRecord {
    let words: Vec<String> = (0..120).map(|k| format!("word{}", i * k % 4001)).collect();
    FileRecord {
        path: format!("Note_{i}.md"),
        folded_path: format!("note_{i}.md"),
        disk_hash: DiskHash::of_bytes(&i.to_le_bytes()),
        mtime_ns: 1,
        ctime_ns: 2,
        size: 3,
        inode: 4,
        bom_len: 0,
        stale: false,
        indexed_at: 5,
        body: format!("shared {}", words.join(" ")),
        aliases: vec![format!("alias {i}")],
        links: Vec::new(),
        tags: Vec::new(),
        tasks: Vec::new(),
    }
}

#[test]
fn too_little_memory_is_never_reported_as_damage() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    let (mut db, _) = VaultDb::open(&path).expect("open");
    for i in 0..NOTES {
        db.upsert_file(&note(i)).expect("upsert");
    }
    drop(db);
    let inode = fs::metadata(&path).expect("metadata").ino();

    let mut failures: BTreeMap<&str, usize> = BTreeMap::new();
    let mut check = |call, limit, error: Option<DbError>| {
        if let Some(error) = error {
            let is_damage = matches!(
                error,
                DbError::Corrupt { .. } | DbError::IntegrityFailed { .. }
            );
            assert!(!is_damage, "{call} with {limit} bytes: {error:?}");
            *failures.entry(call).or_default() += 1;
        }
    };
    for limit in (400_000..3_000_000).rev().step_by(26_000) {
        rusqlite::Connection::open_in_memory()
            .and_then(|conn| conn.execute_batch(&format!("PRAGMA hard_heap_limit = {limit};")))
            .ok();
        let (mut db, state) = match VaultDb::open_or_recreate(&path) {
            Ok(opened) => opened,
            Err(error) => {
                check("open_or_recreate", limit, Some(error));
                continue;
            }
        };
        assert_eq!(state, OpenState::Ready, "with {limit} bytes");
        check("search_fts", limit, db.search_fts("shared", 2000).err());
        check("all_file_metas", limit, db.all_file_metas().err());
        check(
            "upsert_file",
            limit,
            db.upsert_file(&note(limit % NOTES)).err(),
        );
        check("check_integrity", limit, db.check_integrity().err());
    }
    assert_eq!(fs::metadata(&path).expect("metadata").ino(), inode);
    for call in ["search_fts", "upsert_file", "check_integrity"] {
        assert!(
            failures.contains_key(call),
            "{call} never ran out of memory"
        );
    }
}
