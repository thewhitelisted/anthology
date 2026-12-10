use std::collections::BTreeMap;

use anthology_vault::db::{DbError, FileRecord, OpenState, VaultDb};
use anthology_vault::disk_guard::DiskHash;
use rusqlite::{Connection, ErrorCode};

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

type Call = fn(&mut VaultDb) -> Result<(), DbError>;

#[test]
fn too_little_memory_is_reported_and_the_index_is_kept() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    let (mut db, _) = VaultDb::open(&path).expect("open");
    for i in 0..NOTES {
        db.upsert_file(&note(i)).expect("upsert");
    }
    drop(db);

    let calls: [(&str, Call); 4] = [
        ("open", |_| Ok(())),
        ("search_fts", |db| db.search_fts("shared", 2000).map(drop)),
        ("all_file_metas", |db| db.all_file_metas().map(drop)),
        ("upsert_file", |db| db.upsert_file(&note(5)).map(drop)),
    ];
    let mut failures: BTreeMap<&str, usize> = BTreeMap::new();
    for limit in (100_000..3_000_000).rev().step_by(26_000) {
        Connection::open_in_memory()
            .and_then(|conn| conn.execute_batch(&format!("PRAGMA hard_heap_limit = {limit};")))
            .ok();
        for (name, call) in calls {
            let mut may_recreate = true;
            let result = match VaultDb::open_or_recreate(&path, &mut may_recreate) {
                Ok((mut db, state)) => {
                    assert_eq!(state, OpenState::Ready, "with {limit} bytes");
                    call(&mut db).map_err(|error| (name, error))
                }
                Err(error) => Err(("open", error)),
            };
            assert!(may_recreate, "{name} with {limit} bytes");
            match result {
                Ok(()) => {}
                Err((failed, DbError::Sqlite(source)))
                    if source.sqlite_error_code() == Some(ErrorCode::OutOfMemory) =>
                {
                    *failures.entry(failed).or_default() += 1;
                }
                Err((failed, error)) => panic!("{failed} with {limit} bytes: {error:?}"),
            }
        }
    }
    for (name, _) in calls {
        assert!(
            failures.contains_key(name),
            "{name} never ran out of memory: {failures:?}"
        );
    }
}
