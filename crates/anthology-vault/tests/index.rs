#[path = "support/toy_index.rs"]
mod toy_index;

use anthology_vault::db::{DbError, VaultDb};
use anthology_vault::index::{Index, Kind, Meta, Msg, Out, store};
use toy_index::{
    Disk, Rng, Step, Toy, ToyTask, content, history, long_history, meta, path, show_history,
    show_out,
};

fn state(i: &Index) -> String {
    let none: Out<ToyTask> = Out {
        reads: Vec::new(),
        writes: Vec::new(),
        agenda: Vec::new(),
    };
    show_out(i, &none)
}

fn fresh_db() -> VaultDb {
    VaultDb::open_in_memory().expect("in-memory database").0
}

fn run(steps: &[Step]) -> Index {
    let mut index = Index::new();
    for s in steps {
        index.step(&Toy, &s.view, &s.msg, s.now);
    }
    index
}

fn saved(steps: &[Step]) -> (VaultDb, Index) {
    let mut db = fresh_db();
    let mut index = Index::new();
    for s in steps {
        let out = index.step(&Toy, &s.view, &s.msg, s.now);
        store::save(&mut db, &mut index, &out.writes).expect("save");
    }
    (db, index)
}

fn scan(entries: &[(&[u64], Meta, u64)], now: i128) -> Step {
    let view = Disk(
        entries
            .iter()
            .map(|(p, m, c)| (path(p), *m, content(*c)))
            .collect(),
    );
    Step {
        msg: Msg::Startup {
            table: view.0.iter().map(|(p, m, _)| (p.clone(), *m)).collect(),
            unreadable: Vec::new(),
        },
        view,
        now,
    }
}

fn file(ino: u64, time: i128) -> Meta {
    meta(ino, Kind::File, time, 2 * time)
}

fn evicted(ino: u64, time: i128) -> Meta {
    meta(ino, Kind::File, time, 2 * time + 1)
}

fn folder(ino: u64) -> Meta {
    meta(ino, Kind::Dir, 1, 2)
}

#[test]
fn a_saved_index_loads_back_and_then_behaves_like_the_live_one() {
    let mut rng = Rng(test_knobs::generator_seed(0x5eed_1de0_0000_0002));
    let mut steps_checked = 0;
    for n in 0..test_knobs::scaled(1_500) {
        let steps = if n % 10 == 0 {
            long_history(&mut rng)
        } else {
            history(&mut rng)
        };
        let mut db = fresh_db();
        let mut live = Index::new();
        let mut loaded: Option<Index> = None;
        for (k, s) in steps.iter().enumerate() {
            let out = live.step(&Toy, &s.view, &s.msg, s.now);
            if let Some(mut other) = loaded.take() {
                let again = other.step(&Toy, &s.view, &s.msg, s.now);
                assert_eq!(
                    show_out(&other, &again),
                    show_out(&live, &out),
                    "history {n}, step {k}: {}",
                    show_history(&steps)
                );
            }
            if (n + k) % 4 == 0 {
                store::save_all(&mut db, &mut live).expect("save all");
            } else {
                store::save(&mut db, &mut live, &out.writes).expect("save");
            }
            let back = store::load(&db, &Toy).expect("load");
            assert_eq!(
                state(&back),
                state(&live),
                "history {n}, step {k}: {}",
                show_history(&steps)
            );
            loaded = Some(back);
            steps_checked += 1;
        }
    }
    println!("index store: {steps_checked} saves loaded back");
}

fn reopened(steps: &[Step]) -> (Index, Index) {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = dir.path().join("index.sqlite");
    let mut live = Index::new();
    {
        let (mut db, _) = VaultDb::open(&file).expect("open");
        for s in steps {
            let out = live.step(&Toy, &s.view, &s.msg, s.now);
            store::save(&mut db, &mut live, &out.writes).expect("save");
        }
    }
    let (db, _) = VaultDb::open(&file).expect("reopen");
    (live, store::load(&db, &Toy).expect("load"))
}

#[test]
fn the_table_keeps_its_order_and_metadata_across_a_reopen() {
    let big = i128::from(i64::MAX) * 4;
    let steps = [scan(
        &[
            (&[11], file(u64::MAX, big), 101),
            (&[10], evicted(3, -big), 102),
            (&[40, 12], file(5, 7), 100),
            (&[35], meta(6, Kind::File, 9, 31), 100),
        ],
        big + 1,
    )];
    let (live, back) = reopened(&steps);
    let order: Vec<String> = back.files().map(|(p, m)| format!("{p:?}={m:?}")).collect();
    let expected: Vec<String> = live.files().map(|(p, m)| format!("{p:?}={m:?}")).collect();
    assert_eq!(order, expected);
    assert_eq!(back.files().count(), 4);
    assert_eq!(back.file(&path(&[11])).map(|m| m.ino), Some(u64::MAX));
    assert_eq!(back.file(&path(&[10])).map(|m| m.mtime_ns), Some(-big));
    assert_eq!(state(&back), state(&live));
}

#[test]
fn folder_inodes_survive_a_reopen() {
    let steps = [scan(
        &[
            (&[40], folder(u64::MAX - 1), 0),
            (&[41], folder(8), 0),
            (&[41, 12], file(9, 1), 101),
        ],
        10,
    )];
    let (live, back) = reopened(&steps);
    let folders: Vec<(String, u64)> = back
        .folders()
        .map(|(p, i)| (format!("{p:?}"), *i))
        .collect();
    assert_eq!(
        folders,
        vec![
            (format!("{:?}", path(&[40])), u64::MAX - 1),
            (format!("{:?}", path(&[41])), 8)
        ]
    );
    assert_eq!(state(&back), state(&live));
}

#[test]
fn the_unreadable_set_survives_a_reopen_in_order() {
    let mut steps = vec![scan(
        &[(&[40], folder(3), 0), (&[40, 12], file(4, 1), 101)],
        10,
    )];
    steps.push(Step {
        msg: Msg::Batch {
            reports: Vec::new(),
            rescanned: Vec::new(),
            unreadable: vec![path(&[50]), path(&[40]), path(&[41, 10])],
            listed: Vec::new(),
        },
        view: Disk::default(),
        now: 20,
    });
    let (live, back) = reopened(&steps);
    assert_eq!(
        back.unreadable(),
        &[path(&[50]), path(&[40]), path(&[41, 10])]
    );
    assert!(back.row(&path(&[40, 12])).is_some_and(|r| r.stale));
    assert_eq!(state(&back), state(&live));
}

#[test]
fn remembered_content_survives_a_reopen_with_its_marks() {
    let steps = [
        scan(&[(&[10], file(1, 1), 101)], 10),
        scan(&[(&[10], evicted(7, 12), 102)], 20),
        scan(&[(&[11], file(2, 25), 100)], 30),
    ];
    let (live, back) = reopened(&steps[..2]);
    let known = back
        .known(7)
        .expect("the replacement inherits the old content");
    assert_eq!(known.content, content(101));
    assert!(known.stat.is_none());
    assert!(!known.borrowed);
    assert_eq!(
        back.row(&path(&[10])).and_then(|r| r.content.clone()),
        Some(content(101))
    );
    assert_eq!(state(&back), state(&live));
    let (live, back) = reopened(&steps);
    assert!(back.known(7).is_none() && back.known(1).is_none());
    assert_eq!(state(&back), state(&live));
}

#[test]
fn a_borrowed_mark_survives_a_reopen() {
    let tmp = Disk(vec![
        (path(&[10]), file(1, 1), content(101)),
        (path(&[35]), file(5, 11), content(102)),
    ]);
    let steps = vec![
        scan(&[(&[10], file(1, 1), 101)], 10),
        Step {
            msg: Msg::Batch {
                reports: vec![anthology_vault::index::Report {
                    event: anthology_vault::index::Event::Created(path(&[35]), Kind::File),
                    stat: Some(file(5, 11)),
                }],
                rescanned: Vec::new(),
                unreadable: Vec::new(),
                listed: Vec::new(),
            },
            view: tmp,
            now: 20,
        },
        Step {
            msg: Msg::Batch {
                reports: vec![
                    anthology_vault::index::Report {
                        event: anthology_vault::index::Event::Changed(path(&[10]), Kind::File),
                        stat: Some(meta(5, Kind::File, 11, 50)),
                    },
                    anthology_vault::index::Report {
                        event: anthology_vault::index::Event::Removed(path(&[35]), Kind::File),
                        stat: None,
                    },
                ],
                rescanned: Vec::new(),
                unreadable: Vec::new(),
                listed: Vec::new(),
            },
            view: Disk::default(),
            now: 30,
        },
    ];
    let (live, back) = reopened(&steps);
    let known = back
        .known(5)
        .expect("the temporary file's replacement remembers");
    assert!(known.borrowed);
    assert_eq!(known.content, content(101));
    assert_eq!(state(&back), state(&live));
}

fn damaged(sql: &str) -> DbError {
    let steps = [scan(
        &[
            (&[12], file(1, 1), 105),
            (&[11], file(2, 1), 100),
            (&[10], file(3, 1), 101),
        ],
        10,
    )];
    let (mut db, mut index) = saved(&steps);
    let locked = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: vec![path(&[50])],
        listed: Vec::new(),
    };
    let out = index.step(&Toy, &Disk::default(), &locked, 20);
    store::save(&mut db, &mut index, &out.writes).expect("save");
    db.connection()
        .execute_batch(&format!("PRAGMA ignore_check_constraints = ON; {sql}"))
        .expect("tamper");
    match store::load(&db, &Toy) {
        Ok(_) => panic!("{sql} loaded"),
        Err(e) => e,
    }
}

#[test]
fn damaged_index_tables_are_reported_as_damage() {
    for sql in [
        "UPDATE index_rows SET content_hash = zeroblob(32)",
        "DELETE FROM index_memory",
        "DELETE FROM index_links WHERE n = 0",
        "UPDATE index_rows SET seq = 4",
        "UPDATE index_files SET seq = 4",
        "UPDATE index_files SET path = x'0000' WHERE seq = 0",
        "UPDATE index_files SET kind = 7",
        "UPDATE index_rows SET stale = 2",
        "UPDATE index_memory SET since = x'00'",
        "UPDATE index_memory SET stat_kind = NULL",
        "UPDATE index_links SET link = x'00'",
        "UPDATE index_unreadable SET pos = 5",
        "DELETE FROM index_memory_parts WHERE ino = 1",
        "UPDATE index_memory SET parts = 2 WHERE ino = 1",
        "UPDATE index_memory_parts SET n = 3 WHERE ino = 1",
        "PRAGMA foreign_keys = OFF; INSERT INTO index_memory_parts VALUES (999, 0, x'00')",
    ] {
        let e = damaged(sql);
        assert!(
            matches!(
                e,
                DbError::InvalidStoredData { .. } | DbError::Corrupt { .. }
            ),
            "{sql}: {e}"
        );
        assert!(e.is_damage(), "{sql}: {e}");
    }
}

#[test]
fn a_row_whose_path_is_not_in_the_table_is_reported_as_damage() {
    let hex: String = store::encode_path(&path(&[60]))
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    for content_hash in [
        "NULL",
        "(SELECT content_hash FROM index_rows WHERE seq = 0)",
    ] {
        let sql = format!("INSERT INTO index_rows VALUES (x'{hex}', 9, {content_hash}, 1)");
        let e = damaged(&sql);
        assert!(matches!(e, DbError::InvalidStoredData { .. }), "{sql}: {e}");
        assert!(e.is_damage(), "{sql}: {e}");
    }
}

#[test]
fn writes_that_do_not_lead_to_the_rows_are_refused_and_change_nothing() {
    let first = scan(&[(&[10], file(1, 1), 101)], 10);
    let (mut db, mut index) = saved(std::slice::from_ref(&first));
    let before = state(&store::load(&db, &Toy).expect("load"));
    let next = scan(&[(&[10], file(1, 1), 101), (&[11], file(2, 1), 102)], 20);
    let out = index.step(&Toy, &next.view, &next.msg, next.now);
    assert!(!out.writes.is_empty());
    let refused = store::save(&mut db, &mut index, &[]).expect_err("rows are missing");
    assert!(matches!(refused, DbError::InvalidInput { .. }), "{refused}");
    assert_eq!(state(&store::load(&db, &Toy).expect("load")), before);
    assert!(!index.journal().files.is_empty());
    store::save(&mut db, &mut index, &out.writes).expect("save");
    assert_eq!(state(&store::load(&db, &Toy).expect("load")), state(&index));
}

#[test]
fn a_fresh_database_loads_as_an_empty_index() {
    let db = fresh_db();
    assert_eq!(
        state(&store::load(&db, &Toy).expect("load")),
        state(&run(&[]))
    );
}

#[test]
fn unrelated_edit_leaves_a_locked_folder_stale() {
    let mut index = Index::new();
    let initial = scan(
        &[
            (&[10], file(1, 1), 101),
            (&[40], folder(3), 0),
            (&[40, 12], file(4, 1), 102),
        ],
        10,
    );
    index.step(&Toy, &initial.view, &initial.msg, initial.now);
    let lock = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: vec![path(&[40])],
        listed: Vec::new(),
    };
    index.step(&Toy, &initial.view, &lock, 20);
    assert_eq!(index.unreadable(), &[path(&[40])]);
    assert!(index.row(&path(&[40, 12])).is_some_and(|r| r.stale));
    let edited = file(1, 25);
    let view = Disk(vec![
        (path(&[10]), edited, content(102)),
        (path(&[40]), folder(3), content(0)),
        (path(&[40, 12]), file(4, 1), content(102)),
    ]);
    let edit_a = Msg::Batch {
        reports: vec![anthology_vault::index::Report {
            event: anthology_vault::index::Event::Changed(path(&[10]), Kind::File),
            stat: Some(edited),
        }],
        rescanned: Vec::new(),
        unreadable: Vec::new(),
        listed: Vec::new(),
    };
    let out = index.step(&Toy, &view, &edit_a, 30);
    assert_eq!(out.reads, vec![path(&[10])]);
    assert_eq!(index.unreadable(), &[path(&[40])]);
    assert!(index.row(&path(&[10])).is_some_and(|r| !r.stale));
    assert!(index.row(&path(&[40, 12])).is_some_and(|r| r.stale));
}

#[test]
fn listing_a_folder_clears_its_stale_mark_while_a_refused_child_stays_stale() {
    let mut index = Index::new();
    let initial = scan(
        &[
            (&[40], folder(3), 0),
            (&[40, 12], file(4, 1), 101),
            (&[40, 41], folder(5), 0),
            (&[40, 41, 11], file(6, 1), 102),
        ],
        10,
    );
    index.step(&Toy, &initial.view, &initial.msg, initial.now);
    let lock = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: vec![path(&[40])],
        listed: Vec::new(),
    };
    index.step(&Toy, &initial.view, &lock, 20);
    assert!(index.row(&path(&[40, 12])).is_some_and(|r| r.stale));
    assert!(index.row(&path(&[40, 41, 11])).is_some_and(|r| r.stale));
    let relist = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: vec![path(&[40, 41])],
        listed: vec![path(&[40])],
    };
    index.step(&Toy, &initial.view, &relist, 30);
    assert_eq!(index.unreadable(), &[path(&[40, 41])]);
    assert!(index.row(&path(&[40, 12])).is_some_and(|r| !r.stale));
    assert!(index.row(&path(&[40, 41, 11])).is_some_and(|r| r.stale));
}

#[test]
fn covers_matches_paths_with_case_folding() {
    let mut index = Index::new();
    let initial = scan(&[(&[40], folder(3), 0), (&[40, 12], file(4, 1), 101)], 10);
    index.step(&Toy, &initial.view, &initial.msg, initial.now);
    let lock = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: vec![path(&[40])],
        listed: Vec::new(),
    };
    index.step(&Toy, &initial.view, &lock, 20);
    assert_eq!(index.unreadable(), &[path(&[40])]);
    let listed_upper = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: Vec::new(),
        listed: vec![path(&[50])],
    };
    index.step(&Toy, &initial.view, &listed_upper, 30);
    assert!(index.unreadable().is_empty());
    assert!(index.row(&path(&[40, 12])).is_some_and(|r| !r.stale));
    index.step(&Toy, &initial.view, &lock, 40);
    assert_eq!(index.unreadable(), &[path(&[40])]);
    let report_upper = Msg::Batch {
        reports: vec![anthology_vault::index::Report {
            event: anthology_vault::index::Event::Changed(path(&[50]), Kind::Dir),
            stat: Some(folder(3)),
        }],
        rescanned: Vec::new(),
        unreadable: Vec::new(),
        listed: Vec::new(),
    };
    index.step(&Toy, &initial.view, &report_upper, 50);
    assert!(index.unreadable().is_empty());
}

#[test]
fn readable_report_under_unreadable_folder_stays_stale_until_listed() {
    let mut index = Index::new();
    let initial = scan(&[(&[40], folder(3), 0), (&[40, 12], file(4, 1), 101)], 10);
    index.step(&Toy, &initial.view, &initial.msg, initial.now);
    let lock = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: vec![path(&[40])],
        listed: Vec::new(),
    };
    index.step(&Toy, &initial.view, &lock, 20);
    let updated = file(4, 25);
    let view = Disk(vec![
        (path(&[40]), folder(3), content(0)),
        (path(&[40, 12]), updated, content(102)),
    ]);
    let child_report = Msg::Batch {
        reports: vec![anthology_vault::index::Report {
            event: anthology_vault::index::Event::Changed(path(&[40, 12]), Kind::File),
            stat: Some(updated),
        }],
        rescanned: Vec::new(),
        unreadable: Vec::new(),
        listed: Vec::new(),
    };
    let out = index.step(&Toy, &view, &child_report, 30);
    assert!(out.reads.is_empty());
    assert_eq!(index.unreadable(), &[path(&[40])]);
    let row = index.row(&path(&[40, 12])).expect("row");
    assert!(row.stale);
    assert_eq!(row.content, Some(content(101)));
    let list_folder = Msg::Batch {
        reports: Vec::new(),
        rescanned: Vec::new(),
        unreadable: Vec::new(),
        listed: vec![path(&[40])],
    };
    let out = index.step(&Toy, &view, &list_folder, 40);
    assert_eq!(out.reads, vec![path(&[40, 12])]);
    assert!(index.unreadable().is_empty());
    let row = index.row(&path(&[40, 12])).expect("row");
    assert!(!row.stale);
    assert_eq!(row.content, Some(content(102)));
}
