use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anthology_vault::agenda_index::{AgendaIndex, TaskDate, VaultPath};
use anthology_vault::db::VaultDb;
use anthology_vault::index::feed::path_of;
use anthology_vault::index::files::Files;
use anthology_vault::index::vault::Vault;
use anthology_vault::index::{Event, Index, Kind, Meta, Msg, Path as IndexPath, Report, store};
use anthology_vault::links::Volume;
use anthology_vault::watcher::disk::DiskView;
use anthology_vault::watcher::{Shadow, Touched, settle_under_root};
use anthology_vault::writeback;
use criterion::{BatchSize, Criterion, black_box, criterion_group, criterion_main};
use jiff::civil::Date;
use tempfile::TempDir;

const DEFAULT_BENCH_NOTES: usize = 250;
const BASE_TIME_NS: i128 = 1_765_000_000_000_000_000;

fn bench_note_count() -> usize {
    env::var("ANTHOLOGY_BENCH_NOTES")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n >= 10)
        .unwrap_or(DEFAULT_BENCH_NOTES)
}

fn generate_vault(root: &Path, count: usize) -> Vec<PathBuf> {
    let mut paths = Vec::with_capacity(count);
    let folders = 10usize;
    for folder in 0..folders {
        fs::create_dir_all(root.join(format!("area-{folder:02}"))).expect("create folder");
    }
    for i in 0..count {
        let folder = i % folders;
        let rel = PathBuf::from(format!("area-{folder:02}/note-{i:05}.md"));
        let next = (i + 1) % count;
        let next_folder = next % folders;
        let hub = i % 5;
        let day = (i % 28) + 1;
        let month = match i % 3 {
            0 => 11,
            1 => 12,
            _ => 1,
        };
        let year = if month == 1 { 2027 } else { 2026 };
        let topic = if i % 11 == 0 {
            "quarterly architecture review"
        } else {
            "engineering design notes"
        };
        let content = format!(
            "---\ntags: [area{folder}, project{}]\naliases: [Note {i}]\n---\n\n\
             # Note {i}: {topic}\n\n\
             Cross-reference to [next](../area-{next_folder:02}/note-{next:05}.md) and \
             [hub](../area-{hub:02}/note-{hub:05}.md).\n\n\
             Inline formula $E_{i} = m c^2 + \\alpha_{i}$ with `symbol_{i}` and #tag{}.\n\n\
             - [ ] Follow up on {topic} item {i} @due({year}-{month:02}-{day:02}) !high #work\n\
             - [ ] Prepare milestone {i} @sched(2026-12-{:02}) @every(1w) #planning\n\
             - [ ] Inbox capture for note {i} #inbox\n\
             - [x] Completed step {i} @due(2026-11-05)\n",
            i % 17,
            i % 19,
            (i % 20) + 1,
        );
        fs::write(root.join(&rel), content).expect("write note");
        paths.push(rel);
    }
    paths
}

fn scan_vault(root: &Path) -> (Vec<(IndexPath, Meta)>, Vec<IndexPath>) {
    let disk = DiskView::new(root).expect("disk view");
    let mut shadow = Shadow::default();
    let mut touched = Touched::default();
    touched.rescan.insert(PathBuf::new());
    let batch = settle_under_root(&mut shadow, &touched, &disk.pass(), disk.root_id())
        .expect("settle vault");
    let table = batch
        .table
        .into_iter()
        .map(|(p, m)| (path_of(&p), m))
        .collect();
    let unreadable = batch
        .unreadable
        .into_iter()
        .map(|(p, _)| path_of(&p))
        .collect();
    (table, unreadable)
}

fn build_agenda_from_vault(root: &Path, paths: &[PathBuf], today: TaskDate) -> AgendaIndex {
    let mut rows = Vec::new();
    for rel in paths {
        let bytes = fs::read(root.join(rel)).expect("read note");
        let vp = VaultPath::new(rel);
        rows.extend(writeback::tasks_of(&vp, &bytes));
    }
    AgendaIndex::build(rows, today).expect("build agenda index")
}

fn bench_vault(c: &mut Criterion) {
    let note_count = bench_note_count();
    let dir = TempDir::new().expect("temp dir");
    let root = dir.path().to_path_buf();
    let note_paths = generate_vault(&root, note_count);
    let env = Vault {
        volume: Volume {
            case_sensitive: false,
        },
    };
    let files = Files::new(&root).expect("files view");
    let (table, unreadable) = scan_vault(&root);

    let mut cold_group = c.benchmark_group("anthology_vault_cold");
    cold_group.sample_size(10);
    cold_group.bench_function(format!("cold_full_index_{note_count}_notes"), |b| {
        b.iter_batched(
            || {
                let (db, _) = VaultDb::open_in_memory().expect("open in-memory db");
                (db, Index::new(), table.clone(), unreadable.clone())
            },
            |(mut db, mut index, tbl, unread)| {
                index.step(
                    &env,
                    &files,
                    &Msg::Startup {
                        table: tbl,
                        unreadable: unread,
                    },
                    BASE_TIME_NS,
                );
                store::save_all(&mut db, &mut index).expect("save all");
                black_box(index.rows().count())
            },
            BatchSize::SmallInput,
        );
    });
    cold_group.finish();

    let (mut db, _) = VaultDb::open_in_memory().expect("open db");
    let mut index = Index::new();
    index.step(
        &env,
        &files,
        &Msg::Startup {
            table: table.clone(),
            unreadable: unreadable.clone(),
        },
        BASE_TIME_NS,
    );
    store::save_all(&mut db, &mut index).expect("save initial index");

    let target_rel = note_paths[note_count / 2].clone();
    let target_index_path = path_of(&target_rel);
    let target_vp = VaultPath::new(&target_rel);
    let mut rev = 0u64;

    let today = TaskDate::new(Date::constant(2026, 12, 15)).expect("valid date");
    let mut agenda = build_agenda_from_vault(&root, &note_paths, today);

    let sqlite_dir = TempDir::new().expect("sqlite temp dir");
    let (mut disk_db, _) =
        VaultDb::open(sqlite_dir.path().join("index.sqlite")).expect("open sqlite db");
    let mut disk_index = Index::new();
    let startup_out = disk_index.step(
        &env,
        &files,
        &Msg::Startup {
            table: table.clone(),
            unreadable: unreadable.clone(),
        },
        BASE_TIME_NS,
    );
    store::save(&mut disk_db, &mut disk_index, &startup_out.writes).expect("save sqlite index");
    let mut disk_round = 0usize;

    let mut group = c.benchmark_group("anthology_vault");
    group.bench_function(
        format!("incremental_reindex_1_file_{note_count}_notes"),
        |b| {
            b.iter(|| {
                rev += 1;
                let body = format!(
                    "---\ntags: [area0]\n---\n# Updated {rev}\n\n\
                 - [ ] Updated task {rev} @due(2026-12-16) !high #work\n"
                );
                fs::write(root.join(&target_rel), &body).expect("write updated note");
                let meta = Meta {
                    kind: Kind::File,
                    ino: 1,
                    size: body.len() as u64,
                    mtime_ns: BASE_TIME_NS + i128::from(rev) * 1_000_000_000,
                    ctime_ns: BASE_TIME_NS + i128::from(rev) * 1_000_000_000,
                    online_only: false,
                };
                let msg = Msg::Batch {
                    reports: vec![Report {
                        event: Event::Changed(target_index_path.clone(), Kind::File),
                        stat: Some(meta),
                    }],
                    rescanned: Vec::new(),
                    unreadable: Vec::new(),
                    listed: Vec::new(),
                };
                let writes = index.step(&env, &files, &msg, BASE_TIME_NS + i128::from(rev));
                store::save(&mut db, &mut index, &writes.writes).expect("save incremental");
                black_box(writes.writes.len())
            });
        },
    );

    group.bench_function(
        format!("single_note_update_and_sqlite_tables_{note_count}_notes"),
        |b| {
            b.iter(|| {
                disk_round += 1;
                let at = (disk_round * 7919) % note_count;
                let rel = &note_paths[at];
                let idx_path = path_of(rel);
                let next = (at + 1) % note_count;
                let body = format!(
                    "---\ntags: [area{}, project{}]\naliases: [Note {at}]\n---\n\n\
                     # Note {at} v{disk_round}\n\n\
                     See [next](../area-{:02}/note-{next:05}.md).\n\n\
                     - [ ] Task 0 v{disk_round} @due(2026-12-16) !high #work\n\
                     - [ ] Task 1 v{disk_round} @due(2026-12-17) #planning\n",
                    at % 10,
                    at % 17,
                    next % 10,
                );
                fs::write(root.join(rel), &body).expect("write updated note");
                let meta = Meta {
                    kind: Kind::File,
                    ino: at as u64 + 1,
                    size: body.len() as u64,
                    mtime_ns: BASE_TIME_NS + (disk_round as i128) * 1_000_000_000,
                    ctime_ns: BASE_TIME_NS + (disk_round as i128) * 1_000_000_000,
                    online_only: false,
                };
                let msg = Msg::Batch {
                    reports: vec![Report {
                        event: Event::Changed(idx_path, Kind::File),
                        stat: Some(meta),
                    }],
                    rescanned: Vec::new(),
                    unreadable: Vec::new(),
                    listed: Vec::new(),
                };
                let out = disk_index.step(&env, &files, &msg, BASE_TIME_NS + (disk_round as i128));
                store::save(&mut disk_db, &mut disk_index, &out.writes).expect("save sqlite");
                black_box((out.writes.len(), out.agenda.len()))
            });
        },
    );

    group.bench_function(format!("agenda_query_{note_count}_notes"), |b| {
        b.iter(|| {
            let overdue = agenda.overdue().count();
            let due_today = agenda.today_rows().count();
            let upcoming = agenda.upcoming().count();
            let inbox = agenda.inbox().count();
            black_box((overdue, due_today, upcoming, inbox))
        });
    });

    group.bench_function(format!("agenda_apply_file_{note_count}_notes"), |b| {
        let mut tick = 0u64;
        b.iter(|| {
            tick += 1;
            let text = format!(
                "- [ ] Agenda update {tick} @due(2026-12-15) !high\n\
                 - [ ] Next week {tick} @sched(2026-12-22)\n"
            );
            let rows = writeback::tasks_of(&target_vp, text.as_bytes());
            agenda.apply_file(&target_vp, rows).expect("apply file");
            black_box(agenda.today_rows().count())
        });
    });

    group.bench_function(format!("fts5_search_{note_count}_notes"), |b| {
        b.iter(|| {
            let hits = db
                .search_fts(black_box("quarterly architecture"), black_box(20))
                .expect("fts5 search");
            black_box(hits.len())
        });
    });
    group.finish();
}

criterion_group!(benches, bench_vault);
criterion_main!(benches);
