use std::fmt::Debug;
use std::fs::{self, OpenOptions, Permissions};
use std::num::NonZeroU32;
use std::ops::Range;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Duration;

use jiff::civil::date;
use proptest::prelude::*;
use proptest::sample::Index;
use rusqlite::Connection;
use strata_vault::agenda::{Priority, TaskState};
use strata_vault::dates::{Interval, RepeatRule, Unit};
use strata_vault::db::{
    DbError, FileRecord, FileVersion, LinkRecord, OpenState, SCHEMA_VERSION, TagRecord, TagSource,
    TaskRecord, VaultDb,
};
use strata_vault::disk_guard::DiskHash;
use strata_vault::repeat::TaskDates;

#[path = "../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

const NOTES: usize = 9;
const ALL: Range<usize> = 0..NOTES + 1;
const PAGE: usize = 4096;

fn path_of(note: usize) -> String {
    format!("Note_{note}.md")
}

fn folded(note: usize) -> String {
    path_of(note).to_lowercase()
}

fn note(i: usize, revision: i64) -> FileRecord {
    let long = if i == 3 { 400 } else { 12 };
    FileRecord {
        path: path_of(i),
        folded_path: folded(i),
        disk_hash: DiskHash::of_bytes(format!("{i} {revision}").as_bytes()),
        mtime_ns: 1_700_000_000_000_000_000 + revision,
        ctime_ns: 1_700_000_000_000_000_123,
        size: 400,
        inode: 42_000 + i as u64,
        bom_len: 0,
        stale: false,
        indexed_at: 1_700_000_000,
        body: format!(
            "payload word{i} revision{revision} {}",
            "lorem ipsum dolor ".repeat(long)
        ),
        aliases: vec![format!("alias {i}"), "shared".to_owned()],
        links: (0..3)
            .map(|k| LinkRecord {
                target_raw: path_of((i + k) % (NOTES + 1)),
                target_folded: folded((i + k) % (NOTES + 1)),
                label: format!("link {k}"),
                byte_start: 10 * k,
                byte_end: 10 * k + 5,
            })
            .collect(),
        tags: vec![
            TagRecord {
                tag: "work/deep".to_owned(),
                source: TagSource::Inline,
                byte_start: Some(1),
                byte_end: Some(9),
            },
            TagRecord {
                tag: "front".to_owned(),
                source: TagSource::Frontmatter,
                byte_start: None,
                byte_end: None,
            },
        ],
        tasks: [TaskState::Open, TaskState::Done, TaskState::Cancelled]
            .into_iter()
            .zip(0..)
            .map(|(status, k)| TaskRecord {
                byte_offset: 100 + 20 * k,
                line_hash: *DiskHash::of_bytes(&[k as u8]).as_bytes(),
                status,
                text: format!("task {k} of {i}"),
                parent_heading: Some("Heading".to_owned()),
                dates: TaskDates {
                    sched: Some(date(2026, 3, 4)),
                    due: Some(date(2026, 3, 9)),
                },
                repeat: Some(RepeatRule::Every(Interval {
                    count: NonZeroU32::MIN,
                    unit: Unit::Week,
                })),
                priority: Some(Priority::High),
                flagged: true,
                inline_tags: vec!["errand".to_owned()],
            })
            .collect(),
    }
}

fn version(i: usize) -> FileVersion {
    FileVersion {
        path: path_of(i % 4),
        commit_oid: format!("{i:040x}"),
        blob_oid: format!("{:040x}", 7 * i),
        timestamp: 1_700_000_000 + i as i64,
    }
}

type Answers = Vec<(String, Result<String, DbError>)>;

fn answer<T: Debug>(answers: &mut Answers, call: &str, result: Result<T, DbError>) {
    answers.push((call.to_owned(), result.map(|value| format!("{value:?}"))));
}

fn ask_every_read(db: &VaultDb, notes: Range<usize>) -> Answers {
    let mut all = Answers::new();
    answer(&mut all, "schema_version", db.schema_version());
    answer(&mut all, "all_file_metas", db.all_file_metas());
    answer(&mut all, "load_open_tasks", db.load_open_tasks());
    for query in ["payload", "lorem ipsum", "shared", "word2 revision0"] {
        answer(&mut all, "search_fts", db.search_fts(query, 20));
    }
    for i in notes {
        let id = 1 + i as i64;
        let path = path_of(i);
        answer(&mut all, "file_by_path", db.file_by_path(&path));
        answer(&mut all, "aliases_for", db.aliases_for(id));
        answer(&mut all, "tags_for", db.tags_for(id));
        answer(&mut all, "tasks_for_file", db.tasks_for_file(id));
        answer(&mut all, "outbound_links", db.outbound_links(id));
        answer(&mut all, "backlinks_for", db.backlinks_for(&folded(i)));
        answer(&mut all, "backlinks_by_id", db.backlinks_for_file_id(id));
        answer(&mut all, "file_versions", db.list_file_versions(&path));
    }
    all
}

fn ask_every_write(db: &mut VaultDb) -> Answers {
    let mut all = Answers::new();
    for i in [2, 3, NOTES, NOTES + 1] {
        answer(&mut all, "upsert_file", db.upsert_file(&note(i, 9)));
    }
    let stale = db.set_file_stale(&path_of(4), true);
    answer(&mut all, "set_file_stale", stale);
    for i in [3, 99] {
        let recorded = db.record_file_version(&version(i));
        answer(&mut all, "record_file_version", recorded);
    }
    for i in [1, 3, NOTES + 1] {
        answer(&mut all, "delete_file", db.delete_file(&path_of(i)));
    }
    answer(&mut all, "check_integrity", db.check_integrity());
    all
}

fn values(answers: &Answers) -> Vec<(String, String)> {
    answers
        .iter()
        .map(|(call, result)| match result {
            Ok(value) => (call.clone(), value.clone()),
            Err(error) => panic!("{call} failed on a sound database: {error:?}"),
        })
        .collect()
}

struct Sound {
    closed: Vec<u8>,
    wal: Vec<u8>,
    shm: Vec<u8>,
    reads_after_each_commit: Vec<Vec<(String, String)>>,
    reads_of_note_0: Vec<(String, String)>,
    empty_reads: Vec<(String, String)>,
    empty_writes: Vec<(String, String)>,
}

fn sound() -> &'static Sound {
    static SOUND: OnceLock<Sound> = OnceLock::new();
    SOUND.get_or_init(|| {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("index.sqlite");
        let (mut db, _) = VaultDb::open(&path).expect("open");
        for i in 0..NOTES {
            db.upsert_file(&note(i, 0)).expect("upsert");
            db.record_file_version(&version(i)).expect("version");
        }
        let mut gone = note(NOTES + 2, 0);
        gone.body = "freed ".repeat(4000);
        db.upsert_file(&gone).expect("upsert");
        db.delete_file(&gone.path).expect("delete");
        db.connection()
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
            .expect("checkpoint");
        let closed = fs::read(&path).expect("read db");

        let reads_of_note_0 = values(&ask_every_read(&db, 0..1));
        let mut reads_after_each_commit = vec![values(&ask_every_read(&db, ALL))];
        for i in 0..4 {
            db.upsert_file(&note(i, 1)).expect("upsert");
            reads_after_each_commit.push(values(&ask_every_read(&db, ALL)));
        }
        assert_eq!(fs::read(&path).expect("read db"), closed);

        let (mut empty, _) = VaultDb::open_in_memory().expect("in-memory");
        Sound {
            closed,
            wal: fs::read(beside(&path, "-wal")).expect("read wal"),
            shm: fs::read(beside(&path, "-shm")).expect("read shm"),
            reads_after_each_commit,
            reads_of_note_0,
            empty_reads: values(&ask_every_read(&empty, ALL)),
            empty_writes: values(&ask_every_write(&mut empty)),
        }
    })
}

fn beside(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}

fn is_reported_damage(call: &str, error: &DbError, path: &Path) -> bool {
    match error {
        DbError::Corrupt {
            path: Some(reported),
            ..
        } => reported == path,
        DbError::IntegrityFailed { .. } => call == "check_integrity",
        _ => false,
    }
}

fn assert_empty_and_working(db: &mut VaultDb) {
    assert_eq!(values(&ask_every_read(db, ALL)), sound().empty_reads);
    assert_eq!(values(&ask_every_write(db)), sound().empty_writes);
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Target {
    Main,
    MainWithWal,
    Wal,
    Shm,
}

#[derive(Debug, Clone)]
enum Change {
    Flip {
        at: Index,
        len: usize,
        mask: u8,
    },
    FlipInHeader {
        at: usize,
        len: usize,
        mask: u8,
    },
    FlipInPageHead {
        page: Index,
        at: usize,
        mask: u8,
    },
    FillPage {
        page: Index,
        value: u8,
    },
    CopyPage {
        from: Index,
        to: Index,
    },
    Cut {
        len: Index,
    },
    Lengthen {
        cell: Index,
        what: Lengthened,
        len: u64,
    },
}

#[derive(Debug, Clone)]
enum Lengthened {
    Cell,
    Column(Index),
    CellAndColumn(Index),
    CellAndLastColumn,
}

fn read_varint(bytes: &[u8], at: &mut usize) -> u64 {
    let mut value = 0;
    loop {
        let byte = bytes[*at];
        *at += 1;
        value = value << 7 | u64::from(byte & 0x7f);
        if byte < 0x80 {
            return value;
        }
    }
}

fn varint(mut value: u64) -> Vec<u8> {
    let mut bytes = vec![(value & 0x7f) as u8];
    while value > 0x7f {
        value >>= 7;
        bytes.insert(0, (value & 0x7f) as u8 | 0x80);
    }
    bytes
}

fn cells_of_page(bytes: &[u8], page: usize) -> Vec<(usize, bool)> {
    let header = if page == 0 { 100 } else { page };
    let two_bytes = |at: usize| usize::from(u16::from_be_bytes([bytes[at], bytes[at + 1]]));
    let in_table = match bytes[header] {
        0x0d => true,
        0x0a => false,
        _ => return Vec::new(),
    };
    (0..two_bytes(header + 3))
        .map(|i| (page + two_bytes(header + 8 + 2 * i), in_table))
        .collect()
}

fn stored_len(column_type: u64) -> u64 {
    match column_type {
        0..=4 => column_type,
        5 => 6,
        6 | 7 => 8,
        8..=11 => 0,
        _ => (column_type - 12) / 2,
    }
}

fn lengthen(bytes: &mut [u8], (start, in_table): (usize, bool), what: &Lengthened, len: u64) {
    let mut at = start;
    let mut payload = read_varint(bytes, &mut at);
    let rowid = in_table.then(|| varint(read_varint(bytes, &mut at)));
    let record = at;
    let record_header = record + read_varint(bytes, &mut at) as usize;
    let mut types = Vec::new();
    while at < record_header {
        types.push(read_varint(bytes, &mut at));
    }
    let lengthened = match what {
        Lengthened::Cell => None,
        Lengthened::Column(column) | Lengthened::CellAndColumn(column) => {
            Some(column.get_mut(&mut types[..]))
        }
        Lengthened::CellAndLastColumn => types.last_mut(),
    };
    if let Some(column_type) = lengthened {
        *column_type = 13 + 2 * len;
    }
    let column_types: Vec<u8> = types.iter().copied().flat_map(varint).collect();
    match what {
        Lengthened::Cell => payload = len,
        Lengthened::Column(_) => {}
        Lengthened::CellAndColumn(_) | Lengthened::CellAndLastColumn => {
            let columns: u64 = types.iter().copied().map(stored_len).sum();
            payload = 1 + column_types.len() as u64 + columns;
        }
    }
    let mut cell = varint(payload);
    cell.extend(rowid.unwrap_or_default());
    cell.push(1 + column_types.len() as u8);
    cell.extend(column_types);
    let room = PAGE - start % PAGE;
    cell.truncate(room);
    bytes[start..][..cell.len()].copy_from_slice(&cell);
}

impl Change {
    fn apply(&self, bytes: &mut Vec<u8>) {
        let size = bytes.len();
        let pages = size / PAGE;
        let mut flip = |at: usize, len: usize, mask: u8| {
            bytes[at..].iter_mut().take(len).for_each(|b| *b ^= mask);
        };
        match self {
            Change::Flip { at, len, mask } => flip(at.index(size), *len, *mask),
            Change::FlipInHeader { at, len, mask } => flip(*at, *len, *mask),
            Change::FlipInPageHead { page, at, mask } => {
                flip(page.index(pages) * PAGE + at, 1, *mask);
            }
            Change::FillPage { page, value } => {
                bytes[page.index(pages) * PAGE..][..PAGE].fill(*value);
            }
            Change::CopyPage { from, to } => {
                let from = from.index(pages) * PAGE;
                bytes.copy_within(from..from + PAGE, to.index(pages) * PAGE);
            }
            Change::Cut { len } => bytes.truncate(len.index(size)),
            Change::Lengthen { cell, what, len } => {
                let cells: Vec<_> = (0..pages)
                    .flat_map(|page| cells_of_page(bytes, page * PAGE))
                    .collect();
                lengthen(bytes, *cell.get(&cells), what, *len);
            }
        }
    }
}

fn byte_change_strategy() -> impl Strategy<Value = Change> {
    let at = any::<Index>;
    prop_oneof![
        (at(), 1..2usize, 1u8..).prop_map(|(at, len, mask)| Change::Flip { at, len, mask }),
        (at(), 1..3 * PAGE, 1u8..).prop_map(|(at, len, mask)| Change::Flip { at, len, mask }),
        (0..100usize, 1..30usize, 1u8..).prop_map(|(at, len, mask)| Change::FlipInHeader {
            at,
            len,
            mask
        }),
        (at(), 0..40usize, 1u8..).prop_map(|(page, at, mask)| Change::FlipInPageHead {
            page,
            at,
            mask
        }),
        (at(), prop_oneof![Just(0), any::<u8>()])
            .prop_map(|(page, value)| Change::FillPage { page, value }),
        (at(), at()).prop_map(|(from, to)| Change::CopyPage { from, to }),
        at().prop_map(|len| Change::Cut { len }),
    ]
}

fn lengthen_strategy() -> impl Strategy<Value = Change> {
    let what = prop_oneof![
        1 => Just(Lengthened::Cell),
        1 => any::<Index>().prop_map(Lengthened::Column),
        3 => any::<Index>().prop_map(Lengthened::CellAndColumn),
    ];
    let len = prop_oneof![
        1..10_000u64,
        999_999_000..1_000_001_000u64,
        1_000_000_000..1u64 << 31,
        (1u64 << 31) - 100..(1 << 31) + 100,
        1u64 << 31..1 << 34,
    ];
    (any::<Index>(), what, len).prop_map(|(cell, what, len)| Change::Lengthen { cell, what, len })
}

fn damage_strategy() -> impl Strategy<Value = (Target, Change)> {
    let main = || {
        prop_oneof![
            3 => Just(Target::Main),
            1 => Just(Target::MainWithWal),
        ]
    };
    prop_oneof![
        6 => (main(), byte_change_strategy()),
        3 => (main(), lengthen_strategy()),
        2 => (Just(Target::Wal), byte_change_strategy()),
        1 => (Just(Target::Shm), byte_change_strategy()),
    ]
}

proptest! {
    #![proptest_config(fixed_seed::cases(256))]

    #[test]
    fn after_damage_every_call_gives_an_answer_or_reports_damage_and_a_rebuild_works(
        (target, change) in damage_strategy(),
    ) {
        let sound = sound();
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("index.sqlite");
        let (mut main, mut wal, mut shm) =
            (sound.closed.clone(), sound.wal.clone(), sound.shm.clone());
        change.apply(match target {
            Target::Main | Target::MainWithWal => &mut main,
            Target::Wal => &mut wal,
            Target::Shm => &mut shm,
        });
        fs::write(&path, &main).expect("write db");
        if target != Target::Main {
            fs::write(beside(&path, "-wal"), &wal).expect("write wal");
            fs::write(beside(&path, "-shm"), &shm).expect("write shm");
        }

        let opened = VaultDb::open_or_recreate(&path);
        let (mut db, state) = match opened {
            Ok(opened) => opened,
            Err(error) => return Err(TestCaseError::fail(format!("{error:?}"))),
        };
        if state != OpenState::Ready {
            prop_assert!(matches!(target, Target::Main | Target::MainWithWal));
            assert_empty_and_working(&mut db);
            return Ok(());
        }

        let reads = ask_every_read(&db, ALL);
        let history = &sound.reads_after_each_commit;
        match target {
            Target::Main | Target::MainWithWal => {}
            Target::Wal => prop_assert!(history.contains(&values(&reads))),
            Target::Shm => prop_assert_eq!(Some(&values(&reads)), history.last()),
        }
        let answers = reads.into_iter().chain(ask_every_write(&mut db));
        let mut damaged = false;
        for (call, result) in answers {
            match result {
                Ok(_) => {}
                Err(DbError::InvalidStoredData { .. }) => damaged = true,
                Err(error) => {
                    prop_assert!(is_reported_damage(&call, &error, &path), "{call}: {error:?}");
                    damaged = true;
                }
            }
        }
        drop(db);
        if damaged {
            let (mut db, state) = VaultDb::recreate(&path).expect("recreate");
            prop_assert_eq!(state, OpenState::Fresh);
            assert_empty_and_working(&mut db);
        }
    }
}

fn check_header_byte(path: &Path, at: usize, value: u8, with_writes: bool) {
    let sound = sound();
    for suffix in ["-wal", "-shm"] {
        let _ = fs::remove_file(beside(path, suffix));
    }
    let mut bytes = sound.closed.clone();
    bytes[at] = value;
    fs::write(path, &bytes).expect("write db");
    let assert_damage = |call: &str, error: &DbError| {
        assert!(
            is_reported_damage(call, error, path),
            "{call} after header byte {at} became {value}: {error:?}"
        );
    };
    match VaultDb::open(path) {
        Ok((mut db, OpenState::Ready)) => {
            let answers = ask_every_read(&db, 0..1);
            for ((call, result), (_, expected)) in answers.iter().zip(&sound.reads_of_note_0) {
                match result {
                    Ok(answer) => assert_eq!(answer, expected, "{call}, byte {at} = {value}"),
                    Err(error) => assert_damage(call, error),
                }
            }
            if with_writes {
                for (call, result) in ask_every_write(&mut db) {
                    if let Err(error) = result {
                        assert_damage(&call, &error);
                    }
                }
            }
        }
        Ok((db, state)) => {
            let previous_version = i32::from_be_bytes([bytes[60], bytes[61], bytes[62], bytes[63]]);
            assert_ne!(previous_version, SCHEMA_VERSION);
            assert_eq!(state, OpenState::Recreated { previous_version });
            assert_eq!(db.all_file_metas().expect("metas"), []);
        }
        Err(error) => {
            assert_damage("open", &error);
            if with_writes {
                let (mut db, state) = VaultDb::open_or_recreate(path).expect("rebuilds");
                let previous_version = 0;
                assert_eq!(state, OpenState::Recreated { previous_version });
                assert_empty_and_working(&mut db);
                drop(db);
                let (_, state) = VaultDb::open_or_recreate(path).expect("opens again");
                assert_eq!(state, OpenState::Ready);
            }
        }
    }
}

fn check_header(
    is_checked: impl Fn(usize, u8) -> bool + Sync,
    has_writes: impl Fn(u8) -> bool + Sync,
) {
    let next = AtomicUsize::new(0);
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                let dir = tempfile::tempdir().expect("tempdir");
                let path = dir.path().join("index.sqlite");
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    if at >= 100 {
                        break;
                    }
                    for change in (1..=255).filter(|change| is_checked(at, *change)) {
                        let value = sound().closed[at] ^ change;
                        check_header_byte(&path, at, value, has_writes(change));
                    }
                }
            });
        }
    });
}

#[test]
fn a_changed_header_byte_is_harmless_or_reported_as_damage() {
    let format_versions = [18, 19, 47];
    let sampled = |change| matches!(change, 0x01 | 0x80 | 0xff);
    check_header(
        |at, change| format_versions.contains(&at) || sampled(change),
        sampled,
    );
}

#[test]
#[ignore = "all 25,500 changes take minutes"]
fn every_changed_header_byte_is_harmless_or_reported_as_damage() {
    check_header(|_, _| true, |_| true);
}

#[test]
fn a_rebuild_for_another_version_does_not_keep_a_damaged_header() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    let mut bytes = sound().closed.clone();
    bytes[63] = 99;
    bytes[67] = 1;
    fs::write(&path, bytes).expect("write db");
    let (mut db, _) = VaultDb::open_or_recreate(&path).expect("rebuilds");
    assert_empty_and_working(&mut db);
}

fn replace_all(bytes: &mut [u8], from: &str, to: &str) {
    assert_eq!(from.len(), to.len());
    let found: Vec<usize> = (0..bytes.len())
        .filter(|at| bytes[*at..].starts_with(from.as_bytes()))
        .collect();
    assert!(!found.is_empty(), "{from:?} is not in the file");
    for at in found {
        bytes[at..][..to.len()].copy_from_slice(to.as_bytes());
    }
}

fn root_page(name: &str) -> usize {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    fs::write(&path, &sound().closed).expect("write db");
    let number: i64 = Connection::open(&path)
        .and_then(|conn| {
            let sql = "SELECT rootpage FROM sqlite_master WHERE name = ?1";
            conn.query_row(sql, [name], |row| row.get(0))
        })
        .expect("root page");
    (number as usize - 1) * PAGE
}

#[test]
fn damage_that_sqlite_takes_for_a_mistake_in_the_call_is_reported_as_damage() {
    use rusqlite::ffi::{SQLITE_CONSTRAINT, SQLITE_ERROR, SQLITE_NOMEM, SQLITE_TOOBIG};
    let changed_bytes = |from: &str, to: &str| {
        let mut bytes = sound().closed.clone();
        replace_all(&mut bytes, from, to);
        bytes
    };
    let index_version_lost = {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("index.sqlite");
        fs::write(&path, &sound().closed).expect("write db");
        Connection::open(&path)
            .and_then(|conn| conn.execute("UPDATE fts_notes_config SET v = 0", []))
            .expect("change the stored version of the search index");
        fs::read(&path).expect("read db")
    };
    let lengthened = |root: &str, what: Lengthened, len: u64| {
        let mut bytes = sound().closed.clone();
        let cell = cells_of_page(&bytes, root_page(root))[0];
        lengthen(&mut bytes, cell, &what, len);
        bytes
    };
    for (bytes, expected) in [
        (
            lengthened("idx_tasks_open", Lengthened::Cell, 3_000_000_000),
            SQLITE_NOMEM,
        ),
        (
            lengthened("tasks", Lengthened::CellAndLastColumn, 1_100_000_000),
            SQLITE_TOOBIG,
        ),
        (
            changed_bytes("inode INTEGER", "inodf INTEGER"),
            SQLITE_ERROR,
        ),
        (changed_bytes("'unicode61'", "'unicode62'"), SQLITE_ERROR),
        (
            changed_bytes("bom_len IN (0", "bom_len IN (1"),
            SQLITE_CONSTRAINT,
        ),
        (index_version_lost, SQLITE_ERROR),
    ] {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("index.sqlite");
        fs::write(&path, bytes).expect("write db");
        let (mut db, state) = VaultDb::open(&path).expect("the schema still parses");
        assert_eq!(state, OpenState::Ready);
        let mut codes = Vec::new();
        let answers = ask_every_read(&db, ALL)
            .into_iter()
            .chain(ask_every_write(&mut db));
        for (call, result) in answers {
            let Err(error) = result else { continue };
            assert!(
                is_reported_damage(&call, &error, &path),
                "{call}: {error:?}"
            );
            if let DbError::Corrupt { source, .. } = error {
                codes.extend(code_of(&source));
            }
        }
        assert!(codes.contains(&expected), "{codes:?}");
    }
}

#[test]
fn a_schema_that_sqlite_cannot_read_or_drop_is_rebuilt() {
    let change = |damage: &dyn Fn(&mut Vec<u8>)| {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("index.sqlite");
        let mut bytes = sound().closed.clone();
        damage(&mut bytes);
        fs::write(&path, bytes).expect("write db");
        let (mut db, state) = VaultDb::open_or_recreate(&path).expect("rebuilds");
        assert_ne!(state, OpenState::Ready);
        assert_empty_and_working(&mut db);
    };
    change(&|bytes| {
        let schema_row = (0..bytes.len() / PAGE)
            .flat_map(|page| cells_of_page(bytes, page * PAGE))
            .find(|(cell, _)| {
                bytes[*cell..*cell + 30]
                    .windows(13)
                    .any(|w| w == b"tabletagstags")
            })
            .expect("a schema row");
        lengthen(
            bytes,
            schema_row,
            &Lengthened::CellAndLastColumn,
            1_100_000_000,
        );
    });
    change(&|bytes| {
        bytes[63] = 99;
        replace_all(bytes, "USING fts5(", "USING ftsX(");
    });
    change(&|bytes| {
        bytes[63] = 99;
        replace_all(bytes, "tabletagstags", "tablXtagstags");
    });
}

#[test]
fn a_stored_text_that_is_not_utf8_is_reported_as_damage() {
    let file = SoundFile::new();
    let mut bytes = sound().closed.clone();
    let at = cells_of_page(&bytes, root_page("aliases"))
        .into_iter()
        .find_map(|(cell, _)| (cell..cell + 20).find(|at| bytes[*at..].starts_with(b"alias 0")))
        .expect("the alias of the first note");
    bytes[at] = 0xff;
    fs::write(&file.path, bytes).expect("write db");
    let (db, _) = VaultDb::open(&file.path).expect("open");
    let error = db.aliases_for(1).expect_err("not UTF-8");
    assert!(
        is_reported_damage("aliases_for", &error, &file.path),
        "{error:?}"
    );
}

#[test]
fn an_index_that_disagrees_with_its_table_is_damage_when_it_breaks_a_call() {
    let file = SoundFile::new();
    let index = "idx_files_folded_path";
    let raw = Connection::open(&file.path).expect("open");
    raw.execute_batch(&format!(
        "CREATE TABLE kept AS SELECT * FROM sqlite_master WHERE name = '{index}';
         PRAGMA writable_schema = ON;
         DELETE FROM sqlite_master WHERE name = '{index}';"
    ))
    .expect("hide the index");
    drop(raw);
    Connection::open(&file.path)
        .and_then(|raw| {
            raw.execute_batch(
                "PRAGMA foreign_keys = OFF;
                 UPDATE files SET id = 77 WHERE id = 5;
                 PRAGMA writable_schema = ON;
                 INSERT INTO sqlite_master SELECT * FROM kept;
                 DROP TABLE kept;",
            )
        })
        .expect("change the table behind the index");

    let (mut db, state) = VaultDb::open(&file.path).expect("open");
    assert_eq!(state, OpenState::Ready);
    db.check_integrity()
        .expect("a quick check does not compare an index with its table");
    match db.upsert_file(&note(3, 2)).expect_err("links to note 4") {
        DbError::Corrupt { source, .. } => {
            assert_eq!(code_of(&source), Some(rusqlite::ffi::SQLITE_CONSTRAINT));
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_database_changed_by_a_newer_version_of_the_app_is_not_damaged() {
    let file = SoundFile::new();
    let (mut db, _) = VaultDb::open(&file.path).expect("open");
    let newer = Connection::open(&file.path).expect("open");
    newer
        .execute_batch(
            "BEGIN;
             ALTER TABLE files RENAME COLUMN inode TO node;
             PRAGMA user_version = 2;
             COMMIT;",
        )
        .expect("change the schema");
    let read = db.all_file_metas().expect_err("no such column");
    assert_eq!(own_code(read), rusqlite::ffi::SQLITE_ERROR);
    let write = db.upsert_file(&note(1, 1)).expect_err("no such column");
    assert_eq!(own_code(write), rusqlite::ffi::SQLITE_ERROR);
}

#[test]
fn an_index_that_another_program_creates_at_the_same_time_is_kept() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (whole, path) = (dir.path().join("whole"), dir.path().join("index.sqlite"));
    fs::write(&whole, &sound().closed).expect("write db");
    let other = Connection::open(&path).expect("open");
    let schema = Connection::open(&whole)
        .and_then(|whole| {
            let sql = "SELECT group_concat(sql, ';') FROM sqlite_master
                       WHERE name NOT LIKE 'sqlite_%' AND name NOT LIKE 'fts_notes_%'";
            whole.query_row(sql, [], |row| row.get::<_, String>(0))
        })
        .expect("schema");
    other
        .execute_batch(&format!(
            "PRAGMA journal_mode = WAL; BEGIN IMMEDIATE; {schema}; PRAGMA user_version = 1;
             INSERT INTO file_versions VALUES ('kept', 'a', 'b', 1);"
        ))
        .expect("create the index");
    let opened = thread::scope(|scope| {
        let opening = scope.spawn(|| VaultDb::open_or_recreate(&path).map(|(_, state)| state));
        thread::sleep(Duration::from_millis(300));
        other.execute_batch("COMMIT").expect("commit");
        opening.join().expect("no panic")
    });
    assert_eq!(opened.expect("sees the new index"), OpenState::Ready);
    let (db, state) = VaultDb::open_or_recreate(&path).expect("opens");
    assert_eq!(state, OpenState::Ready);
    assert_eq!(db.list_file_versions("kept").expect("versions").len(), 1);
}

fn code_of(error: &rusqlite::Error) -> Option<i32> {
    match error {
        rusqlite::Error::SqliteFailure(error, _) | rusqlite::Error::SqlInputError { error, .. } => {
            Some(error.extended_code & 0xff)
        }
        _ => None,
    }
}

fn own_code(error: DbError) -> i32 {
    match error {
        DbError::Sqlite(source) => code_of(&source).expect("an error of SQLite itself"),
        other => panic!("{other:?}"),
    }
}

struct Mode {
    path: PathBuf,
    before: Permissions,
}

impl Mode {
    fn set(path: &Path, mode: u32) -> Mode {
        let before = fs::metadata(path).expect("metadata").permissions();
        fs::set_permissions(path, Permissions::from_mode(mode)).expect("set mode");
        Mode {
            path: path.to_path_buf(),
            before,
        }
    }
}

impl Drop for Mode {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.path, self.before.clone());
    }
}

struct SoundFile {
    _dir: tempfile::TempDir,
    folder: PathBuf,
    path: PathBuf,
}

impl SoundFile {
    fn new() -> SoundFile {
        let dir = tempfile::tempdir().expect("tempdir");
        let folder = dir.path().join("cache");
        fs::create_dir(&folder).expect("create folder");
        let path = folder.join("index.sqlite");
        fs::write(&path, &sound().closed).expect("write db");
        SoundFile {
            _dir: dir,
            folder,
            path,
        }
    }

    fn assert_kept(&self) {
        assert!(
            fs::read(&self.path).expect("read db") == sound().closed,
            "the database file changed"
        );
        let (db, state) = VaultDb::open_or_recreate(&self.path).expect("opens afterwards");
        assert_eq!(state, OpenState::Ready);
        assert_eq!(
            values(&ask_every_read(&db, ALL)),
            sound().reads_after_each_commit[0]
        );
    }
}

#[test]
fn a_locked_database_is_kept_and_reported_as_busy() {
    let file = SoundFile::new();
    let other = Connection::open(&file.path).expect("open");
    other
        .execute_batch("PRAGMA locking_mode = EXCLUSIVE; BEGIN EXCLUSIVE;")
        .expect("lock");
    let error = VaultDb::open_or_recreate(&file.path)
        .err()
        .expect("locked by another connection");
    assert_eq!(own_code(error), rusqlite::ffi::SQLITE_BUSY);
    drop(other);
    file.assert_kept();
}

#[test]
fn a_write_while_another_connection_writes_is_reported_as_busy() {
    let file = SoundFile::new();
    let (mut db, _) = VaultDb::open(&file.path).expect("open");
    db.connection()
        .busy_timeout(Duration::ZERO)
        .expect("busy_timeout");
    let other = Connection::open(&file.path).expect("open");
    other.execute_batch("BEGIN IMMEDIATE;").expect("lock");
    for (call, result) in ask_every_write(&mut db) {
        match (call.as_str(), result) {
            ("check_integrity", result) => drop(result.expect("reads are not blocked")),
            (_, result) => assert_eq!(
                own_code(result.expect_err(&call)),
                rusqlite::ffi::SQLITE_BUSY
            ),
        }
    }
    drop((db, other));
    file.assert_kept();
}

#[test]
fn a_full_disk_and_wrong_calls_are_not_reported_as_damage() {
    use rusqlite::ffi::{SQLITE_CONSTRAINT, SQLITE_ERROR, SQLITE_FULL};
    let file = SoundFile::new();
    let (mut db, _) = VaultDb::open(&file.path).expect("open");
    let mut large = note(NOTES, 0);
    large.body = "word ".repeat(20_000);
    for (setting, undo, expected) in [
        (
            "PRAGMA max_page_count = 1",
            "PRAGMA max_page_count = 1000000",
            SQLITE_FULL,
        ),
        ("BEGIN", "ROLLBACK", SQLITE_ERROR),
        (
            "CREATE TEMP TRIGGER no BEFORE INSERT ON files
             BEGIN SELECT RAISE(ABORT, 'no'); END",
            "DROP TRIGGER no",
            SQLITE_CONSTRAINT,
        ),
    ] {
        db.connection().execute_batch(setting).expect("set");
        let error = db.upsert_file(&large).expect_err(setting);
        assert_eq!(own_code(error), expected, "{setting}");
        db.connection().execute_batch(undo).expect("undo");
    }
    large.bom_len = 1;
    let error = db.upsert_file(&large).expect_err("no such bom");
    assert!(matches!(error, DbError::InvalidInput { .. }), "{error:?}");
    drop(db);
    file.assert_kept();
}

#[test]
fn missing_permissions_are_kept_apart_from_damage() {
    use rusqlite::ffi::{SQLITE_CANTOPEN, SQLITE_READONLY};
    let file = SoundFile::new();

    let read_only = Mode::set(&file.path, 0o444);
    assert!(
        OpenOptions::new().append(true).open(&file.path).is_err(),
        "run this test as a normal user: root can write to a read-only file"
    );
    let (mut db, state) = VaultDb::open_or_recreate(&file.path).expect("can still be read");
    assert_eq!(state, OpenState::Ready);
    assert_eq!(
        values(&ask_every_read(&db, ALL)),
        sound().reads_after_each_commit[0]
    );
    for (call, result) in ask_every_write(&mut db) {
        match (call.as_str(), result) {
            ("check_integrity", result) => drop(result.expect("sound")),
            ("delete_file", Ok(deleted)) => assert_eq!(deleted, "false"),
            (_, result) => assert_eq!(own_code(result.expect_err(&call)), SQLITE_READONLY),
        }
    }
    drop((db, read_only));
    file.assert_kept();

    for (path, mode, expected) in [
        (&file.path, 0o000, SQLITE_CANTOPEN),
        (&file.folder, 0o555, SQLITE_READONLY),
    ] {
        for suffix in ["-wal", "-shm"] {
            let _ = fs::remove_file(beside(&file.path, suffix));
        }
        let changed = Mode::set(path, mode);
        let error = VaultDb::open_or_recreate(&file.path)
            .err()
            .expect("no permission");
        assert_eq!(own_code(error), expected, "{path:?}");
        drop(changed);
        file.assert_kept();
    }
}

#[test]
fn a_database_of_another_version_is_kept_when_it_cannot_be_rebuilt() {
    let file = SoundFile::new();
    let mut bytes = sound().closed.clone();
    bytes[63] = 99;
    fs::write(&file.path, &bytes).expect("write db");
    let _read_only = Mode::set(&file.path, 0o444);
    assert!(
        OpenOptions::new().append(true).open(&file.path).is_err(),
        "run this test as a normal user: root can write to a read-only file"
    );
    let error = VaultDb::open_or_recreate(&file.path)
        .err()
        .expect("read-only");
    assert_eq!(own_code(error), rusqlite::ffi::SQLITE_READONLY);
    assert!(fs::read(&file.path).expect("read db") == bytes);
}

#[test]
fn a_file_that_cannot_be_read_is_not_reported_as_damaged() {
    for unreadable in ["", "-wal"] {
        let file = SoundFile::new();
        let mut bytes = sound().closed.clone();
        bytes[root_page("aliases")..][..PAGE].fill(0xff);
        fs::write(&file.path, bytes).expect("write db");
        let (mut db, _) = VaultDb::open(&file.path).expect("open");
        db.set_file_stale(&path_of(0), true).expect("starts a WAL");
        let error = db.aliases_for(1).expect_err("damaged");
        assert!(matches!(error, DbError::Corrupt { .. }), "{error:?}");

        let path = beside(&file.path, unreadable);
        let _mode = Mode::set(&path, 0o000);
        assert!(
            fs::read(&path).is_err(),
            "run this test as a normal user: root can read every file"
        );
        let error = db.aliases_for(1).expect_err("damaged and unreadable");
        assert!(
            matches!(&error, DbError::Io { path: reported, .. } if *reported == path),
            "{error:?}"
        );
    }
}

#[test]
fn a_damaged_database_that_cannot_be_deleted_is_left_as_it_was() {
    let file = SoundFile::new();
    let mut bytes = sound().closed.clone();
    bytes[0] ^= 1;
    fs::write(&file.path, &bytes).expect("write db");
    let read_only = Mode::set(&file.folder, 0o555);
    assert!(
        fs::write(file.folder.join("probe"), "").is_err(),
        "run this test as a normal user: root can write to a read-only folder"
    );
    let error = VaultDb::open_or_recreate(&file.path)
        .err()
        .expect("cannot delete the file");
    assert!(matches!(error, DbError::Io { .. }), "{error:?}");
    drop(read_only);
    assert!(fs::read(&file.path).expect("read db") == bytes);
}

#[test]
fn a_folder_in_place_of_the_database_is_kept_with_its_contents() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    fs::create_dir(&path).expect("create folder");
    fs::write(path.join("inside"), "kept").expect("write");
    let error = VaultDb::open_or_recreate(&path).err().expect("a folder");
    assert_eq!(own_code(error), rusqlite::ffi::SQLITE_CANTOPEN);
    assert_eq!(fs::read(path.join("inside")).expect("read"), b"kept");
}
