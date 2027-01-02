use std::collections::BTreeSet;
use std::fmt::Debug;
use std::fs::{self, OpenOptions, Permissions};
use std::io::Write;
use std::num::NonZeroU32;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::thread;
use std::time::Duration;

use anthology_vault::agenda::{Priority, TaskState};
use anthology_vault::dates::{Interval, RepeatRule, Unit};
use anthology_vault::db::{
    DbError, FileRecord, FileVersion, LinkRecord, OpenState, SCHEMA_VERSION, TagRecord, TagSource,
    TaskRecord, VaultDb,
};
use anthology_vault::disk_guard::DiskHash;
use anthology_vault::index::{self, Content, Env, Kind, Meta, Msg, Name, Parsed, View, store};
use anthology_vault::repeat::TaskDates;
use jiff::civil::date;
use proptest::prelude::*;
use proptest::sample::Index;
use rusqlite::Connection;
use rusqlite::ffi::{
    self, SQLITE_BUSY, SQLITE_CANTOPEN, SQLITE_CONSTRAINT, SQLITE_ERROR, SQLITE_FULL, SQLITE_IOERR,
    SQLITE_LOCKED, SQLITE_NOMEM, SQLITE_PERM, SQLITE_PROTOCOL, SQLITE_READONLY, SQLITE_TOOBIG,
};

#[path = "support/image.rs"]
mod image;

use image::Image;

const NOTES: usize = 9;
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
        restore_point: false,
    }
}

struct Lines;

fn split(text: &[u8]) -> index::Path {
    text.split(|&b| b == b'/').map(Name::from).collect()
}

impl Env for Lines {
    type Task = ();

    fn fold(&self, name: &[u8]) -> Name {
        Name::from(name.to_ascii_lowercase())
    }

    fn hidden(&self, name: &[u8]) -> bool {
        name.first() == Some(&b'.')
    }

    fn note(&self, name: &[u8]) -> bool {
        name.ends_with(b".md")
    }

    fn parse(&self, content: &[u8]) -> Parsed<()> {
        Parsed {
            links: content
                .split(|&b| b == b'\n')
                .filter_map(|line| line.strip_prefix(b"->"))
                .map(index::Link::from)
                .collect(),
            tasks: Vec::new(),
        }
    }

    fn link_key(&self, _: &index::Path, link: &[u8]) -> index::Path {
        split(&link.to_ascii_lowercase())
    }

    fn resolve(
        &self,
        _: &index::Path,
        link: &[u8],
        candidates: &[index::Path],
    ) -> Option<index::Path> {
        let exact = split(link);
        if candidates.contains(&exact) {
            Some(exact)
        } else {
            candidates.iter().min().cloned()
        }
    }
}

struct Files(Vec<(index::Path, Meta, Content)>);

impl View for Files {
    fn read(&self, p: &index::Path, expected: &Meta) -> Option<Content> {
        self.0
            .iter()
            .find(|f| &f.0 == p)
            .filter(|f| &f.1 == expected)
            .map(|f| f.2.clone())
    }
}

fn save_an_index(db: &mut VaultDb) {
    let meta = |ino: u64, kind: Kind| Meta {
        ino,
        kind,
        size: 9,
        mtime_ns: 1_700_000_000_000_000_000,
        ctime_ns: 1_700_000_000_000_000_001,
        online_only: false,
    };
    let files = Files(vec![
        (
            split(b"a.md"),
            meta(1, Kind::File),
            Content::from(&b"->b.md\n->d/c.md\n"[..]),
        ),
        (
            split(b"b.md"),
            meta(2, Kind::File),
            Content::from(&b"->A.md\n"[..]),
        ),
        (split(b"d"), meta(3, Kind::Dir), Content::from(&b""[..])),
        (
            split(b"d/c.md"),
            meta(4, Kind::File),
            Content::from(&b"->x.md\n"[..]),
        ),
    ]);
    let msg = Msg::Startup {
        table: files.0.iter().map(|f| (f.0.clone(), f.1)).collect(),
        unreadable: vec![split(b"e"), split(b"f")],
    };
    let mut index = index::Index::new();
    let out = index.step(&Lines, &files, &msg, 1_800_000_000_000_000_000);
    store::save(db, &mut index, &out.writes).expect("save the index");
}

fn index_state(db: &VaultDb) -> Result<String, DbError> {
    store::load(db, &Lines).map(|i| {
        format!(
            "{:?} {:?} {:?} {:?} {:?}",
            i.files().collect::<Vec<_>>(),
            i.folders().collect::<Vec<_>>(),
            i.unreadable(),
            i.ordered_memory(),
            i.rows().collect::<Vec<_>>()
        )
    })
}

type Answers = Vec<(String, Result<String, DbError>)>;

fn answer<T: Debug>(answers: &mut Answers, call: &str, result: Result<T, DbError>) {
    answers.push((call.to_owned(), result.map(|value| format!("{value:?}"))));
}

fn ask_every_read(db: &VaultDb) -> Answers {
    let mut all = Answers::new();
    answer(&mut all, "schema_version", db.schema_version());
    answer(&mut all, "all_file_metas", db.all_file_metas());
    answer(&mut all, "load_open_tasks", db.load_open_tasks());
    answer(&mut all, "index_load", index_state(db));
    for query in ["payload", "lorem ipsum", "shared", "word2 revision0"] {
        answer(&mut all, "search_fts", db.search_fts(query, 20));
    }
    answer(&mut all, "indexed_version_tip", db.indexed_version_tip());
    for i in 0..NOTES + 1 {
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
    let recorded = db.record_commit_versions(&[version(5)], Some("tip"), "newer");
    answer(&mut all, "record_commit_versions", recorded);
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
        db.record_commit_versions(&[], None, "tip").expect("tip");
        save_an_index(&mut db);
        db.connection()
            .execute_batch("PRAGMA wal_checkpoint(TRUNCATE);")
            .expect("checkpoint");
        let closed = fs::read(&path).expect("read db");

        let mut reads_after_each_commit = vec![values(&ask_every_read(&db))];
        for i in 0..4 {
            db.upsert_file(&note(i, 1)).expect("upsert");
            reads_after_each_commit.push(values(&ask_every_read(&db)));
        }
        assert_eq!(fs::read(&path).expect("read db"), closed);

        let (mut empty, _) = VaultDb::open_in_memory().expect("in-memory");
        Sound {
            closed,
            wal: fs::read(beside(&path, "-wal")).expect("read wal"),
            shm: fs::read(beside(&path, "-shm")).expect("read shm"),
            reads_after_each_commit,
            empty_reads: values(&ask_every_read(&empty)),
            empty_writes: values(&ask_every_write(&mut empty)),
        }
    })
}

fn beside(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}

fn assert_empty_and_working(db: &mut VaultDb) {
    assert_eq!(values(&ask_every_read(db)), sound().empty_reads);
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

fn may_follow_damage(call: &str, error: &DbError) -> bool {
    match error {
        DbError::Corrupt { .. } | DbError::InvalidStoredData { .. } => true,
        DbError::IntegrityFailed { .. } => call == "check_integrity",
        DbError::Sqlite(source) => [SQLITE_NOMEM, SQLITE_READONLY].contains(&code_of(source)),
        DbError::InvalidInput { .. } | DbError::Io { .. } => false,
    }
}

fn check_damaged_file(target: Target, change: impl Fn(&mut Vec<u8>)) {
    let sound = sound();
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    let (mut main, mut wal, mut shm) = (sound.closed.clone(), sound.wal.clone(), sound.shm.clone());
    change(match target {
        Target::Main | Target::MainWithWal => &mut main,
        Target::Wal => &mut wal,
        Target::Shm => &mut shm,
    });
    fs::write(&path, &main).expect("write db");
    if target != Target::Main {
        fs::write(beside(&path, "-wal"), &wal).expect("write wal");
        fs::write(beside(&path, "-shm"), &shm).expect("write shm");
    }

    let mut may_recreate = true;
    match VaultDb::open_or_recreate(&path, &mut may_recreate) {
        Ok((mut db, state)) if !may_recreate => {
            assert!(matches!(target, Target::Main | Target::MainWithWal));
            let previous_version = 0;
            assert_eq!(state, OpenState::Recreated { previous_version });
            assert_empty_and_working(&mut db);
            return;
        }
        Ok((mut db, _)) => {
            let reads = ask_every_read(&db);
            match target {
                Target::Main | Target::MainWithWal => {}
                Target::Wal => assert!(sound.reads_after_each_commit.contains(&values(&reads))),
                Target::Shm => {
                    assert_eq!(Some(&values(&reads)), sound.reads_after_each_commit.last());
                }
            }
            for (call, result) in reads.into_iter().chain(ask_every_write(&mut db)) {
                if let Err(error) = result {
                    assert!(may_follow_damage(&call, &error), "{call}: {error:?}");
                }
            }
        }
        Err(error) => {
            assert!(!error.is_damage() && may_follow_damage("open", &error));
        }
    }
    let (mut db, state) = VaultDb::recreate(&path).expect("recreate");
    assert_eq!(state, OpenState::Fresh);
    assert_empty_and_working(&mut db);
}

proptest! {
    #![proptest_config(test_knobs::cases(256))]

    #[test]
    fn after_damage_every_call_answers_or_reports_a_known_cause_and_a_rebuild_works(
        (target, change) in damage_strategy(),
    ) {
        check_damaged_file(target, |bytes| change.apply(bytes));
    }
}

#[test]
fn any_changed_header_byte_leaves_an_index_that_works_or_can_be_rebuilt() {
    for at in 0..100 {
        for mask in [0x01, 0x80, 0xff] {
            check_damaged_file(Target::Main, |bytes| bytes[at] ^= mask);
            check_damaged_file(Target::Main, |bytes| {
                bytes[at] ^= mask;
                bytes[63] = 99;
            });
        }
    }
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
    let file = IndexFile::sound();
    let number: i64 = Connection::open(&file.path)
        .and_then(|conn| {
            let sql = "SELECT rootpage FROM sqlite_master WHERE name = ?1";
            conn.query_row(sql, [name], |row| row.get(0))
        })
        .expect("root page");
    (number as usize - 1) * PAGE
}

fn lengthened(root: &str, what: Lengthened, len: u64) -> IndexFile {
    let mut bytes = sound().closed.clone();
    let cell = cells_of_page(&bytes, root_page(root))[0];
    lengthen(&mut bytes, cell, &what, len);
    IndexFile::with(&bytes)
}

fn changed_text(from: &str, to: &str) -> IndexFile {
    let mut bytes = sound().closed.clone();
    replace_all(&mut bytes, from, to);
    IndexFile::with(&bytes)
}

fn changed_by(sql: &str) -> IndexFile {
    let file = IndexFile::sound();
    Connection::open(&file.path)
        .and_then(|conn| conn.execute_batch(sql))
        .expect(sql);
    file
}

#[test]
fn damage_that_sqlite_reports_under_another_code_is_damage() {
    let hidden_index = changed_by(
        "CREATE TABLE kept AS SELECT * FROM sqlite_master WHERE name = 'idx_files_folded_path';
         PRAGMA writable_schema = ON;
         DELETE FROM sqlite_master WHERE name = 'idx_files_folded_path';",
    );
    Connection::open(&hidden_index.path)
        .and_then(|conn| {
            conn.execute_batch(
                "PRAGMA foreign_keys = OFF;
                 UPDATE files SET id = 77 WHERE id = 5;
                 PRAGMA writable_schema = ON;
                 INSERT INTO sqlite_master SELECT * FROM kept;
                 DROP TABLE kept;",
            )
        })
        .expect("change the table behind the index");
    let last_column = Lengthened::CellAndLastColumn;
    for (file, expected) in [
        (
            lengthened("tasks", last_column, 1_100_000_000),
            SQLITE_TOOBIG,
        ),
        (changed_text("inode INTEGER", "inodf INTEGER"), SQLITE_ERROR),
        (changed_text("'unicode61'", "'unicode62'"), SQLITE_ERROR),
        (
            changed_text("bom_len IN (0", "bom_len IN (1"),
            SQLITE_CONSTRAINT,
        ),
        (
            changed_by("UPDATE fts_notes_config SET v = 0"),
            SQLITE_ERROR,
        ),
        (hidden_index, SQLITE_CONSTRAINT),
    ] {
        let (mut db, state) = VaultDb::open(&file.path).expect("the schema still parses");
        assert_eq!(state, OpenState::Ready);
        let mut codes = Vec::new();
        for (call, result) in ask_every_read(&db)
            .into_iter()
            .chain(ask_every_write(&mut db))
        {
            match result {
                Ok(_) => {}
                Err(DbError::Corrupt { source }) => codes.push(code_of(&source)),
                Err(error) => assert!(error.is_damage(), "{call}: {error:?}"),
            }
        }
        assert!(codes.contains(&expected), "{expected}: {codes:?}");
    }
}

#[test]
fn damage_that_looks_like_too_little_memory_is_kept_until_a_rebuild_is_asked_for() {
    let file = lengthened("idx_tasks_open", Lengthened::Cell, 3_000_000_000);
    let mut may_recreate = true;
    let (db, _) = VaultDb::open_or_recreate(&file.path, &mut may_recreate).expect("open");
    let error = db.load_open_tasks().expect_err("a cell of 3 GB");
    drop(db);
    assert_eq!(outside_code(&error), SQLITE_NOMEM);
    let returned = VaultDb::recreate_once(&file.path, error, &mut may_recreate).err();
    assert_eq!(outside_code(&returned.expect("kept")), SQLITE_NOMEM);
    assert!(may_recreate);
    let (mut db, _) = VaultDb::recreate(&file.path).expect("recreate");
    assert_empty_and_working(&mut db);
}

#[test]
fn an_unreadable_schema_is_rebuilt_at_open() {
    let mut long_schema_row = sound().closed.clone();
    let schema_row = (0..long_schema_row.len() / PAGE)
        .flat_map(|page| cells_of_page(&long_schema_row, page * PAGE))
        .find(|(cell, _)| {
            long_schema_row[*cell..*cell + 30]
                .windows(13)
                .any(|w| w == b"tabletagstags")
        })
        .expect("a schema row");
    let last_column = Lengthened::CellAndLastColumn;
    lengthen(
        &mut long_schema_row,
        schema_row,
        &last_column,
        1_100_000_000,
    );
    let mut unknown_format = sound().closed.clone();
    unknown_format[47] = 5;
    let mut without_version = unknown_format.clone();
    without_version[63] = 0;
    for bytes in [
        long_schema_row,
        unknown_format,
        without_version,
        b"not a database".to_vec(),
    ] {
        let file = IndexFile::with(&bytes);
        let mut may_recreate = false;
        let error = VaultDb::open_or_recreate(&file.path, &mut may_recreate).err();
        assert!(matches!(error, Some(DbError::Corrupt { .. })), "{error:?}");
        file.assert_holds(&bytes);

        may_recreate = true;
        let (mut db, state) =
            VaultDb::open_or_recreate(&file.path, &mut may_recreate).expect("rebuilds");
        let previous_version = 0;
        assert_eq!(state, OpenState::Recreated { previous_version });
        assert!(!may_recreate);
        assert_empty_and_working(&mut db);
    }
}

#[test]
fn an_index_of_another_version_is_replaced_and_never_called_damaged() {
    let edit_schema = |change: &str| {
        format!("PRAGMA writable_schema = ON; UPDATE sqlite_master SET sql = {change};")
    };
    for (change, format) in [
        ("".to_owned(), 4),
        (
            "ALTER TABLE files RENAME COLUMN inode TO node;".to_owned(),
            4,
        ),
        (
            "DROP INDEX idx_file_versions_path_ts;
             CREATE INDEX idx_file_versions_path_ts ON file_versions(path, timestamp);"
                .to_owned(),
            1,
        ),
        (
            edit_schema("replace(sql, 'unicode61', 'future') WHERE name = 'fts_notes'"),
            4,
        ),
        (
            edit_schema("replace(sql, 'USING fts5', 'USING fts9') WHERE name = 'fts_notes'"),
            4,
        ),
        (edit_schema("sql || ' FUTURE' WHERE name = 'aliases'"), 4),
        (edit_schema("sql, type = 'future' WHERE name = 'tags'"), 4),
        ("".to_owned(), 5),
    ] {
        let other = SCHEMA_VERSION + 1;
        let file = changed_by(&format!("{change} PRAGMA user_version = {other};"));
        let mut bytes = fs::read(&file.path).expect("read db");
        bytes[47] = format;
        fs::write(&file.path, bytes).expect("write db");
        let (mut db, state) = VaultDb::open(&file.path).expect(&change);
        assert_eq!(
            state,
            OpenState::Recreated {
                previous_version: other
            }
        );
        assert_empty_and_working(&mut db);
    }
}

#[test]
fn an_index_that_another_program_builds_at_the_same_time_is_kept() {
    let empty = "PRAGMA journal_mode = WAL;";
    let older = &format!("PRAGMA user_version = {};", SCHEMA_VERSION + 1);
    for (bytes, before) in [(&Vec::new(), empty), (&sound().closed, older)] {
        let file = IndexFile::with(bytes);
        let other = Connection::open(&file.path).expect("open");
        other.execute_batch(before).expect(before);
        let build = if bytes.is_empty() {
            let schema: String = Connection::open(&IndexFile::sound().path)
                .and_then(|conn| {
                    let sql = "SELECT group_concat(sql, ';') FROM sqlite_master
                               WHERE name NOT LIKE 'sqlite_%' AND name NOT LIKE 'fts_notes_%'";
                    conn.query_row(sql, [], |row| row.get(0))
                })
                .expect("schema");
            schema
        } else {
            String::new()
        };
        other
            .execute_batch(&format!(
                "BEGIN IMMEDIATE; {build}; PRAGMA user_version = {SCHEMA_VERSION};
                 INSERT INTO file_versions VALUES ('kept', 'a', 'b', 1, 0);"
            ))
            .expect("build the index");
        let mut may_recreate = true;
        let opened = thread::scope(|scope| {
            let opening = scope.spawn(|| VaultDb::open_or_recreate(&file.path, &mut may_recreate));
            thread::sleep(Duration::from_millis(300));
            other.execute_batch("COMMIT").expect("commit");
            opening.join().expect("no panic")
        });
        let (db, state) = opened.expect("sees the new index");
        assert_eq!(state, OpenState::Ready);
        assert_eq!(db.list_file_versions("kept").expect("versions").len(), 1);
    }
}

fn calls_that_return(table: &str, column: &str) -> &'static [&'static str] {
    match (table, column) {
        ("aliases" | "tags" | "tasks", "file_id")
        | ("links", "source_file_id")
        | ("file_versions", "path") => &[],
        ("files", "path") => &[
            "all_file_metas",
            "backlinks_by_id",
            "backlinks_for",
            "load_open_tasks",
            "tasks_for_file",
        ],
        ("files", "folded_path") => &[
            "all_file_metas",
            "backlinks_by_id",
            "backlinks_for",
            "file_by_path",
            "load_open_tasks",
            "tasks_for_file",
        ],
        ("files", _) => &["all_file_metas", "file_by_path"],
        ("aliases", _) => &["aliases_for"],
        ("links", "target_folded") => &["backlinks_by_id", "outbound_links"],
        ("links", "target_file_id") => &["backlinks_for", "outbound_links"],
        ("links", _) => &["backlinks_by_id", "backlinks_for", "outbound_links"],
        ("tags", _) => &["tags_for"],
        ("tasks", "status") => &["tasks_for_file"],
        ("tasks", _) => &["load_open_tasks", "tasks_for_file"],
        ("file_versions", _) => &["file_versions"],
        ("version_index", _) => &["indexed_version_tip"],
        ("fts_notes_content", "c0") => &["search_fts"],
        (index, _) if index.starts_with("index_") => &["index_load"],
        _ => panic!("say which calls return {table}.{column}"),
    }
}

fn check_nonsense(table: &str, column: &str, value: &str) {
    let what = format!("{table}.{column} = {value}");
    let file = changed_by(&format!(
        "PRAGMA foreign_keys = OFF;
         PRAGMA ignore_check_constraints = ON;
         UPDATE {table} SET {column} = {value} WHERE rowid = (SELECT min(rowid) FROM {table});"
    ));
    let (db, state) = VaultDb::open(&file.path).expect(&what);
    assert_eq!(state, OpenState::Ready);
    let mut reported = BTreeSet::new();
    for (call, result) in ask_every_read(&db) {
        if let Err(error) = result {
            assert!(error.is_damage(), "{what}, {call}: {error:?}");
            reported.insert(call);
        }
    }
    assert!(
        reported.iter().eq(calls_that_return(table, column)),
        "{what} is reported by {reported:?}"
    );
}

#[test]
fn every_call_that_returns_a_value_of_the_wrong_type_reports_damage() {
    let file = IndexFile::sound();
    let columns: Vec<(String, String, String)> = Connection::open(&file.path)
        .and_then(|conn| {
            conn.prepare(
                "SELECT m.name, c.name, c.type FROM sqlite_master m, pragma_table_info(m.name) c
                 WHERE m.type = 'table' AND m.name NOT LIKE 'fts_notes%' AND c.name <> 'id'",
            )?
            .query_map([], |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)))?
            .collect()
        })
        .expect("columns");
    assert!(!columns.is_empty());
    for (table, column, kind) in &columns {
        check_nonsense(table, column, "X'ff'");
        match kind.as_str() {
            "TEXT" => check_nonsense(table, column, "CAST(X'ff' AS TEXT)"),
            "INTEGER" => check_nonsense(table, column, "1.5"),
            _ => {}
        }
    }
    check_nonsense("fts_notes_content", "c0", "X'ff'");
}

#[test]
fn every_call_that_returns_a_value_that_makes_no_sense_reports_damage() {
    for (table, column, values) in [
        ("files", "disk_hash", &["zeroblob(31)", "zeroblob(33)"][..]),
        ("files", "size", &["-1"]),
        ("files", "bom_len", &["-1", "1", "259"]),
        ("files", "stale", &["-1", "2"]),
        ("links", "byte_start", &["-1", "byte_end + 1"]),
        ("links", "byte_end", &["-1", "byte_start - 1"]),
        ("tags", "source", &["'Inline'", "''"]),
        ("tags", "byte_start", &["NULL", "-1", "byte_end + 1"]),
        ("tags", "byte_end", &["NULL", "-1", "byte_start - 1"]),
        ("tasks", "byte_offset", &["-1"]),
        ("tasks", "line_hash", &["zeroblob(31)", "zeroblob(33)"]),
        ("tasks", "status", &["'Open'", "''"]),
        ("tasks", "sched", &["'2026-02-30'", "''"]),
        ("tasks", "due", &["'2026-9x-04'", "'2026-13-01'"]),
        ("tasks", "repeat_kind", &["NULL", "'Every'"]),
        ("tasks", "repeat_unit", &["NULL", "'x'"]),
        ("tasks", "repeat_count", &["NULL", "-1", "0", "4294967296"]),
        ("tasks", "priority", &["-1", "4"]),
        ("tasks", "flagged", &["-1", "2"]),
        ("tasks", "inline_tags", &["''", "'[1]'", "'{}'"]),
    ] {
        for value in values {
            check_nonsense(table, column, value);
        }
    }
}

#[test]
fn a_search_that_finds_a_note_without_a_body_reports_damage() {
    let file = changed_by("UPDATE fts_notes_content SET c2 = NULL WHERE id = 1;");
    let (db, state) = VaultDb::open(&file.path).expect("open");
    assert_eq!(state, OpenState::Ready);
    let error = db.search_fts("payload", 20).expect_err("no body");
    assert!(error.is_damage(), "{error:?}");
    let others = db.search_fts("word2", 20).expect("a note with its body");
    assert_eq!(others.len(), 1);
}

#[test]
fn a_note_whose_old_folded_path_is_unreadable_reports_damage_and_keeps_its_links() {
    let id = 1 + 3;
    let links = |db: &VaultDb| {
        let out = db.outbound_links(id).expect("outbound links");
        let into: Vec<Option<i64>> = db
            .connection()
            .prepare("SELECT target_file_id FROM links WHERE target_folded = ?1")
            .and_then(|mut stmt| stmt.query_map([folded(3)], |row| row.get(0))?.collect())
            .expect("links into the note");
        (out, into)
    };
    for value in ["X'ff'", "CAST(X'ff' AS TEXT)"] {
        let file = changed_by(&format!(
            "UPDATE files SET folded_path = {value} WHERE id = {id};"
        ));
        let (mut db, state) = VaultDb::open(&file.path).expect("open");
        assert_eq!(state, OpenState::Ready);
        let before = links(&db);
        assert_eq!(before.0.len(), 3);
        assert_eq!(before.1, [Some(id); 3]);
        let mut later = note(3, 1);
        later.links.clear();
        let error = db.upsert_file(&later).expect_err(value);
        assert!(error.is_damage(), "{value}: {error:?}");
        assert_eq!(links(&db), before, "{value}");
    }
}

const OUTSIDE: [i32; 9] = [
    SQLITE_PERM,
    SQLITE_BUSY,
    SQLITE_LOCKED,
    SQLITE_NOMEM,
    SQLITE_READONLY,
    SQLITE_IOERR,
    SQLITE_FULL,
    SQLITE_CANTOPEN,
    SQLITE_PROTOCOL,
];

#[test]
fn only_outside_causes_keep_their_own_error_and_every_unknown_code_is_damage() {
    for code in 0..=0xff {
        for extended in [code, code | 1 << 8, code | 33 << 8] {
            let failure = rusqlite::Error::SqliteFailure(ffi::Error::new(extended), None);
            match DbError::from(failure) {
                DbError::Sqlite(_) => assert!(OUTSIDE.contains(&code), "{extended}"),
                DbError::Corrupt { .. } => assert!(!OUTSIDE.contains(&code), "{extended}"),
                other => panic!("{extended}: {other:?}"),
            }
        }
    }
    for error in [
        rusqlite::Error::QueryReturnedNoRows,
        rusqlite::Error::IntegralValueOutOfRange(0, 1),
        rusqlite::Error::InvalidQuery,
    ] {
        assert!(DbError::from(error).is_damage());
    }
}

#[test]
fn a_mistake_in_our_own_code_costs_at_most_one_rebuild_per_launch() {
    let file = IndexFile::sound();
    let mut may_recreate = true;
    let nested_transaction = |db: &mut VaultDb| {
        db.connection().execute_batch("BEGIN").expect("begin");
        let error = db.upsert_file(&note(1, 1)).expect_err("nested");
        match &error {
            DbError::Corrupt { source } => assert_eq!(code_of(source), SQLITE_ERROR),
            other => panic!("{other:?}"),
        }
        error
    };

    let (mut db, state) = VaultDb::open_or_recreate(&file.path, &mut may_recreate).expect("open");
    assert_eq!(state, OpenState::Ready);
    let error = nested_transaction(&mut db);
    drop(db);
    let (mut db, state) =
        VaultDb::recreate_once(&file.path, error, &mut may_recreate).expect("the first time");
    let previous_version = 0;
    assert_eq!(state, OpenState::Recreated { previous_version });
    db.upsert_file(&note(0, 0)).expect("upsert");

    let error = nested_transaction(&mut db);
    drop(db);
    let error = VaultDb::recreate_once(&file.path, error, &mut may_recreate).err();
    assert!(matches!(error, Some(DbError::Corrupt { .. })), "{error:?}");
    let (db, state) = VaultDb::open_or_recreate(&file.path, &mut may_recreate).expect("open");
    assert_eq!(state, OpenState::Ready);
    assert_eq!(db.all_file_metas().expect("metas").len(), 1);
}

#[test]
fn a_rebuild_is_refused_for_everything_but_damage() {
    let file = IndexFile::sound();
    let mut may_recreate = true;
    let outside = OUTSIDE.map(|code| rusqlite::Error::SqliteFailure(ffi::Error::new(code), None));
    let others = [
        DbError::Io {
            path: file.path.clone(),
            source: std::io::Error::other("cannot be read"),
        },
        DbError::InvalidInput {
            message: "no such bom".to_owned(),
        },
    ];
    for error in outside.into_iter().map(DbError::from).chain(others) {
        let expected = error.to_string();
        let returned = VaultDb::recreate_once(&file.path, error, &mut may_recreate).err();
        assert_eq!(returned.expect("refused").to_string(), expected);
        assert!(may_recreate);
        file.assert_holds(&sound().closed);
    }
}

fn code_of(error: &rusqlite::Error) -> i32 {
    match error {
        rusqlite::Error::SqliteFailure(error, _) | rusqlite::Error::SqlInputError { error, .. } => {
            error.extended_code & 0xff
        }
        _ => 0,
    }
}

fn outside_code(error: &DbError) -> i32 {
    match error {
        DbError::Sqlite(source) => code_of(source),
        other => panic!("{other:?}"),
    }
}

fn open_code(path: &Path) -> i32 {
    let mut may_recreate = true;
    let error = VaultDb::open_or_recreate(path, &mut may_recreate).err();
    assert!(may_recreate);
    outside_code(&error.expect("cannot be opened"))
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

struct IndexFile {
    _dir: tempfile::TempDir,
    folder: PathBuf,
    path: PathBuf,
}

impl IndexFile {
    fn with(bytes: &[u8]) -> IndexFile {
        let dir = tempfile::tempdir().expect("tempdir");
        let folder = dir.path().join("cache");
        fs::create_dir(&folder).expect("create folder");
        let path = folder.join("index.sqlite");
        fs::write(&path, bytes).expect("write db");
        IndexFile {
            _dir: dir,
            folder,
            path,
        }
    }

    fn sound() -> IndexFile {
        IndexFile::with(&sound().closed)
    }

    fn assert_holds(&self, bytes: &[u8]) {
        assert!(fs::read(&self.path).expect("read db") == bytes);
    }
}

fn assert_answers_as_before(path: &Path) {
    let mut may_recreate = false;
    let (db, state) = VaultDb::open_or_recreate(path, &mut may_recreate).expect("opens afterwards");
    assert_eq!(state, OpenState::Ready);
    assert_eq!(
        values(&ask_every_read(&db)),
        sound().reads_after_each_commit[0]
    );
}

#[test]
fn a_locked_index_is_kept_and_reported_as_busy() {
    let file = IndexFile::sound();
    let other = Connection::open(&file.path).expect("open");
    other
        .execute_batch("PRAGMA locking_mode = EXCLUSIVE; BEGIN EXCLUSIVE;")
        .expect("lock");
    assert_eq!(open_code(&file.path), SQLITE_BUSY);
    drop(other);
    file.assert_holds(&sound().closed);
    assert_answers_as_before(&file.path);
}

#[test]
fn a_write_while_another_connection_writes_is_reported_as_busy() {
    let file = IndexFile::sound();
    let (mut db, _) = VaultDb::open(&file.path).expect("open");
    db.connection()
        .busy_timeout(Duration::ZERO)
        .expect("busy_timeout");
    let other = Connection::open(&file.path).expect("open");
    other.execute_batch("BEGIN IMMEDIATE;").expect("lock");
    for (call, result) in ask_every_write(&mut db) {
        match (call.as_str(), result) {
            ("check_integrity", result) => drop(result.expect("reads are not blocked")),
            (_, result) => assert_eq!(outside_code(&result.expect_err(&call)), SQLITE_BUSY),
        }
    }
    drop((db, other));
    assert_answers_as_before(&file.path);
}

#[test]
fn a_full_disk_is_reported_and_the_index_is_kept() {
    let base = tempfile::tempdir().expect("tempdir");
    let image = Image::attach(base.path(), "HFS+", "full");
    let path = image.mount.join("index.sqlite");
    let ballast = image.mount.join("ballast");
    fs::write(&path, &sound().closed).expect("write db");
    let (mut db, _) = VaultDb::open(&path).expect("open");
    let mut rest = fs::File::create(&ballast).expect("create");
    for size in [1 << 20, 1 << 12, 1] {
        while rest
            .write(&vec![0; size])
            .is_ok_and(|written| written == size)
        {}
    }
    let mut large = note(NOTES, 0);
    large.body = "word ".repeat(1 << 20);
    let error = db.upsert_file(&large).expect_err("no space");
    assert_eq!(outside_code(&error), SQLITE_FULL);
    drop((db, rest));
    fs::remove_file(&ballast).expect("free the space");
    assert_answers_as_before(&path);
}

#[test]
fn a_failed_read_is_reported_and_the_index_is_kept() {
    let file = IndexFile::sound();
    let journal = beside(&file.path, "-journal");
    fs::create_dir(&journal).expect("a folder cannot be read as a file");
    assert_eq!(open_code(&file.path), SQLITE_IOERR);
    fs::remove_dir(&journal).expect("remove");
    file.assert_holds(&sound().closed);
    assert_answers_as_before(&file.path);
}

#[test]
fn missing_permissions_are_reported_and_the_index_is_kept() {
    let file = IndexFile::sound();
    let read_only = Mode::set(&file.path, 0o444);
    assert!(
        OpenOptions::new().append(true).open(&file.path).is_err(),
        "run this test as a normal user: root can write to a read-only file"
    );
    let (mut db, state) = VaultDb::open(&file.path).expect("can still be read");
    assert_eq!(state, OpenState::Ready);
    for (call, result) in ask_every_write(&mut db) {
        match (call.as_str(), result) {
            ("check_integrity", result) => drop(result.expect("sound")),
            ("delete_file", Ok(deleted)) => assert_eq!(deleted, "false"),
            (_, result) => assert_eq!(outside_code(&result.expect_err(&call)), SQLITE_READONLY),
        }
    }
    drop((db, read_only));
    assert_answers_as_before(&file.path);

    for (path, mode, expected) in [
        (&file.path, 0o000, SQLITE_CANTOPEN),
        (&file.folder, 0o555, SQLITE_READONLY),
    ] {
        for suffix in ["-wal", "-shm"] {
            let _ = fs::remove_file(beside(&file.path, suffix));
        }
        let changed = Mode::set(path, mode);
        assert_eq!(open_code(&file.path), expected, "{path:?}");
        drop(changed);
        file.assert_holds(&sound().closed);
        assert_answers_as_before(&file.path);
    }
}

#[test]
fn an_index_that_cannot_be_read_is_rebuilt_only_on_request() {
    let file = IndexFile::sound();
    let _unreadable = Mode::set(&file.path, 0o000);
    assert_eq!(open_code(&file.path), SQLITE_CANTOPEN);
    let (mut db, state) = VaultDb::recreate(&file.path).expect("recreate");
    assert_eq!(state, OpenState::Fresh);
    assert_empty_and_working(&mut db);
}

#[test]
fn an_index_of_another_version_is_kept_when_it_cannot_be_replaced() {
    let mut bytes = sound().closed.clone();
    bytes[63] = 99;
    let file = IndexFile::with(&bytes);
    let _read_only = Mode::set(&file.path, 0o444);
    assert_eq!(open_code(&file.path), SQLITE_READONLY);
    file.assert_holds(&bytes);
}

#[test]
fn a_damaged_index_that_cannot_be_deleted_is_left_as_it_was() {
    let mut bytes = sound().closed.clone();
    bytes[0] ^= 1;
    let file = IndexFile::with(&bytes);
    let read_only = Mode::set(&file.folder, 0o555);
    let mut may_recreate = true;
    let error = VaultDb::open_or_recreate(&file.path, &mut may_recreate).err();
    assert!(matches!(error, Some(DbError::Io { .. })), "{error:?}");
    assert!(!may_recreate);
    drop(read_only);
    file.assert_holds(&bytes);
}

#[test]
fn a_folder_in_place_of_the_index_is_kept_with_its_contents() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("index.sqlite");
    fs::create_dir(&path).expect("create folder");
    fs::write(path.join("inside"), "kept").expect("write");
    assert_eq!(open_code(&path), SQLITE_CANTOPEN);
    assert_eq!(fs::read(path.join("inside")).expect("read"), b"kept");
}
