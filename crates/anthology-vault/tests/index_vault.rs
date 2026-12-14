use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path as FsPath, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anthology_vault::agenda::{Priority, TaskState};
use anthology_vault::dates::{Interval, RepeatRule, Unit, parse_date};
use anthology_vault::db::VaultDb;
use anthology_vault::index::feed::{Fed, Feed, floor, resolution_of, time_resolution};
use anthology_vault::index::files::Files;
use anthology_vault::index::vault::Vault;
use anthology_vault::index::{
    Content, Env, Event, Index, Kind, Meta, Msg, Name, Path, Report, View, Wrote, store,
};
use anthology_vault::links::Volume;
use anthology_vault::tasks::TaskLine;
use anthology_vault::watcher::disk::DiskView;
use anthology_vault::watcher::{
    Item, OwnWrite, Shadow, Touched, WatchBatch, WatchEvent, WatchMessage, Watcher,
    settle_under_root,
};

const CASELESS: Vault = Vault {
    volume: Volume {
        case_sensitive: false,
    },
};

fn p(s: &str) -> Path {
    if s.is_empty() {
        return Arc::from(Vec::new());
    }
    s.split('/').map(|n| Name::from(n.as_bytes())).collect()
}

fn show(path: &Path) -> String {
    path.iter()
        .map(|n| String::from_utf8_lossy(n).into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

fn tasks(text: &str) -> Vec<TaskLine> {
    CASELESS.parse(text.as_bytes()).tasks
}

fn date(s: &str) -> Option<jiff::civil::Date> {
    Some(parse_date(s).expect("a date"))
}

#[test]
fn a_task_line_maps_to_its_agenda_row() {
    let text =
        "# Plan\n\n  - [ ] !high Ship @sched(2026-12-08) it #work @due(2026-12-10) @foo(x)\n";
    let line = text.find("  - [ ]").expect("task line");
    assert_eq!(
        tasks(text),
        vec![TaskLine {
            byte_offset: line,
            state: TaskState::Open,
            priority: Some(Priority::High),
            dates: anthology_vault::repeat::TaskDates {
                sched: date("2026-12-08"),
                due: date("2026-12-10"),
            },
            repeat: None,
            invalid_tokens: 0,
            repeat_past_max: false,
            text: "Ship it #work @foo(x)".to_owned(),
        }]
    );
}

#[test]
fn every_state_is_recognised_and_only_list_tasks_count() {
    let text = "---\ntags: [a]\n---\n- [ ] open\n- [x] done\n- [-] gone\n- plain\n\n```\n- [ ] code\n```\n";
    let got: Vec<(TaskState, String)> =
        tasks(text).into_iter().map(|t| (t.state, t.text)).collect();
    assert_eq!(
        got,
        vec![
            (TaskState::Open, "open".to_owned()),
            (TaskState::Done, "done".to_owned()),
            (TaskState::Cancelled, "gone".to_owned()),
        ]
    );
}

#[test]
fn the_first_valid_token_counts_and_invalid_ones_are_counted() {
    let text = "- [ ] a @sched(fri) @sched(2026-12-08) @sched(2026-12-09) @every(0w) @every(2w) @after(1d) @due(2026-02-30)\n";
    let [t] = tasks(text).try_into().expect("one task");
    assert_eq!(t.dates.sched, date("2026-12-08"));
    assert_eq!(t.dates.due, None);
    assert_eq!(
        t.repeat,
        Some(RepeatRule::Every(Interval {
            count: std::num::NonZeroU32::new(2).expect("two"),
            unit: Unit::Week,
        }))
    );
    assert_eq!(t.invalid_tokens, 3);
    assert_eq!(t.text, "a");
}

#[test]
fn tokens_on_wrapped_lines_do_not_count() {
    let text = "- [ ] first line\n  @due(2026-12-08) !high\n";
    let [t] = tasks(text).try_into().expect("one task");
    assert_eq!(t.dates.due, None);
    assert_eq!(t.priority, None);
    assert_eq!(t.text, "first line");
}

#[test]
fn a_repeat_one_step_past_the_last_date_is_flagged() {
    let [far] = tasks("- [ ] a @sched(9999-12-31) @every(1d)\n")
        .try_into()
        .expect("one task");
    assert!(far.repeat_past_max);
    let [near] = tasks("- [ ] a @sched(9999-12-30) @every(1d)\n")
        .try_into()
        .expect("one task");
    assert!(!near.repeat_past_max);
    let [dateless] = tasks("- [ ] a @every(1d)\n").try_into().expect("one task");
    assert!(!dateless.repeat_past_max);
}

#[test]
fn offsets_are_line_starts_after_a_bom_and_keep_crlf_out_of_the_title() {
    let text = "\u{feff}a\r\n- [ ] one\r\n- [x] two @done(2026-12-01)\r\n";
    let got: Vec<(usize, String)> = CASELESS
        .parse(text.as_bytes())
        .tasks
        .into_iter()
        .map(|t| (t.byte_offset, t.text))
        .collect();
    assert_eq!(got, vec![(3, "one".to_owned()), (14, "two".to_owned())]);
}

#[test]
fn a_note_that_is_not_utf8_has_no_tasks_and_no_links() {
    let mut bytes = b"- [ ] a [x](b.md)\n".to_vec();
    bytes.push(0xff);
    let parsed = CASELESS.parse(&bytes);
    assert!(parsed.tasks.is_empty());
    assert!(parsed.links.is_empty());
}

#[test]
fn task_offsets_are_distinct_for_every_line_shape() {
    for text in [
        "- [ ] - [ ] a\n",
        "- - [ ] a\n- [ ] b\n  - [ ] c\n",
        "1. [ ] a\n2. [x] b\n",
        "> - [ ] quoted\n- [ ] after\n",
        "- [ ] a\n\n- [ ] a\n",
    ] {
        let offsets: Vec<usize> = tasks(text).iter().map(|t| t.byte_offset).collect();
        let distinct: BTreeSet<usize> = offsets.iter().copied().collect();
        assert_eq!(offsets.len(), distinct.len(), "{text:?}");
    }
}

#[test]
fn links_are_the_raw_targets_of_the_note() {
    let parsed = CASELESS.parse(b"[a](Other.md) and [b](<sub/My Note.md>) and <https://x.y>\n");
    let links: Vec<&[u8]> = parsed.links.iter().map(|l| &l[..]).collect();
    assert_eq!(links, vec![&b"Other.md"[..], b"sub/My Note.md"]);
}

#[test]
fn link_keys_fold_like_the_volume_and_resolve_by_exact_name_first() {
    let src = p("dir/Note.md");
    assert_eq!(
        CASELESS.link_key(&src, b"../Other.MD"),
        CASELESS.fold_path(&p("other.md"))
    );
    assert_eq!(CASELESS.link_key(&src, b"https://x.y"), p(""));
    assert_eq!(CASELESS.link_key(&src, b"../../out.md"), p(""));
    let both = [p("other.md"), p("OTHER.md")];
    assert_eq!(
        CASELESS.resolve(&src, b"../OTHER.md", &both),
        Some(p("OTHER.md"))
    );
    assert_eq!(
        CASELESS.resolve(&src, b"../Other.md", &both),
        Some(p("OTHER.md"))
    );
    assert_eq!(CASELESS.resolve(&src, b"../Other.md", &[]), None);
    let sensitive = Vault {
        volume: Volume {
            case_sensitive: true,
        },
    };
    assert_ne!(
        sensitive.link_key(&src, b"../Other.md"),
        sensitive.fold_path(&p("other.md"))
    );
}

#[test]
fn resolution_keeps_the_laws_the_model_assumes() {
    let names = [
        "a.md",
        "A.md",
        "b.md",
        "dir/a.md",
        "Dir/A.md",
        "straße.md",
        "STRASSE.md",
    ];
    let files: Vec<Path> = names.iter().map(|n| p(n)).collect();
    let links: [&[u8]; 8] = [
        b"a.md",
        b"A.MD",
        b"dir/a.md",
        b"DIR/a.md",
        b"strasse.md",
        b"Stra%C3%9Fe.md",
        b"missing.md",
        b"../x.md",
    ];
    for vault in [
        CASELESS,
        Vault {
            volume: Volume {
                case_sensitive: true,
            },
        },
    ] {
        for src in [p("n.md"), p("dir/n.md")] {
            for l in links {
                let key = vault.link_key(&src, l);
                let class: Vec<Path> = files
                    .iter()
                    .filter(|f| vault.fold_path(f) == key)
                    .cloned()
                    .collect();
                let got = vault.resolve(&src, l, &files);
                assert_eq!(got, vault.resolve(&src, l, &class), "{l:?}");
                if let Some(t) = got {
                    assert_eq!(vault.fold_path(&t), key, "{l:?}");
                }
            }
        }
    }
}

#[test]
fn hidden_names_and_notes_follow_the_spec() {
    assert!(CASELESS.hidden(b".obsidian"));
    assert!(CASELESS.hidden(b".gitignore"));
    assert!(!CASELESS.hidden(b"a.md"));
    assert!(CASELESS.note(b"README.MD"));
    assert!(CASELESS.note(b"a.Md"));
    assert!(!CASELESS.note(b"a.mdx"));
    assert!(!CASELESS.note(b"md"));
    assert!(!CASELESS.eligible(&p(".git/a.md")));
    assert!(!CASELESS.eligible(&p("sub/.hidden/a.md")));
    assert!(CASELESS.eligible(&p("sub/a.md")));
}

fn write(root: &FsPath, rel: &str, text: &str) {
    let at = root.join(rel);
    fs::create_dir_all(at.parent().expect("a parent")).expect("folders");
    fs::write(at, text).expect("write");
}

fn lstat(path: &FsPath) -> Meta {
    let view = DiskView::new(path.parent().expect("parent")).expect("view");
    let mut shadow = Shadow::new();
    let rel = PathBuf::from(path.file_name().expect("name"));
    settle_under_root(
        &mut shadow,
        &Touched {
            paths: [rel.clone()].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    *shadow.get(&rel).expect("listed")
}

#[test]
fn a_file_is_read_only_when_its_stat_is_the_one_the_table_has() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    let files = Files::new(&root);
    let m = lstat(&root.join("a.md"));
    assert_eq!(files.read(&p("a.md"), &m).as_deref(), Some(&b"one"[..]));
    let older = Meta {
        mtime_ns: m.mtime_ns - 1,
        ..m
    };
    assert_eq!(files.read(&p("a.md"), &older), None);
    assert_eq!(
        files.read(
            &p("a.md"),
            &Meta {
                online_only: true,
                ..m
            }
        ),
        None
    );
    assert_eq!(files.read(&p("b.md"), &m), None);
    assert_eq!(files.read(&p(""), &m), None);
}

#[test]
fn a_symlink_or_a_path_through_a_symlinked_folder_is_never_read() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "sub/a.md", "one");
    std::os::unix::fs::symlink("sub/a.md", root.join("link.md")).expect("symlink");
    std::os::unix::fs::symlink("sub", root.join("linked")).expect("symlink");
    let files = Files::new(&root);
    let real = lstat(&root.join("sub").join("a.md"));
    assert!(files.read(&p("sub/a.md"), &real).is_some());
    assert_eq!(files.read(&p("linked/a.md"), &real), None);
    assert_eq!(files.read(&p("link.md"), &real), None);
    let link = Meta {
        kind: Kind::Symlink,
        ..lstat(&root.join("link.md"))
    };
    assert_eq!(files.read(&p("link.md"), &link), None);
}

struct Asked<'a> {
    files: &'a Files,
    asked: RefCell<Vec<Path>>,
}

impl View for Asked<'_> {
    fn read(&self, path: &Path, expected: &Meta) -> Option<Content> {
        self.asked.borrow_mut().push(path.clone());
        self.files.read(path, expected)
    }
}

fn scanned(root: &FsPath) -> (Shadow, WatchBatch) {
    let view = DiskView::new(root).expect("view");
    let mut shadow = Shadow::new();
    let batch = settle_under_root(
        &mut shadow,
        &Touched {
            rescan: [PathBuf::new()].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("scanned");
    (shadow, batch)
}

fn cold(root: &FsPath) -> (Index, Vec<Path>, Vec<Path>) {
    let (shadow, batch) = scanned(root);
    let mut feed = Feed::new(CASELESS, 1);
    let msg = feed.startup(&shadow, &batch.unreadable);
    let files = Files::new(root);
    let asked = Asked {
        files: &files,
        asked: RefCell::new(Vec::new()),
    };
    let mut index = Index::new();
    let out = index.step(&CASELESS, &asked, &msg, i128::MAX);
    (index, out.reads, asked.asked.into_inner())
}

fn rows(index: &Index) -> BTreeMap<String, Option<String>> {
    index
        .rows()
        .map(|(path, row)| {
            (
                show(path),
                row.content
                    .as_ref()
                    .map(|c| String::from_utf8_lossy(c).into_owned()),
            )
        })
        .collect()
}

#[test]
fn a_real_folder_indexes_visible_notes_and_skips_hidden_git_and_symlinks() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "a");
    write(&root, "README.MD", "readme");
    write(&root, "sub/b.md", "[a](../a.md)");
    write(&root, "notes.txt", "not a note");
    write(&root, ".hidden.md", "hidden");
    write(&root, ".obsidian/c.md", "hidden folder");
    write(&root, "sub/.trash/d.md", "hidden below");
    write(&root, ".git/e.md", "git");
    write(&root, ".git/HEAD", "ref: refs/heads/main\n");
    std::os::unix::fs::symlink("a.md", root.join("link.md")).expect("symlink");
    std::os::unix::fs::symlink("sub", root.join("linked")).expect("symlink");
    let (index, reads, asked) = cold(&root);
    let expected: BTreeMap<String, Option<String>> = [
        ("README.MD", "readme"),
        ("a.md", "a"),
        ("sub/b.md", "[a](../a.md)"),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_owned(), Some(v.to_owned())))
    .collect();
    assert_eq!(rows(&index), expected);
    let asked: BTreeSet<String> = asked.iter().map(show).collect();
    let reads: BTreeSet<String> = reads.iter().map(show).collect();
    assert_eq!(asked, expected.keys().cloned().collect());
    assert_eq!(reads, asked);
    let b = index.row(&p("sub/b.md")).expect("row");
    assert_eq!(
        b.links,
        vec![(Content::from(&b"../a.md"[..]), Some(p("a.md")))]
    );
    assert!(index.files().all(|(path, _)| show(path) != ".git/e.md"));
    assert!(index.files().all(|(path, _)| show(path) != "link.md"));
}

#[test]
fn a_gitignore_is_never_read_and_the_notes_it_lists_are_indexed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, ".gitignore", "ignored.md\nsub/\n");
    write(&root, "ignored.md", "listed in gitignore");
    write(&root, "sub/also.md", "folder listed in gitignore");
    write(&root, ".git/info/exclude", "kept.md\n");
    write(&root, "kept.md", "listed in exclude");
    fs::set_permissions(root.join(".gitignore"), fs::Permissions::from_mode(0o000))
        .expect("lock the gitignore");
    let (index, _, asked) = cold(&root);
    fs::set_permissions(root.join(".gitignore"), fs::Permissions::from_mode(0o644))
        .expect("unlock the gitignore");
    assert_eq!(
        rows(&index).keys().cloned().collect::<Vec<_>>(),
        vec!["ignored.md", "kept.md", "sub/also.md"]
    );
    assert!(rows(&index).values().all(Option::is_some));
    assert!(asked.iter().all(|a| show(a) != ".gitignore"));
    assert!(index.files().any(|(path, _)| show(path) == ".gitignore"));
}

#[test]
fn an_unreadable_note_keeps_no_content_and_is_never_read() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "locked/a.md", "a");
    write(&root, "b.md", "b");
    fs::set_permissions(root.join("locked"), fs::Permissions::from_mode(0o000))
        .expect("lock the folder");
    let (index, _, asked) = cold(&root);
    fs::set_permissions(root.join("locked"), fs::Permissions::from_mode(0o755))
        .expect("unlock the folder");
    assert_eq!(index.unreadable(), &[p("locked")]);
    assert!(asked.iter().all(|a| !a.starts_with(&p("locked"))));
    assert_eq!(
        rows(&index).keys().cloned().collect::<Vec<_>>(),
        vec!["b.md"]
    );
}

#[test]
fn a_note_larger_than_one_stored_part_round_trips_through_the_store() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    let big = "- [ ] task\n".repeat(store::PART_BYTES / 11 + 3);
    assert!(big.len() > store::PART_BYTES);
    write(&root, "big.md", &big);
    let (shadow, batch) = scanned(&root);
    let msg = Feed::new(CASELESS, 1).startup(&shadow, &batch.unreadable);
    let (mut db, _) = VaultDb::open(root.join("index.sqlite")).expect("open");
    let mut index = Index::new();
    let out = index.step(&CASELESS, &Files::new(&root), &msg, i128::MAX);
    assert_eq!(out.reads, vec![p("big.md")]);
    assert_eq!(
        out.agenda
            .iter()
            .map(|c| match c {
                anthology_vault::index::Change::External { tasks, .. } => tasks.len(),
                _ => 0,
            })
            .sum::<usize>(),
        big.len() / 11
    );
    store::save(&mut db, &mut index, &out.writes).expect("save");
    let back = store::load(&db, &CASELESS).expect("load");
    assert_eq!(
        back.row(&p("big.md"))
            .and_then(|r| r.content.clone())
            .as_deref(),
        Some(big.as_bytes())
    );
}

fn file(ino: u64, t: i128) -> Meta {
    Meta {
        ino,
        kind: Kind::File,
        size: 1,
        mtime_ns: t,
        ctime_ns: t,
        online_only: false,
    }
}

fn changed(rel: &str) -> WatchEvent {
    WatchEvent::Changed {
        now: Item::new(FsPath::new(rel), Kind::File),
    }
}

fn batch_msg(feed: &mut Feed<Vault>, batch: WatchBatch) -> (Vec<Report>, Vec<Path>, Vec<Path>) {
    match feed.batch(&batch) {
        Msg::Batch {
            reports,
            rescanned,
            unreadable,
        } => (reports, rescanned, unreadable),
        other => panic!("not a batch: {other:?}"),
    }
}

fn one_meta_per_path(reports: &[Report]) {
    let mut seen: BTreeMap<Path, Meta> = BTreeMap::new();
    for r in reports {
        if let (Some(q), Some(m)) = (r.event.post_subject(), r.stat) {
            assert_eq!(*seen.entry(q.clone()).or_insert(m), m, "{q:?}");
        }
    }
}

#[test]
fn a_path_that_becomes_readable_is_rescanned() {
    let mut feed = Feed::new(CASELESS, 1);
    let locked = WatchBatch {
        unreadable: vec![(
            PathBuf::from("locked/inner"),
            io::ErrorKind::PermissionDenied,
        )],
        ..WatchBatch::default()
    };
    let (_, rescanned, unreadable) = batch_msg(&mut feed, locked);
    assert!(rescanned.is_empty());
    assert_eq!(unreadable, vec![p("locked/inner")]);
    let wider = WatchBatch {
        unreadable: vec![(PathBuf::from("locked"), io::ErrorKind::PermissionDenied)],
        ..WatchBatch::default()
    };
    let (_, rescanned, _) = batch_msg(&mut feed, wider);
    assert!(rescanned.is_empty());
    let (_, rescanned, unreadable) = batch_msg(&mut feed, WatchBatch::default());
    assert!(unreadable.is_empty());
    assert_eq!(rescanned, vec![p("locked")]);
    let (_, rescanned, _) = batch_msg(&mut feed, WatchBatch::default());
    assert!(rescanned.is_empty());
}

#[test]
fn a_rescan_that_already_covers_a_readable_path_is_not_repeated() {
    let mut feed = Feed::new(CASELESS, 1);
    batch_msg(
        &mut feed,
        WatchBatch {
            unreadable: vec![(PathBuf::from("a/b"), io::ErrorKind::PermissionDenied)],
            ..WatchBatch::default()
        },
    );
    let (_, rescanned, _) = batch_msg(
        &mut feed,
        WatchBatch {
            rescanned: vec![PathBuf::from("A")],
            ..WatchBatch::default()
        },
    );
    assert_eq!(rescanned, vec![p("A")]);
}

#[test]
fn the_first_batch_after_the_root_is_lost_rescans_the_whole_vault() {
    let mut feed = Feed::new(CASELESS, 1);
    assert_eq!(
        feed.message(&WatchMessage::RootLost),
        Some(Fed::Index(Msg::RootLost))
    );
    let (_, rescanned, _) = batch_msg(
        &mut feed,
        WatchBatch {
            events: vec![changed("a.md")],
            table: vec![(PathBuf::from("a.md"), file(1, 5))],
            ..WatchBatch::default()
        },
    );
    assert_eq!(rescanned, vec![p("")]);
    let (_, rescanned, _) = batch_msg(&mut feed, WatchBatch::default());
    assert!(rescanned.is_empty());
}

#[test]
fn every_rescanned_folder_is_listed() {
    let mut feed = Feed::new(CASELESS, 1);
    let (_, rescanned, _) = batch_msg(
        &mut feed,
        WatchBatch {
            rescanned: vec![PathBuf::from("x"), PathBuf::new()],
            ..WatchBatch::default()
        },
    );
    assert_eq!(rescanned, vec![p("x"), p("")]);
}

#[test]
fn unreadable_paths_are_spelled_as_in_the_table() {
    let mut feed = Feed::new(CASELESS, 1);
    let dir = Meta {
        kind: Kind::Dir,
        ..file(7, 1)
    };
    let (_, _, unreadable) = batch_msg(
        &mut feed,
        WatchBatch {
            unreadable: vec![
                (PathBuf::from("Locked"), io::ErrorKind::PermissionDenied),
                (PathBuf::from("new"), io::ErrorKind::PermissionDenied),
            ],
            table: vec![(PathBuf::from("locked"), dir)],
            ..WatchBatch::default()
        },
    );
    assert_eq!(unreadable, vec![p("locked"), p("new")]);
    let shadow: Shadow = [(PathBuf::from("locked"), dir)].into_iter().collect();
    match feed.startup(
        &shadow,
        &[(PathBuf::from("LOCKED"), io::ErrorKind::PermissionDenied)],
    ) {
        Msg::Startup { unreadable, .. } => assert_eq!(unreadable, vec![p("locked")]),
        other => panic!("{other:?}"),
    }
}

#[test]
fn every_path_of_a_hard_linked_file_is_reported_with_one_meta() {
    let mut feed = Feed::new(CASELESS, 1);
    let m = file(3, 9);
    let (reports, _, _) = batch_msg(
        &mut feed,
        WatchBatch {
            events: vec![changed("a.md")],
            table: vec![
                (PathBuf::from("a.md"), m),
                (PathBuf::from("locked/b.md"), m),
            ],
            ..WatchBatch::default()
        },
    );
    assert_eq!(
        reports,
        vec![
            Report {
                event: Event::Changed(p("a.md"), Kind::File),
                stat: Some(m),
            },
            Report {
                event: Event::Changed(p("locked/b.md"), Kind::File),
                stat: Some(m),
            },
        ]
    );
    one_meta_per_path(&reports);
}

#[test]
fn a_rename_reports_its_target_once_with_the_tables_meta() {
    let mut feed = Feed::new(CASELESS, 1);
    let m = file(3, 9);
    let (reports, _, _) = batch_msg(
        &mut feed,
        WatchBatch {
            events: vec![
                WatchEvent::Renamed {
                    from: Item::new(FsPath::new("a.md"), Kind::File),
                    to: Item::new(FsPath::new("b.md"), Kind::File),
                    content_changed: false,
                },
                WatchEvent::Removed {
                    was: Item::new(FsPath::new("c.md"), Kind::File),
                },
            ],
            table: vec![(PathBuf::from("b.md"), m)],
            ..WatchBatch::default()
        },
    );
    assert_eq!(
        reports,
        vec![
            Report {
                event: Event::Renamed(p("a.md"), p("b.md"), Kind::File, false),
                stat: Some(m),
            },
            Report {
                event: Event::Removed(p("c.md"), Kind::File),
                stat: None,
            },
        ]
    );
}

#[test]
fn times_are_rounded_down_to_the_volume_resolution() {
    assert_eq!(floor(1_999_999_999, 1_000_000_000), 1_000_000_000);
    assert_eq!(floor(2_000_000_000, 1_000_000_000), 2_000_000_000);
    assert_eq!(floor(-1, 1_000_000_000), -1_000_000_000);
    assert_eq!(floor(17, 1), 17);
    assert_eq!(resolution_of(b"apfs"), 1);
    assert_eq!(resolution_of(b"hfs"), 1_000_000_000);
    assert_eq!(resolution_of(b"msdos"), 2_000_000_000);
    assert_eq!(resolution_of(b"smbfs"), 2_000_000_000);
    let dir = tempfile::tempdir().expect("temp dir");
    assert_eq!(time_resolution(dir.path()).expect("statfs"), 1);
    let feed = Feed::new(CASELESS, 1_000_000_000);
    assert_eq!(feed.now(3_500_000_000), 3_000_000_000);
    let mut feed = Feed::new(CASELESS, 1_000_000_000);
    let m = file(1, 3_000_000_000);
    let own = OwnWrite {
        path: PathBuf::from("a.md"),
        table: vec![(PathBuf::from("a.md"), m)],
        what: Wrote::Saved(Content::from(&b"x"[..])),
        since: 3_900_000_000,
    };
    match feed.own(&own) {
        Fed::Index(Msg::Own {
            written: Some(w), ..
        }) => assert_eq!(w.since, 3_000_000_000),
        other => panic!("{other:?}"),
    }
}

#[test]
fn an_own_write_reports_every_path_of_its_file_with_the_written_meta() {
    let mut feed = Feed::new(CASELESS, 1);
    let m = file(4, 10);
    let own = OwnWrite {
        path: PathBuf::from("a.md"),
        table: vec![(PathBuf::from("a.md"), m), (PathBuf::from("b.md"), m)],
        what: Wrote::Saved(Content::from(&b"x"[..])),
        since: 20,
    };
    match feed.own(&own) {
        Fed::Index(Msg::Own {
            reports,
            written: Some(w),
        }) => {
            assert_eq!(w.path, p("a.md"));
            assert_eq!(
                reports
                    .iter()
                    .map(|r| (r.event.clone(), r.stat))
                    .collect::<Vec<_>>(),
                vec![
                    (Event::Changed(p("a.md"), Kind::File), Some(m)),
                    (Event::Changed(p("b.md"), Kind::File), Some(m)),
                ]
            );
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_stopped_write_whose_base_is_no_longer_on_disk_fails_straight_to_the_agenda() {
    let mut feed = Feed::new(CASELESS, 1);
    let stale = OwnWrite {
        path: PathBuf::from("a.md"),
        table: Vec::new(),
        what: Wrote::Stopped {
            id: 9,
            base: Content::from(&b"x"[..]),
        },
        since: 20,
    };
    assert_eq!(
        feed.own(&stale),
        Fed::Failed {
            path: p("a.md"),
            id: 9
        }
    );
}

fn wait_for(rx: &std::sync::mpsc::Receiver<WatchMessage>, what: &str) -> WatchMessage {
    rx.recv_timeout(Duration::from_secs(30))
        .unwrap_or_else(|e| panic!("no {what}: {e}"))
}

#[test]
fn own_writes_are_announced_on_the_watchers_channel_with_the_shadows_meta() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    fs::hard_link(root.join("a.md"), root.join("b.md")).expect("hard link");
    let (watcher, rx) = Watcher::start(&root).expect("watcher");
    fs::write(root.join("a.md"), "two").expect("write");
    let written = lstat(&root.join("a.md"));
    let before = watcher.shadow_snapshot().expect("shadow");
    {
        let mut own = watcher.own_writes().expect("own writes");
        own.wrote(FsPath::new("a.md"), written).expect("recorded");
        own.announce(
            FsPath::new("a.md"),
            Wrote::Saved(Content::from(&b"two"[..])),
            30,
            None,
        )
        .expect("announced");
        own.announce(
            FsPath::new("a.md"),
            Wrote::Stopped {
                id: 1,
                base: Content::from(&b"one"[..]),
            },
            31,
            before.get(FsPath::new("a.md")).copied(),
        )
        .expect("announced");
    }
    let mut owns = Vec::new();
    while owns.len() < 2 {
        if let WatchMessage::Own(own) = wait_for(&rx, "own write") {
            owns.push(own);
        }
    }
    let now = watcher.shadow_snapshot().expect("shadow");
    let m = *now.get(FsPath::new("a.md")).expect("a.md");
    assert_eq!(m.ino, written.ino);
    assert_eq!(
        owns[0].table,
        vec![(PathBuf::from("a.md"), m), (PathBuf::from("b.md"), m)]
    );
    assert!(owns[1].table.is_empty(), "the base's meta is gone");
}

#[test]
fn a_change_reports_a_hard_link_behind_a_folder_that_cannot_be_listed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    fs::create_dir(root.join("locked")).expect("folder");
    fs::hard_link(root.join("a.md"), root.join("locked/b.md")).expect("hard link");
    let (mut shadow, _) = scanned(&root);
    fs::set_permissions(root.join("locked"), fs::Permissions::from_mode(0o000))
        .expect("lock the folder");
    fs::write(root.join("a.md"), "two two").expect("write");
    let view = DiskView::new(&root).expect("view");
    let batch = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("a.md")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    fs::set_permissions(root.join("locked"), fs::Permissions::from_mode(0o755))
        .expect("unlock the folder");
    let mut feed = Feed::new(CASELESS, 1);
    let (reports, _, _) = batch_msg(&mut feed, batch);
    let named: BTreeSet<String> = reports
        .iter()
        .filter_map(|r| r.event.post_subject().map(show))
        .collect();
    assert!(named.contains("a.md"), "{reports:?}");
    assert!(named.contains("locked/b.md"), "{reports:?}");
    one_meta_per_path(&reports);
}

fn note(at: usize) -> String {
    let paragraph = "Some **text** with $x^2$, `code` and a #tag in it.\n".repeat(12);
    let mut text = format!("# Note {at}\n\n{paragraph}\n");
    for k in 0..5 {
        text.push_str(&format!("- [ ] task {k} @due(2026-12-08) !high\n"));
    }
    for k in 1..=5 {
        let to = (at * 31 + k * 977) % 10_000;
        text.push_str(&format!(
            "\nSee [other {k}](<../../Area {}/Project {}/Note {to}.md>).\n",
            to % 10,
            to % 100
        ));
    }
    text
}

#[test]
#[ignore = "timing; run with --release --ignored"]
fn a_cold_index_of_10k_notes_on_disk_takes_under_10_s() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    for at in 0..10_000 {
        write(
            &root,
            &format!("Area {}/Project {}/Note {at}.md", at % 10, at % 100),
            &note(at),
        );
    }
    let db_dir = tempfile::tempdir().expect("db dir");
    let started = Instant::now();
    let (shadow, batch) = scanned(&root);
    let scanned_in = started.elapsed();
    let msg = Feed::new(CASELESS, 1).startup(&shadow, &batch.unreadable);
    let (mut db, _) = VaultDb::open(db_dir.path().join("index.sqlite")).expect("open");
    let mut index = Index::new();
    let step = Instant::now();
    let out = index.step(&CASELESS, &Files::new(&root), &msg, i128::MAX);
    let stepped = step.elapsed();
    let save = Instant::now();
    store::save(&mut db, &mut index, &out.writes).expect("save");
    let saved = save.elapsed();
    let total = started.elapsed();
    assert_eq!(out.reads.len(), 10_000);
    let resolved = index
        .rows()
        .flat_map(|(_, r)| &r.links)
        .filter(|l| l.1.is_some())
        .count();
    assert_eq!(resolved, 50_000);
    let tasks: usize = out
        .agenda
        .iter()
        .map(|c| match c {
            anthology_vault::index::Change::External { tasks, .. } => tasks.len(),
            _ => 0,
        })
        .sum();
    assert_eq!(tasks, 50_000);
    println!(
        "cold index of 10k notes on disk: scan {scanned_in:?}, read+parse+step {stepped:?}, sqlite {saved:?}, total {total:?}"
    );
    assert!(total < Duration::from_secs(10), "{total:?}");
}
