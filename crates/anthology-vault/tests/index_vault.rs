use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path as FsPath, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::time::{Duration, Instant};

use anthology_parse::{BlockKind, line_content, parse};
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
use anthology_vault::tasks::{TaskLine, task_line_tokens};
use anthology_vault::watcher::disk::{DiskView, Host, RootId, Volume as WatchVolume};
use anthology_vault::watcher::run::{Raw, Shared, open};
use anthology_vault::watcher::{
    Fail, Item, Landed, OwnWrite, Shadow, Touched, WatchBatch, WatchEvent, WatchMessage, Watcher,
    settle_under_root,
};
use proptest::prelude::*;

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
fn a_done_token_without_a_valid_date_is_counted_invalid() {
    let text = "- [x] a @done(2026-02-30) @done(today) @done(2026-12-01)\n";
    let [t] = tasks(text).try_into().expect("one task");
    assert_eq!(t.invalid_tokens, 2);
    assert_eq!(t.text, "a");
    let [block] = parse(text).blocks().try_into().expect("one block");
    assert_eq!(
        task_line_tokens(&block, text, 0..text.len() - 1)
            .done_spans
            .len(),
        3
    );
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
fn the_first_priority_counts_and_every_level_is_read() {
    for (text, want) in [
        ("- [ ] a !low !high\n", Priority::Low),
        ("- [ ] a !med !low\n", Priority::Med),
        ("- [ ] a !high !med\n", Priority::High),
    ] {
        let [t] = tasks(text).try_into().expect("one task");
        assert_eq!(t.priority, Some(want), "{text:?}");
        assert_eq!(t.text, "a", "{text:?}");
    }
}

#[test]
fn a_token_that_runs_past_the_given_line_is_not_on_it() {
    let text = "- [ ] a @due(2026-12-08) !high\n";
    let [block] = parse(text).blocks().try_into().expect("one block");
    let token_end = text.find(')').expect("a token") + 1;
    let cut = task_line_tokens(&block, text, 0..token_end - 1);
    assert_eq!(cut.due, None);
    assert!(cut.known.is_empty());
    let whole = task_line_tokens(&block, text, 0..token_end);
    assert_eq!(whole.due.map(|(_, d)| d).as_deref(), Some("2026-12-08"));
    assert_eq!(whole.priority, None);
}

fn piece() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec![
        "- [ ] ",
        "  - [x] ",
        "> - [-] ",
        "1. [ ] ",
        "- ",
        "- [ ] - [ ] ",
        "@due(2026-12-08)",
        "@sched(2026-01-01)",
        "@every(2w)",
        "@after(0d)",
        "@due(fri)",
        "@foo(x)",
        "!high",
        "!low",
        "word",
        " ",
        " ",
        "\n",
        "\r\n",
        "\r",
        "\n\r",
        "\n\n",
        "*",
        "_",
        "`",
        "#tag",
        "[l](a.md)",
        "```\n",
    ])
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn rows_follow_the_document_and_read_the_tokens_of_their_own_line(
        pieces in prop::collection::vec(piece(), 0..40),
    ) {
        let text: String = pieces.concat();
        let rows = tasks(&text);
        for pair in rows.windows(2) {
            prop_assert!(pair[0].byte_offset < pair[1].byte_offset, "{text:?}");
        }
        let mut expected = Vec::new();
        for block in parse(&text).blocks() {
            for idx in block.preorder() {
                let BlockKind::ListItem(item) = &block[idx].kind else {
                    continue;
                };
                let Some(task) = item.task else {
                    continue;
                };
                let line = line_content(&text, task.checkbox.start);
                let start = line.start;
                prop_assert!(start == 0 || matches!(text.as_bytes()[start - 1], b'\n' | b'\r'), "{text:?}");
                let t = task_line_tokens(&block, &text, line);
                expected.push((
                    start,
                    t.priority,
                    t.sched.and_then(|(_, d)| parse_date(&d).ok()),
                    t.due.and_then(|(_, d)| parse_date(&d).ok()),
                    t.repeat,
                    t.invalid,
                ));
            }
        }
        let got: Vec<_> = rows
            .iter()
            .map(|r| (r.byte_offset, r.priority, r.dates.sched, r.dates.due, r.repeat, r.invalid_tokens))
            .collect();
        for row in &rows {
            prop_assert!(!row.text.contains(['\r', '\n']), "{text:?}");
        }
        prop_assert_eq!(got, expected, "{:?}", text);
    }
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
fn a_lone_cr_ends_a_task_line_as_the_parser_reads_it() {
    let got = |text: &str| -> Vec<(usize, Option<Priority>, Option<jiff::civil::Date>, String)> {
        tasks(text)
            .into_iter()
            .map(|t| (t.byte_offset, t.priority, t.dates.due, t.text))
            .collect()
    };
    assert_eq!(
        got("- [ ] a !high\r- [ ] b @due(2026-01-01)\n"),
        vec![
            (0, Some(Priority::High), None, "a".to_owned()),
            (14, None, date("2026-01-01"), "b".to_owned()),
        ]
    );
    assert_eq!(
        got("- [ ] b !high\r- [ ] a\n"),
        vec![
            (0, Some(Priority::High), None, "b".to_owned()),
            (14, None, None, "a".to_owned()),
        ]
    );
    assert_eq!(
        got("- [ ] a\r- [ ] b\r"),
        vec![
            (0, None, None, "a".to_owned()),
            (8, None, None, "b".to_owned())
        ]
    );
}

#[test]
fn crlf_and_mixed_line_endings_start_each_task_at_its_own_line() {
    let got = |text: &str| -> Vec<(usize, Option<Priority>, String)> {
        tasks(text)
            .into_iter()
            .map(|t| (t.byte_offset, t.priority, t.text))
            .collect()
    };
    assert_eq!(
        got("- [ ] a !low\r\n- [ ] b\r\n"),
        vec![
            (0, Some(Priority::Low), "a".to_owned()),
            (14, None, "b".to_owned())
        ]
    );
    assert_eq!(
        got("- [ ] a\r\n- [ ] b !med\r- [ ] c\n- [ ] d !high"),
        vec![
            (0, None, "a".to_owned()),
            (9, Some(Priority::Med), "b".to_owned()),
            (22, None, "c".to_owned()),
            (30, Some(Priority::High), "d".to_owned()),
        ]
    );
    assert_eq!(
        got("- [ ] a\n\r- [ ] b\r\r\n- [ ] c"),
        vec![
            (0, None, "a".to_owned()),
            (9, None, "b".to_owned()),
            (19, None, "c".to_owned())
        ]
    );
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
fn links_after_a_bom_are_cut_from_the_text_without_it() {
    let parsed = CASELESS.parse("\u{feff}[a](Other.md)\n".as_bytes());
    let links: Vec<&[u8]> = parsed.links.iter().map(|l| &l[..]).collect();
    assert_eq!(links, vec![&b"Other.md"[..]]);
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
    let files = Files::new(&root).expect("files");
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
    let files = Files::new(&root).expect("files");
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

#[test]
fn a_vault_root_given_through_a_symlink_is_read_and_symlinks_inside_it_are_not() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "vault/sub/a.md", "one");
    std::os::unix::fs::symlink("sub", root.join("vault/linked")).expect("symlink");
    std::os::unix::fs::symlink("vault", root.join("alias")).expect("symlink");
    let real = lstat(&root.join("vault/sub/a.md"));
    let files = Files::new(root.join("alias")).expect("files");
    assert_eq!(
        files.read(&p("sub/a.md"), &real).as_deref(),
        Some(&b"one"[..])
    );
    assert_eq!(files.read(&p("linked/a.md"), &real), None);
    assert!(Files::new(root.join("missing")).is_err());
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
    let files = Files::new(root).expect("files");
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
fn watcher_lists_folders_and_leaves_single_file_passes_unlisted() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    write(&root, "d/c.md", "two");
    write(&root, "d/sub/b.md", "three");
    let (mut shadow, full) = scanned(&root);
    assert_eq!(
        full.listed,
        vec![PathBuf::new(), PathBuf::from("d"), PathBuf::from("d/sub")]
    );
    write(&root, "a.md", "one edited");
    let view = DiskView::new(&root).expect("view");
    let single = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("a.md")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    assert!(single.listed.is_empty(), "{single:?}");
    fs::set_permissions(root.join("d/sub"), fs::Permissions::from_mode(0o000)).expect("lock");
    let partial = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("d")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    fs::set_permissions(root.join("d/sub"), fs::Permissions::from_mode(0o755)).expect("unlock");
    assert_eq!(partial.listed, vec![PathBuf::from("d")]);
    assert_eq!(
        partial.unreadable,
        vec![
            (PathBuf::from("d/sub"), io::ErrorKind::PermissionDenied),
            (PathBuf::from("d/sub/b.md"), io::ErrorKind::PermissionDenied),
        ]
    );
    let unlocked = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("d")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    assert_eq!(
        unlocked.listed,
        vec![PathBuf::from("d"), PathBuf::from("d/sub")]
    );
    assert!(unlocked.unreadable.is_empty());
}

#[test]
fn unrelated_edit_keeps_locked_folder_stale_until_unlocked_and_listed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    write(&root, "locked/c.md", "two");
    write(&root, "locked/sub/b.md", "three");
    let (mut shadow, init) = scanned(&root);
    let mut feed = Feed::new(CASELESS, 1);
    let files = Files::new(&root).expect("files");
    let mut index = Index::new();
    let startup = feed.startup(&shadow, &init.unreadable);
    index.step(&CASELESS, &files, &startup, i128::MAX);
    assert!(index.row(&p("locked/c.md")).is_some_and(|r| !r.stale));
    assert!(index.row(&p("locked/sub/b.md")).is_some_and(|r| !r.stale));
    let view = DiskView::new(&root).expect("view");
    fs::set_permissions(root.join("locked"), fs::Permissions::from_mode(0o000)).expect("lock");
    let locked_batch = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("locked")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    let msg = feed.batch(&locked_batch);
    index.step(&CASELESS, &files, &msg, i128::MAX);
    let locked_unreadable = index.unreadable().to_vec();
    assert!(locked_unreadable.contains(&p("locked")));
    assert!(index.row(&p("locked/c.md")).is_some_and(|r| r.stale));
    assert!(index.row(&p("locked/sub/b.md")).is_some_and(|r| r.stale));
    write(&root, "a.md", "one updated");
    let edit_batch = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("a.md")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    assert!(edit_batch.listed.is_empty());
    let msg = feed.batch(&edit_batch);
    index.step(&CASELESS, &files, &msg, i128::MAX);
    assert_eq!(index.unreadable(), locked_unreadable.as_slice());
    assert_eq!(content(&index, "a.md").as_deref(), Some("one updated"));
    assert!(index.row(&p("a.md")).is_some_and(|r| !r.stale));
    assert!(index.row(&p("locked/c.md")).is_some_and(|r| r.stale));
    assert!(index.row(&p("locked/sub/b.md")).is_some_and(|r| r.stale));
    fs::set_permissions(root.join("locked"), fs::Permissions::from_mode(0o755)).expect("unlock");
    fs::set_permissions(root.join("locked/sub"), fs::Permissions::from_mode(0o000))
        .expect("lock child");
    let partial_batch = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("locked")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    let msg = feed.batch(&partial_batch);
    index.step(&CASELESS, &files, &msg, i128::MAX);
    fs::set_permissions(root.join("locked/sub"), fs::Permissions::from_mode(0o755))
        .expect("unlock child");
    assert_eq!(index.unreadable(), &[p("locked/sub"), p("locked/sub/b.md")]);
    assert!(index.row(&p("locked/c.md")).is_some_and(|r| !r.stale));
    assert!(index.row(&p("locked/sub/b.md")).is_some_and(|r| r.stale));
    let clear_batch = settle_under_root(
        &mut shadow,
        &Touched {
            paths: [PathBuf::from("locked/sub")].into(),
            ..Touched::default()
        },
        &view.pass(),
        view.root_id(),
    )
    .expect("settled");
    let msg = feed.batch(&clear_batch);
    index.step(&CASELESS, &files, &msg, i128::MAX);
    assert!(index.unreadable().is_empty());
    assert!(index.row(&p("locked/sub/b.md")).is_some_and(|r| !r.stale));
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
    let out = index.step(
        &CASELESS,
        &Files::new(&root).expect("files"),
        &msg,
        i128::MAX,
    );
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

fn batch_msg(
    feed: &mut Feed<Vault>,
    batch: WatchBatch,
) -> (Vec<Report>, Vec<Path>, Vec<Path>, Vec<Path>) {
    match feed.batch(&batch) {
        Msg::Batch {
            reports,
            rescanned,
            unreadable,
            listed,
        } => (reports, rescanned, unreadable, listed),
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
    let (_, rescanned, unreadable, _) = batch_msg(&mut feed, locked);
    assert!(rescanned.is_empty());
    assert_eq!(unreadable, vec![p("locked/inner")]);
    let wider = WatchBatch {
        unreadable: vec![(PathBuf::from("locked"), io::ErrorKind::PermissionDenied)],
        ..WatchBatch::default()
    };
    let (_, rescanned, _, _) = batch_msg(&mut feed, wider);
    assert!(rescanned.is_empty());
    let (_, rescanned, _, _) = batch_msg(&mut feed, WatchBatch::default());
    assert!(rescanned.is_empty());
    let (_, rescanned, unreadable, listed) = batch_msg(
        &mut feed,
        WatchBatch {
            listed: vec![PathBuf::from("locked")],
            ..WatchBatch::default()
        },
    );
    assert!(unreadable.is_empty());
    assert_eq!(listed, vec![p("locked")]);
    assert_eq!(rescanned, vec![p("locked")]);
    let (_, rescanned, _, _) = batch_msg(&mut feed, WatchBatch::default());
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
    let (_, rescanned, _, _) = batch_msg(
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
    let (_, rescanned, _, _) = batch_msg(
        &mut feed,
        WatchBatch {
            events: vec![changed("a.md")],
            table: vec![(PathBuf::from("a.md"), file(1, 5))],
            ..WatchBatch::default()
        },
    );
    assert_eq!(rescanned, vec![p("")]);
    let (_, rescanned, _, _) = batch_msg(&mut feed, WatchBatch::default());
    assert!(rescanned.is_empty());
}

#[test]
fn every_rescanned_folder_is_listed() {
    let mut feed = Feed::new(CASELESS, 1);
    let (_, rescanned, _, _) = batch_msg(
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
    let (_, _, unreadable, _) = batch_msg(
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
fn a_path_unreadable_at_startup_is_rescanned_once_it_is_readable() {
    let mut feed = Feed::new(CASELESS, 1);
    feed.startup(
        &Shadow::new(),
        &[(PathBuf::from("locked"), io::ErrorKind::PermissionDenied)],
    );
    let (_, rescanned, _, _) = batch_msg(&mut feed, WatchBatch::default());
    assert!(rescanned.is_empty());
    let (_, rescanned, unreadable, _) = batch_msg(
        &mut feed,
        WatchBatch {
            listed: vec![PathBuf::from("locked")],
            ..WatchBatch::default()
        },
    );
    assert!(unreadable.is_empty());
    assert_eq!(rescanned, vec![p("locked")]);
}

#[test]
fn a_startup_after_the_root_was_lost_needs_no_second_rescan() {
    let mut feed = Feed::new(CASELESS, 1);
    feed.message(&WatchMessage::RootLost);
    feed.startup(&Shadow::new(), &[]);
    let (_, rescanned, _, _) = batch_msg(&mut feed, WatchBatch::default());
    assert!(rescanned.is_empty());
}

#[test]
fn an_unreadable_path_reported_in_two_spellings_is_listed_once() {
    let mut feed = Feed::new(CASELESS, 1);
    let dir = Meta {
        kind: Kind::Dir,
        ..file(7, 1)
    };
    let (_, _, unreadable, _) = batch_msg(
        &mut feed,
        WatchBatch {
            unreadable: vec![
                (PathBuf::from("Locked"), io::ErrorKind::PermissionDenied),
                (PathBuf::from("LOCKED"), io::ErrorKind::PermissionDenied),
            ],
            table: vec![(PathBuf::from("locked"), dir)],
            ..WatchBatch::default()
        },
    );
    assert_eq!(unreadable, vec![p("locked")]);
}

#[test]
fn every_path_of_a_hard_linked_file_is_reported_with_one_meta() {
    let mut feed = Feed::new(CASELESS, 1);
    let m = file(3, 9);
    let (reports, _, _, _) = batch_msg(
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
    let (reports, _, _, _) = batch_msg(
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
        own.announce_write(
            FsPath::new("a.md"),
            written,
            Landed::Saved(Content::from(&b"two"[..])),
            30,
        )
        .expect("announced");
        own.announce_stopped(
            FsPath::new("a.md"),
            1,
            Content::from(&b"one"[..]),
            *before.get(FsPath::new("a.md")).expect("a.md"),
            31,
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
fn a_stopped_write_whose_base_is_still_on_disk_reports_every_path_with_the_base_meta() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    fs::hard_link(root.join("a.md"), root.join("b.md")).expect("hard link");
    let (watcher, rx) = Watcher::start(&root).expect("watcher");
    let base = *watcher
        .shadow_snapshot()
        .expect("shadow")
        .get(FsPath::new("a.md"))
        .expect("a.md");
    watcher
        .own_writes()
        .expect("own writes")
        .announce_stopped(FsPath::new("A.md"), 7, Content::from(&b"one"[..]), base, 31)
        .expect("announced");
    let own = loop {
        if let WatchMessage::Own(own) = wait_for(&rx, "own write") {
            break own;
        }
    };
    assert_eq!(own.path, PathBuf::from("a.md"));
    assert_eq!(
        own.table,
        vec![(PathBuf::from("a.md"), base), (PathBuf::from("b.md"), base)]
    );
    match Feed::new(CASELESS, 1).own(&own) {
        Fed::Index(Msg::Own {
            reports,
            written: Some(w),
        }) => {
            assert_eq!(w.path, p("a.md"));
            assert!(matches!(w.what, Wrote::Stopped { id: 7, .. }));
            assert_eq!(reports.len(), 2);
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn own_writes_are_announced_under_the_shadows_spelling() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "one");
    let (watcher, rx) = Watcher::start(&root).expect("watcher");
    let before = *watcher
        .shadow_snapshot()
        .expect("shadow")
        .get(FsPath::new("a.md"))
        .expect("a.md");
    fs::write(root.join("a.md"), "two").expect("write");
    let written = lstat(&root.join("a.md"));
    {
        let mut own = watcher.own_writes().expect("own writes");
        own.announce_write(
            FsPath::new("A.md"),
            written,
            Landed::Saved(Content::from(&b"two"[..])),
            30,
        )
        .expect("announced");
        own.announce_stopped(
            FsPath::new("A.MD"),
            1,
            Content::from(&b"one"[..]),
            before,
            31,
        )
        .expect("announced");
    }
    let mut owns = Vec::new();
    while owns.len() < 2 {
        if let WatchMessage::Own(own) = wait_for(&rx, "own write") {
            owns.push(own);
        }
    }
    assert_eq!(owns[0].path, PathBuf::from("a.md"));
    assert_eq!(owns[0].table, vec![(PathBuf::from("a.md"), written)]);
    assert_eq!(owns[1].path, PathBuf::from("a.md"));
    assert!(owns[1].table.is_empty());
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
    let (reports, _, _, _) = batch_msg(&mut feed, batch);
    let named: BTreeSet<String> = reports
        .iter()
        .filter_map(|r| r.event.post_subject().map(show))
        .collect();
    assert!(named.contains("a.md"), "{reports:?}");
    assert!(named.contains("locked/b.md"), "{reports:?}");
    one_meta_per_path(&reports);
}

#[derive(Default)]
struct Gate {
    armed: Option<PathBuf>,
    inside: bool,
    open: bool,
    lstats: usize,
}

#[derive(Clone)]
struct Gated {
    host: Host,
    gate: Arc<(Mutex<Gate>, Condvar)>,
}

impl Gated {
    fn new(view: &DiskView) -> Gated {
        Gated {
            host: view.host().clone(),
            gate: Arc::new((Mutex::new(Gate::default()), Condvar::new())),
        }
    }

    fn with<T>(&self, f: impl FnOnce(&mut Gate) -> T) -> T {
        let (lock, cv) = &*self.gate;
        let mut gate = lock.lock().expect("gate");
        let out = f(&mut gate);
        cv.notify_all();
        out
    }

    fn hold_after_lstat_of(&self, rel: &str) {
        self.with(|g| g.armed = Some(PathBuf::from(rel)));
    }

    fn wait_until_held(&self) {
        let (lock, cv) = &*self.gate;
        let gate = lock.lock().expect("gate");
        let (gate, waited) = cv
            .wait_timeout_while(gate, Duration::from_secs(30), |g| !g.inside)
            .expect("gate");
        assert!(
            gate.inside && !waited.timed_out(),
            "the worker never settled"
        );
    }

    fn release(&self) {
        self.with(|g| g.open = true);
    }

    fn lstats(&self) -> usize {
        self.with(|g| g.lstats)
    }
}

impl WatchVolume for Gated {
    fn root_id(&self) -> Result<RootId, Fail> {
        self.host.root_id()
    }

    fn lstat(&self, rel: &FsPath) -> Result<(Meta, u64), Fail> {
        let got = self.host.lstat(rel);
        let (lock, cv) = &*self.gate;
        let mut gate = lock.lock().expect("gate");
        gate.lstats += 1;
        if gate.armed.as_deref() == Some(rel) {
            gate.armed = None;
            gate.inside = true;
            cv.notify_all();
            while !gate.open {
                gate = cv.wait(gate).expect("gate");
            }
        }
        got
    }

    fn names(&self, dir: &FsPath) -> Result<Vec<OsString>, Fail> {
        self.host.names(dir)
    }

    fn by_ino(&self, ino: u64) -> Option<PathBuf> {
        self.host.by_ino(ino)
    }

    fn fold(&self, rel: &FsPath) -> String {
        WatchVolume::fold(&self.host, rel)
    }
}

struct Run {
    volume: Gated,
    shared: Arc<Shared<Gated>>,
    worker: Option<std::thread::JoinHandle<()>>,
    raw: mpsc::Sender<Raw>,
    out: mpsc::Receiver<WatchMessage>,
    index: Index,
    feed: Feed<Vault>,
    files: Files,
}

impl Run {
    fn open(root: &FsPath) -> Run {
        let (shadow, _) = scanned(root);
        let view = DiskView::new(root).expect("view");
        let volume = Gated::new(&view);
        let (raw, raw_rx) = mpsc::channel();
        let (out_tx, out) = mpsc::channel();
        let (shared, worker) = open(
            volume.clone(),
            view.root_id(),
            shadow.clone(),
            true,
            raw_rx,
            out_tx,
        )
        .expect("opened");
        let mut feed = Feed::new(CASELESS, 1);
        let files = Files::new(root).expect("files");
        let mut index = Index::new();
        let startup = feed.startup(&shadow, &[]);
        index.step(&CASELESS, &files, &startup, i128::MAX);
        let mut run = Run {
            volume,
            shared,
            worker,
            raw,
            out,
            index,
            feed,
            files,
        };
        while let Ok(opening) = run.out.try_recv() {
            run.apply(&opening);
        }
        run
    }

    fn touch(&self, rel: &str) {
        self.raw
            .send(Raw::Touched(PathBuf::from(rel)))
            .expect("the worker is running");
    }

    fn next(&self) -> WatchMessage {
        wait_for(&self.out, "a message")
    }

    fn apply(&mut self, message: &WatchMessage) {
        match self.feed.message(message) {
            Some(Fed::Index(msg)) => {
                self.index.step(&CASELESS, &self.files, &msg, i128::MAX);
            }
            other => panic!("{other:?}"),
        }
    }

    fn stop(mut self) {
        self.raw.send(Raw::Stop).expect("the worker is running");
        self.worker
            .take()
            .expect("a worker")
            .join()
            .expect("the worker did not panic");
    }
}

fn own_save(
    shared: &Shared<Gated>,
    rel: &str,
    text: &str,
    written: Meta,
    since: i128,
) -> Result<(), anthology_vault::watcher::WatchError> {
    let mut own = shared.own_writes()?;
    own.announce_write(
        FsPath::new(rel),
        written,
        Landed::Saved(Content::from(text.as_bytes())),
        since,
    )
}

fn content(index: &Index, rel: &str) -> Option<String> {
    index
        .row(&p(rel))
        .and_then(|r| r.content.as_ref())
        .map(|c| String::from_utf8_lossy(c).into_owned())
}

#[test]
fn an_own_write_made_while_a_batch_settles_waits_and_reaches_the_index_after_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "- [ ] one\n");
    let mut run = Run::open(&root);
    write(&root, "a.md", "- [ ] two\n");
    let outside = lstat(&root.join("a.md"));
    run.volume.hold_after_lstat_of("a.md");
    run.touch("a.md");
    run.volume.wait_until_held();
    let since = outside.mtime_ns;
    write(&root, "a.md", "- [ ] three\n");
    let written = lstat(&root.join("a.md"));
    assert_ne!(written, outside);
    let done = Arc::new(AtomicBool::new(false));
    let own = {
        let shared = Arc::clone(&run.shared);
        let done = Arc::clone(&done);
        std::thread::spawn(move || {
            own_save(&shared, "a.md", "- [ ] three\n", written, since).expect("own write");
            done.store(true, Ordering::SeqCst);
        })
    };
    std::thread::sleep(Duration::from_millis(200));
    assert!(
        !done.load(Ordering::SeqCst),
        "the own write must wait while the batch holds the shadow"
    );
    run.volume.release();
    own.join().expect("the own write did not panic");
    let first = run.next();
    let second = run.next();
    match (&first, &second) {
        (WatchMessage::Batch(batch), WatchMessage::Own(own)) => {
            assert_eq!(batch.table, vec![(PathBuf::from("a.md"), outside)]);
            assert_eq!(own.table, vec![(PathBuf::from("a.md"), written)]);
        }
        other => panic!("expected the batch, then the own write: {other:?}"),
    }
    let mut swapped = run.index.clone();
    let mut swapped_feed = run.feed.clone();
    for m in [&second, &first] {
        if let Some(Fed::Index(msg)) = swapped_feed.message(m) {
            swapped.step(&CASELESS, &run.files, &msg, i128::MAX);
        }
    }
    assert_eq!(swapped.file(&p("a.md")), Some(&outside));
    run.apply(&first);
    run.apply(&second);
    assert_eq!(run.index.file(&p("a.md")), Some(&written));
    assert_eq!(
        content(&run.index, "a.md").as_deref(),
        Some("- [ ] three\n")
    );
    run.stop();
}

#[test]
fn a_batch_that_settles_while_an_own_write_holds_the_shadow_reaches_the_index_after_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let root = fs::canonicalize(dir.path()).expect("root");
    write(&root, "a.md", "- [ ] one\n");
    write(&root, "b.md", "- [ ] bee\n");
    let mut run = Run::open(&root);
    let shared = Arc::clone(&run.shared);
    let mut own = shared.own_writes().expect("own writes");
    let since = lstat(&root.join("a.md")).mtime_ns;
    write(&root, "a.md", "- [ ] four\n");
    let written = lstat(&root.join("a.md"));
    write(&root, "b.md", "- [ ] bee two\n");
    let outside = lstat(&root.join("b.md"));
    let lstats = run.volume.lstats();
    run.touch("a.md");
    run.touch("b.md");
    std::thread::sleep(Duration::from_millis(200));
    assert_eq!(
        run.volume.lstats(),
        lstats,
        "the batch waits for the shadow"
    );
    assert!(
        run.out.try_recv().is_err(),
        "nothing is sent while it waits"
    );
    own.announce_write(
        FsPath::new("a.md"),
        written,
        Landed::Saved(Content::from(&b"- [ ] four\n"[..])),
        since,
    )
    .expect("announced");
    drop(own);
    let first = run.next();
    let second = run.next();
    match (&first, &second) {
        (WatchMessage::Own(own), WatchMessage::Batch(batch)) => {
            assert_eq!(own.table, vec![(PathBuf::from("a.md"), written)]);
            assert_eq!(batch.table, vec![(PathBuf::from("b.md"), outside)]);
        }
        other => panic!("expected the own write, then the batch: {other:?}"),
    }
    run.apply(&first);
    run.apply(&second);
    assert_eq!(run.index.file(&p("a.md")), Some(&written));
    assert_eq!(run.index.file(&p("b.md")), Some(&outside));
    assert_eq!(content(&run.index, "a.md").as_deref(), Some("- [ ] four\n"));
    assert_eq!(
        content(&run.index, "b.md").as_deref(),
        Some("- [ ] bee two\n")
    );
    run.stop();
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
    let out = index.step(
        &CASELESS,
        &Files::new(&root).expect("files"),
        &msg,
        i128::MAX,
    );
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
