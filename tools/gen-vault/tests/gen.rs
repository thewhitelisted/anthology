use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use anthology_vault::agenda::{Priority, Section, SectionKind, Task, TaskState, classify};
use anthology_vault::agenda_index::{Action, AgendaIndex, Edit, Loc, Row, TaskDate, VaultPath};
use anthology_vault::dates::{RepeatRule, parse_date, parse_interval};
use anthology_vault::repeat::TaskDates;
use gen_vault::cli::{DEFAULT_TODAY, USAGE, UsageError, parse_args, utf8_args};
use gen_vault::{
    Config, GenError, MAX_LINKS_PER_NOTE, MAX_NOTES, MAX_TASKS, MAX_TOTAL_LINKS, NASTY_KINDS,
    Nasty, TASK_KINDS, TaskKind, Vault, escape_destination, generate, link_bound, relative_path,
    validate, write_vault,
};
use jiff::civil::{Date, date};
use proptest::prelude::*;

#[path = "../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

const INPUT_SPACE: &[(&str, &str)] = &[
    ("one note, no links possible", "single_note_vault"),
    ("zero tasks", "zero_tasks_and_zero_links"),
    ("zero links per note", "zero_tasks_and_zero_links"),
    ("small random configs", "invariants_hold_for_random_configs"),
    ("N >= 1000 hub", "hub_has_200_inbound_for_1000_notes"),
    ("10k notes / 50k tasks", "full_size_vault_in_memory"),
    ("same seed twice", "same_seed_writes_identical_trees"),
    ("different seeds", "different_seeds_differ"),
    ("every nasty case present", "nasty_cases_are_on_disk"),
    (
        "every agenda section present",
        "first_tasks_cover_every_kind",
    ),
    (
        "kind, repeat and indent shares",
        "task_distribution_matches_design",
    ),
    ("today at range edges", "today_range_boundaries"),
    ("notes 0 and over max", "bad_configs_are_typed_errors"),
    (
        "non-empty out dir",
        "non_empty_dir_is_refused_without_force",
    ),
    ("out is a file", "out_dir_errors"),
    ("out below a file", "out_dir_errors"),
    ("--out \"\" on the CLI", "empty_out_is_a_usage_error"),
    (
        "empty out path in the library",
        "empty_out_path_is_rejected_by_write_vault",
    ),
    ("tasks at and over max", "bad_configs_are_typed_errors"),
    (
        "u64::MAX tasks on the CLI",
        "huge_task_count_fails_fast_on_the_cli",
    ),
    (
        "total links at, just over and far over the bound",
        "total_link_bound_is_checked_before_generating",
    ),
    (
        "huge total links on the CLI",
        "huge_total_links_fail_fast_on_the_cli",
    ),
    ("non-UTF-8 arguments", "non_utf8_arguments_are_usage_errors"),
    (
        "hub-inbound above notes - 1, up to u64::MAX",
        "hub_inbound_is_capped_at_other_notes",
    ),
    (
        "every count and the total links around their limits, up to usize::MAX",
        "a_config_is_accepted_exactly_when_every_count_and_the_total_links_are_within_their_limits",
    ),
    (
        "arguments in any order, with and without an empty --out",
        "arguments_in_any_order_are_read_back_and_an_empty_out_is_always_refused",
    ),
    (
        "arguments of any bytes",
        "arguments_of_any_bytes_are_read_or_refused_by_the_first_that_is_not_utf8",
    ),
    ("every usage error", "usage_errors"),
    ("CLI exit codes", "cli_exit_codes"),
    ("relative paths up, down, sideways", "relative_paths"),
    ("> < and \\ in destinations", "destination_escaping"),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("gen.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

fn config(notes: usize, tasks: usize, seed: u64) -> Config {
    Config {
        notes,
        tasks,
        seed,
        today: DEFAULT_TODAY,
        links_per_note: 5,
        hub_inbound: 200,
    }
}

fn unescape(destination: &str) -> String {
    let mut out = String::new();
    let mut chars = destination.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            out.push(chars.next().expect("escape is followed by a character"));
        } else {
            out.push(c);
        }
    }
    out
}

fn resolve(source: &str, destination: &str) -> String {
    let mut parts: Vec<&str> = source.split('/').collect();
    parts.pop();
    for part in destination.split('/') {
        if part == ".." {
            assert!(
                parts.pop().is_some(),
                "{destination} climbs above the vault"
            );
        } else {
            parts.push(part);
        }
    }
    parts.join("/")
}

fn links_in(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some(start) = rest.find("](<") {
        rest = &rest[start + 3..];
        let mut end = None;
        let mut escaped = false;
        for (i, c) in rest.char_indices() {
            match c {
                _ if escaped => escaped = false,
                '\\' => escaped = true,
                '>' => {
                    end = Some(i);
                    break;
                }
                _ => {}
            }
        }
        let end = end.expect("every link destination is closed");
        assert!(rest[end..].starts_with(">)"), "{}", &rest[..end]);
        found.push(unescape(&rest[..end]));
        rest = &rest[end..];
    }
    found
}

fn is_tag(name: &str) -> bool {
    !name.is_empty()
        && name.chars().any(char::is_alphabetic)
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '/'))
}

fn parse_task_line(line: &str) -> Option<Task> {
    let body = line.trim_start_matches(' ');
    let state = match body.get(..6)? {
        "- [ ] " => TaskState::Open,
        "- [x] " => TaskState::Done,
        "- [-] " => TaskState::Cancelled,
        _ => return None,
    };
    let mut task = Task {
        state,
        dates: TaskDates::default(),
        repeat: None,
        priority: None,
        tags: Vec::new(),
        path: PathBuf::new(),
        byte_offset: 0,
    };
    for word in body[6..].split(' ') {
        if let Some(tag) = word.strip_prefix('#') {
            assert!(is_tag(tag), "bad tag in {line:?}");
            task.tags.push(tag.to_owned());
        } else if let Some(priority) = word.strip_prefix('!') {
            assert!(task.priority.is_none(), "two priorities in {line:?}");
            task.priority = Some(match priority {
                "high" => Priority::High,
                "med" => Priority::Med,
                "low" => Priority::Low,
                _ => panic!("bad priority in {line:?}"),
            });
        } else if let Some(token) = word.strip_prefix('@') {
            let (name, arg) = token.split_once('(').expect("token has an argument");
            let arg = arg.strip_suffix(')').expect("token argument is closed");
            match name {
                "sched" => {
                    assert!(task.dates.sched.is_none(), "{line:?}");
                    task.dates.sched = Some(parse_date(arg).expect("sched is a canonical date"));
                }
                "due" => {
                    assert!(task.dates.due.is_none(), "{line:?}");
                    task.dates.due = Some(parse_date(arg).expect("due is a canonical date"));
                }
                "every" | "after" => {
                    assert!(task.repeat.is_none(), "two repeats in {line:?}");
                    let interval = parse_interval(arg).expect("interval is canonical");
                    assert_eq!(interval.to_string(), arg);
                    task.repeat = Some(if name == "every" {
                        RepeatRule::Every(interval)
                    } else {
                        RepeatRule::After(interval)
                    });
                }
                _ => panic!("unknown token in {line:?}"),
            }
        } else {
            assert!(!word.is_empty(), "double space in {line:?}");
        }
    }
    Some(task)
}

fn expected_section(kind: TaskKind, section: Option<Section>) -> bool {
    matches!(
        (kind, section),
        (TaskKind::Overdue, Some(Section::Overdue))
            | (
                TaskKind::Today,
                Some(Section::Today {
                    scheduled_days_ago: None,
                }),
            )
            | (
                TaskKind::MissedScheduled,
                Some(Section::Today {
                    scheduled_days_ago: Some(_),
                }),
            )
            | (TaskKind::Upcoming, Some(Section::Upcoming(_)))
            | (TaskKind::Inbox, Some(Section::Inbox))
            | (TaskKind::Done | TaskKind::Cancelled, None)
    )
}

fn task_lines(text: &str) -> Vec<&str> {
    text.split('\n')
        .map(|line| line.strip_suffix('\r').unwrap_or(line))
        .filter(|line| parse_task_line(line).is_some())
        .collect()
}

fn check_vault(vault: &Vault, config: &Config) {
    assert_eq!(vault.notes.len(), config.notes);
    assert_eq!(vault.tasks.len(), config.tasks);
    let paths: BTreeSet<&str> = vault.notes.iter().map(|n| n.path.as_str()).collect();
    assert_eq!(paths.len(), config.notes, "note paths are unique");
    let mut link_count = 0;
    for (index, note) in vault.notes.iter().enumerate() {
        for destination in links_in(&note.text) {
            let target = resolve(&note.path, &destination);
            assert!(paths.contains(target.as_str()), "{target}");
            link_count += 1;
        }
        let expected: Vec<&str> = vault
            .tasks
            .iter()
            .filter(|t| t.note == index)
            .map(|t| t.line.as_str())
            .collect();
        let found: Vec<&str> = task_lines(&note.text)
            .into_iter()
            .map(|l| l.trim_start_matches(' '))
            .collect();
        assert_eq!(found, expected, "{}", note.path);
    }
    assert_eq!(link_count, vault.links.len());
    assert!(vault.links.len() <= link_bound(config));
    for link in &vault.links {
        assert_ne!(link.source, link.target);
        let written = format!(
            "[{}](<{}>)",
            vault.notes[link.target].title, link.destination
        );
        assert!(
            vault.notes[link.source].text.contains(&written),
            "{written}"
        );
        assert_eq!(
            resolve(&vault.notes[link.source].path, &unescape(&link.destination)),
            vault.notes[link.target].path
        );
    }
    for task in &vault.tasks {
        let parsed = parse_task_line(&task.line).expect("recorded line is a task");
        let section = classify(&parsed, config.today);
        assert!(
            expected_section(task.kind, section),
            "{:?} classified {section:?}: {}",
            task.kind,
            task.line
        );
    }
    if config.notes > 1 {
        let hub = config.hub_inbound.min(config.notes - 1);
        assert!(vault.summary().max_inbound >= hub);
    }
}

fn read_tree(root: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut stack = vec![root.to_owned()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).expect("test directory is readable") {
            let path = entry.expect("directory entry is readable").path();
            if path.is_dir() {
                stack.push(path);
            } else {
                let bytes = fs::read(&path).expect("generated file is readable");
                let relative = path.strip_prefix(root).expect("walk stays under root");
                out.insert(relative.to_owned(), bytes);
            }
        }
    }
    out
}

#[test]
fn single_note_vault() {
    for seed in 0..20 {
        let config = config(1, 10, seed);
        let vault = generate(&config).unwrap();
        check_vault(&vault, &config);
        assert!(vault.links.is_empty());
        assert_eq!(vault.folders, [""]);
    }
}

#[test]
fn zero_tasks_and_zero_links() {
    let config = Config {
        links_per_note: 0,
        hub_inbound: 0,
        ..config(40, 0, 9)
    };
    let vault = generate(&config).unwrap();
    check_vault(&vault, &config);
    assert!(vault.tasks.is_empty());
    let nasty_links = vault
        .notes
        .iter()
        .filter(|n| matches!(n.nasty, Some(Nasty::GtInPath | Nasty::NfdName)))
        .count();
    assert_eq!(vault.links.len(), nasty_links);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn invariants_hold_for_random_configs(
        notes in 1usize..80,
        tasks in 0usize..400,
        seed: u64,
        links_per_note in 0usize..8,
        hub_inbound in 0usize..100,
        offset in -3000i64..3000,
    ) {
        let config = Config {
            notes,
            tasks,
            seed,
            today: DEFAULT_TODAY.checked_add(jiff::Span::new().days(offset)).unwrap(),
            links_per_note,
            hub_inbound,
        };
        let vault = generate(&config).unwrap();
        check_vault(&vault, &config);
        prop_assert_eq!(&generate(&config).unwrap(), &vault);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(6))]
    #[test]
    fn hub_has_200_inbound_for_1000_notes(notes in 1000usize..1300, seed: u64) {
        let vault = generate(&config(notes, 0, seed)).unwrap();
        prop_assert!(vault.summary().max_inbound >= 200);
    }
}

#[test]
fn full_size_vault_in_memory() {
    let config = config(10_000, 50_000, 42);
    let vault = generate(&config).unwrap();
    check_vault(&vault, &config);
    let counts = vault.inbound_counts();
    assert!(counts.iter().filter(|&&c| c >= 200).count() >= 10);
    let mut sorted = counts.clone();
    sorted.sort_unstable();
    assert!(sorted[sorted.len() / 2] <= 5);
    assert!(vault.notes.iter().all(|n| n.text.len() < 1_000_000));
    let depth = vault
        .folders
        .iter()
        .map(|f| f.matches('/').count() + 1)
        .max()
        .unwrap();
    assert_eq!(depth, 3);
    let extras = 200
        + vault
            .notes
            .iter()
            .filter(|n| matches!(n.nasty, Some(Nasty::GtInPath | Nasty::NfdName)))
            .count();
    let random_links = vault.links.len() - extras;
    assert!((48_500..51_500).contains(&random_links), "{random_links}");
}

#[test]
fn first_tasks_cover_every_kind() {
    let vault = generate(&config(3, TASK_KINDS.len(), 1)).unwrap();
    let kinds: Vec<TaskKind> = vault.tasks.iter().map(|t| t.kind).collect();
    assert_eq!(kinds, TASK_KINDS);
    let big = generate(&config(200, 2000, 5)).unwrap();
    let mut repeats = BTreeSet::new();
    let mut priorities = BTreeSet::new();
    let mut offsets = BTreeSet::new();
    for task in &big.tasks {
        let parsed = parse_task_line(&task.line).unwrap();
        if let Some(due) = parsed.dates.due {
            offsets.insert(DEFAULT_TODAY.until(due).unwrap().get_days());
        }
        repeats.insert(format!(
            "{:?}",
            parsed.repeat.map(|r| std::mem::discriminant(&r))
        ));
        priorities.insert(format!("{:?}", parsed.priority));
        assert!(!task.line.contains("  "));
    }
    assert_eq!(repeats.len(), 3);
    assert_eq!(priorities.len(), 4);
    assert!(offsets.len() > 100, "{}", offsets.len());
    assert!(offsets.first() < Some(&-50) && offsets.last() > Some(&100));
}

fn temp() -> tempfile::TempDir {
    tempfile::tempdir().expect("system temp dir is writable")
}

#[test]
fn same_seed_writes_identical_trees() {
    let (a, b) = (temp(), temp());
    let config = config(300, 1500, 77);
    write_vault(&generate(&config).unwrap(), a.path(), false).unwrap();
    write_vault(&generate(&config).unwrap(), b.path(), false).unwrap();
    let tree = read_tree(a.path());
    assert_eq!(tree.len(), 300);
    assert_eq!(tree, read_tree(b.path()));
    let vault = generate(&config).unwrap();
    for note in &vault.notes {
        assert_eq!(tree[Path::new(&note.path)], note.text.as_bytes());
    }
}

#[test]
fn different_seeds_differ() {
    assert_ne!(
        generate(&config(50, 50, 1)).unwrap(),
        generate(&config(50, 50, 2)).unwrap()
    );
}

#[test]
fn nasty_cases_are_on_disk() {
    let dir = temp();
    let vault = generate(&config(NASTY_KINDS.len(), 0, 11)).unwrap();
    let kinds: Vec<Option<Nasty>> = vault.notes.iter().map(|n| n.nasty).collect();
    assert_eq!(kinds, NASTY_KINDS.map(Some));
    write_vault(&vault, dir.path(), false).unwrap();
    let tree = read_tree(dir.path());
    let names: Vec<String> = tree.keys().map(|p| p.display().to_string()).collect();
    assert!(names.iter().any(|n| n.contains("Inputs > outputs")));
    assert!(names.iter().any(|n| n.contains("Cafe\u{301} notes")));
    let texts: Vec<String> = tree
        .values()
        .map(|b| String::from_utf8(b.clone()).unwrap())
        .collect();
    let crlf: Vec<&String> = texts.iter().filter(|t| t.contains("\r\n")).collect();
    assert_eq!(crlf.len(), 1);
    assert_eq!(
        crlf[0].matches('\n').count(),
        crlf[0].matches("\r\n").count()
    );
    for needle in [
        "`echo $PATH`",
        "echo \"$HOME costs $5 and $6\"",
        "$5 and $6 for coffee",
        "\\$10",
        "$@due(2026-01-01) + !high$",
        "@sched(2026-01-01) \\; \\#tag",
        "(<Inputs \\> outputs 4.md>)",
    ] {
        assert!(texts.iter().any(|t| t.contains(needle)), "{needle}");
    }
    assert!(texts.iter().all(|t| task_lines(t).is_empty()));
}

#[test]
fn frontmatter_math_code_and_headings_appear() {
    let vault = generate(&config(200, 0, 8)).unwrap();
    let all: String = vault.notes.iter().map(|n| n.text.as_str()).collect();
    for needle in [
        "---\ntags: [",
        "tags:\n  - ",
        "aliases: [Alias ",
        "\n$$\n",
        "```rust\n",
        "\n# ",
        "\n## Notes\n",
        "The key step is $",
    ] {
        assert!(all.contains(needle), "{needle}");
    }
    assert!(
        vault
            .notes
            .iter()
            .all(|n| n.text.lines().any(|l| l == format!("# {}", n.title)))
    );
    assert!(
        all.lines()
            .any(|l| l.starts_with("tags: ") && !l.starts_with("tags: ["))
    );
}

fn fraction(part: usize, whole: usize) -> f64 {
    part as f64 / whole as f64
}

#[test]
fn task_distribution_matches_design() {
    let config = config(2000, 20_000, 9);
    let vault = generate(&config).unwrap();
    let today = config.today;
    let expected = [
        (TaskKind::Done, 0.15),
        (TaskKind::Cancelled, 0.05),
        (TaskKind::Overdue, 0.10),
        (TaskKind::Today, 0.10),
        (TaskKind::MissedScheduled, 0.05),
        (TaskKind::Upcoming, 0.35),
        (TaskKind::Inbox, 0.20),
    ];
    for (kind, share) in expected {
        let count = vault.tasks.iter().filter(|t| t.kind == kind).count();
        let actual = fraction(count, vault.tasks.len());
        assert!((actual - share).abs() < 0.02, "{kind:?}: {actual}");
    }
    let parsed: Vec<(TaskKind, Task)> = vault
        .tasks
        .iter()
        .map(|t| (t.kind, parse_task_line(&t.line).unwrap()))
        .collect();
    let mut closed_offsets = BTreeSet::new();
    let (mut undated, mut undated_repeats) = (0, 0);
    let (mut dated, mut dated_repeats, mut after_repeats) = (0, 0, 0);
    for (kind, task) in &parsed {
        let dates = task.dates;
        if *kind == TaskKind::Overdue {
            let due = dates.due.unwrap();
            assert!(due < today && today.until(due).unwrap().get_days() >= -60);
            assert!(dates.sched.is_none_or(|s| s <= due));
        }
        if matches!(kind, TaskKind::Done | TaskKind::Cancelled) {
            for (field, date) in [("sched", dates.sched), ("due", dates.due)] {
                if let Some(date) = date {
                    let sign = today.until(date).unwrap().get_days().signum();
                    closed_offsets.insert((field, sign));
                }
            }
        }
        if dates.sched.is_none() && dates.due.is_none() {
            undated += 1;
            match task.repeat {
                None => {}
                Some(RepeatRule::After(_)) => undated_repeats += 1,
                Some(RepeatRule::Every(_)) => panic!("@every without a date"),
            }
        } else {
            dated += 1;
            if let Some(rule) = task.repeat {
                dated_repeats += 1;
                after_repeats += usize::from(matches!(rule, RepeatRule::After(_)));
            }
        }
    }
    assert_eq!(closed_offsets.len(), 6);
    assert!((fraction(undated_repeats, undated) - 0.05).abs() < 0.015);
    assert!((fraction(dated_repeats, dated) - 0.20).abs() < 0.02);
    assert!((fraction(after_repeats, dated_repeats) - 0.20).abs() < 0.04);
    let (mut first, mut later, mut indented) = (0, 0, 0);
    for note in &vault.notes {
        let lines: Vec<&str> = note.text.lines().collect();
        let Some(start) = lines.iter().position(|l| *l == "## Tasks") else {
            continue;
        };
        let tasks = lines[start + 2..]
            .iter()
            .take_while(|l| parse_task_line(l).is_some());
        for (i, line) in tasks.enumerate() {
            if i == 0 {
                first += 1;
                assert!(line.starts_with("- ["), "{line}");
            } else {
                later += 1;
                indented += usize::from(line.starts_with("  - ["));
            }
        }
    }
    assert!(first > 0);
    assert!((fraction(indented, later) - 0.15).abs() < 0.02);
}

#[test]
fn today_range_boundaries() {
    let at = |today: Date| {
        generate(&Config {
            today,
            ..config(2, 20, 1)
        })
    };
    assert!(at(date(1, 2, 4)).is_ok());
    assert!(matches!(
        at(date(1, 2, 3)),
        Err(GenError::TodayOutOfRange(_))
    ));
    assert!(at(date(9998, 11, 26)).is_ok());
    assert!(matches!(
        at(date(9998, 11, 27)),
        Err(GenError::TodayOutOfRange(_))
    ));
    assert!(matches!(
        at(date(-5, 1, 1)),
        Err(GenError::TodayOutOfRange(_))
    ));
}

#[test]
fn bad_configs_are_typed_errors() {
    assert!(validate(&config(MAX_NOTES, 0, 1)).is_ok());
    assert!(matches!(
        validate(&config(MAX_NOTES + 1, 0, 1)),
        Err(GenError::TooManyNotes(_))
    ));
    assert!(matches!(generate(&config(0, 0, 1)), Err(GenError::NoNotes)));
    assert!(matches!(
        generate(&config(1_000_001, 0, 1)),
        Err(GenError::TooManyNotes(1_000_001))
    ));
    assert!(matches!(
        generate(&Config {
            links_per_note: 1001,
            ..config(2, 0, 1)
        }),
        Err(GenError::TooManyLinks(1001))
    ));
    assert!(
        generate(&Config {
            links_per_note: 1000,
            ..config(2, 0, 1)
        })
        .is_ok()
    );
    assert!(validate(&config(1, MAX_TASKS, 1)).is_ok());
    assert!(matches!(
        validate(&config(1, MAX_TASKS + 1, 1)),
        Err(GenError::TooManyTasks(n)) if n == MAX_TASKS + 1
    ));
    assert!(matches!(
        generate(&config(1, usize::MAX, 1)),
        Err(GenError::TooManyTasks(usize::MAX))
    ));
    assert!(USAGE.contains(&format!("(1..={MAX_NOTES})")));
    assert!(USAGE.contains(&format!("(0..={MAX_TASKS})")));
    assert!(USAGE.contains(&format!("(0..={MAX_LINKS_PER_NOTE}, default 5)")));
}

#[test]
fn total_link_bound_is_checked_before_generating() {
    let with = |notes: usize, links_per_note: usize, hub_inbound: usize| Config {
        links_per_note,
        hub_inbound,
        ..config(notes, 0, 1)
    };
    for (config, bound) in [
        (with(1, 0, 0), 1),
        (with(1, 1000, 200), 2001),
        (with(2, 0, 200), 3),
        (with(10, 3, 4), 74),
        (with(10, 3, 9), 79),
        (with(10, 3, 50), 79),
        (with(10, 3, usize::MAX), 79),
        (config(10_000, 50_000, 1), 110_200),
        (with(MAX_NOTES, MAX_LINKS_PER_NOTE, 200), 2_001_000_200),
    ] {
        assert_eq!(link_bound(&config), bound, "{config:?}");
    }
    assert!(validate(&config(10_000, 50_000, 1)).is_ok());
    assert!(validate(&with(10_000, 100, 200)).is_ok());
    assert_eq!(link_bound(&config(MAX_NOTES, 0, 1)), 11_000_200);
    assert!(validate(&with(800_000, 7, 0)).is_ok());
    assert_eq!(link_bound(&with(800_000, 7, 0)), MAX_TOTAL_LINKS);
    assert!(matches!(
        validate(&with(800_000, 7, 1)),
        Err(GenError::TooManyTotalLinks(n)) if n == MAX_TOTAL_LINKS + 1
    ));
    assert!(matches!(
        validate(&with(MAX_NOTES, MAX_LINKS_PER_NOTE, 200)),
        Err(GenError::TooManyTotalLinks(2_001_000_200))
    ));
    assert!(matches!(
        generate(&with(MAX_NOTES, MAX_LINKS_PER_NOTE, 200)),
        Err(GenError::TooManyTotalLinks(2_001_000_200))
    ));
    assert_eq!(
        GenError::TooManyTotalLinks(MAX_TOTAL_LINKS + 1).to_string(),
        format!(
            "these arguments allow up to {} links (notes x (2 x links-per-note + 1) + min(hub-inbound, notes - 1)); the maximum is {MAX_TOTAL_LINKS}",
            MAX_TOTAL_LINKS + 1
        )
    );
    assert!(USAGE.contains(&format!(
        "Total links are bounded by notes x (2K + 1) + min(H, notes - 1), which must be at most {MAX_TOTAL_LINKS}."
    )));
}

#[test]
fn huge_total_links_fail_fast_on_the_cli() {
    let dir = temp();
    let out = dir.path().join("v");
    let run = cli(&[
        "--out",
        out.to_str().unwrap(),
        "--notes",
        "1000000",
        "--tasks",
        "0",
        "--seed",
        "1",
        "--links-per-note",
        "1000",
    ]);
    assert_eq!(run.status.code(), Some(1));
    assert!(
        String::from_utf8(run.stderr)
            .unwrap()
            .contains("these arguments allow up to 2001000200 links")
    );
    assert!(!out.exists());
}

#[test]
fn non_utf8_arguments_are_usage_errors() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let bad = || OsString::from_vec(b"v\xff".to_vec());
    assert_eq!(
        utf8_args([OsString::from("--out"), bad()]),
        Err(UsageError::NotUtf8("v\u{fffd}".into()))
    );
    assert_eq!(
        utf8_args([OsString::from("--out"), OsString::from("v")]),
        Ok(vec!["--out".to_owned(), "v".to_owned()])
    );
    assert_eq!(utf8_args(Vec::new()), Ok(Vec::new()));

    let dir = temp();
    let run = Command::new(env!("CARGO_BIN_EXE_gen-vault"))
        .arg("--out")
        .arg(bad())
        .args(["--notes", "1", "--tasks", "0", "--seed", "1"])
        .current_dir(dir.path())
        .output()
        .expect("gen-vault binary runs");
    assert_eq!(run.status.code(), Some(2));
    let stderr = String::from_utf8(run.stderr).unwrap();
    assert!(
        stderr
            .starts_with("gen-vault: argument \"v\u{fffd}\" is not valid UTF-8\nusage: gen-vault"),
        "{stderr}"
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    assert!(USAGE.contains("Arguments must be valid UTF-8."));
}

#[test]
fn hub_inbound_is_capped_at_other_notes() {
    assert_eq!(
        args(&[
            "--out",
            "o",
            "--notes",
            "3",
            "--tasks",
            "0",
            "--seed",
            "1",
            "--hub-inbound",
            "18446744073709551615"
        ])
        .unwrap()
        .config
        .hub_inbound,
        usize::MAX
    );
    for hub_inbound in [49, 50, 1000, usize::MAX] {
        let config = Config {
            links_per_note: 0,
            hub_inbound,
            ..config(50, 0, 3)
        };
        let vault = generate(&config).unwrap();
        check_vault(&vault, &config);
        let mut sources: HashMap<usize, BTreeSet<usize>> = HashMap::new();
        for link in &vault.links {
            sources.entry(link.target).or_default().insert(link.source);
        }
        let widest = sources.values().map(BTreeSet::len).max().unwrap();
        assert_eq!(widest, 49, "{hub_inbound}");
    }
    assert!(USAGE.contains("any whole number is accepted, and it is capped at notes - 1"));
}

#[test]
fn huge_task_count_fails_fast_on_the_cli() {
    let dir = temp();
    let out = dir.path().join("v");
    let run = cli(&[
        "--out",
        out.to_str().unwrap(),
        "--notes",
        "1",
        "--tasks",
        "18446744073709551615",
        "--seed",
        "1",
    ]);
    assert_eq!(run.status.code(), Some(1));
    assert!(
        String::from_utf8(run.stderr)
            .unwrap()
            .contains("--tasks must be at most 5000000")
    );
    assert!(!out.exists());
}

#[test]
fn empty_out_is_a_usage_error() {
    let dir = temp();
    fs::write(dir.path().join("keep.txt"), "mine").unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_gen-vault"))
        .args(["--out", "", "--notes", "3", "--tasks", "2", "--seed", "9"])
        .current_dir(dir.path())
        .output()
        .expect("gen-vault binary runs");
    assert_eq!(run.status.code(), Some(2));
    assert!(
        String::from_utf8(run.stderr)
            .unwrap()
            .contains("--out must not be empty")
    );
    assert_eq!(read_tree(dir.path()).len(), 1);
    assert_eq!(args(&["--out", ""]), Err(UsageError::EmptyOut));
}

#[test]
fn empty_out_path_is_rejected_by_write_vault() {
    let vault = generate(&config(2, 0, 1)).unwrap();
    for force in [false, true] {
        assert!(matches!(
            write_vault(&vault, Path::new(""), force),
            Err(GenError::Io { path, source })
                if path.as_os_str().is_empty() && source.kind() == std::io::ErrorKind::NotFound
        ));
    }
    let cwd = std::env::current_dir().unwrap();
    for note in &vault.notes {
        assert!(!cwd.join(&note.path).exists());
    }
}

#[test]
fn non_empty_dir_is_refused_without_force() {
    let dir = temp();
    fs::write(dir.path().join("keep.txt"), "mine").unwrap();
    let vault = generate(&config(5, 5, 1)).unwrap();
    let error = write_vault(&vault, dir.path(), false).unwrap_err();
    assert!(matches!(&error, GenError::NotEmpty(p) if p == dir.path()));
    assert_eq!(read_tree(dir.path()).len(), 1);
    write_vault(&vault, dir.path(), true).unwrap();
    let tree = read_tree(dir.path());
    assert_eq!(tree.len(), 6);
    assert_eq!(tree[Path::new("keep.txt")], b"mine");
    write_vault(&vault, &dir.path().join("fresh/nested"), false).unwrap();
    assert_eq!(read_tree(&dir.path().join("fresh/nested")).len(), 5);
    let empty = dir.path().join("empty");
    fs::create_dir(&empty).unwrap();
    write_vault(&vault, &empty, false).unwrap();
}

#[test]
fn out_dir_errors() {
    let dir = temp();
    let file = dir.path().join("file");
    fs::write(&file, "x").unwrap();
    let vault = generate(&config(2, 0, 1)).unwrap();
    assert!(matches!(
        write_vault(&vault, &file, true),
        Err(GenError::NotADirectory(p)) if p == file
    ));
    assert!(matches!(
        write_vault(&vault, &file.join("below"), false),
        Err(GenError::Io { path, .. }) if path == file.join("below")
    ));
}

fn args(list: &[&str]) -> Result<gen_vault::cli::Args, UsageError> {
    parse_args(list.iter().map(|s| (*s).to_owned()))
}

#[test]
fn usage_errors() {
    let base = ["--out", "o", "--notes", "3", "--tasks", "4", "--seed", "5"];
    let ok = args(&base).unwrap();
    assert_eq!(ok.out, PathBuf::from("o"));
    assert!(!ok.force);
    assert_eq!(ok.config, config(3, 4, 5));
    let full = args(&[
        "--force",
        "--today",
        "2030-01-02",
        "--links-per-note",
        "0",
        "--hub-inbound",
        "7",
        "--seed",
        "18446744073709551615",
        "--out",
        "o",
        "--notes",
        "3",
        "--tasks",
        "4",
    ])
    .unwrap();
    assert!(full.force);
    assert_eq!(full.config.today, date(2030, 1, 2));
    assert_eq!(full.config.links_per_note, 0);
    assert_eq!(full.config.hub_inbound, 7);
    assert_eq!(full.config.seed, u64::MAX);
    assert_eq!(args(&["--help"]), Err(UsageError::Help));
    assert_eq!(args(&["-h"]), Err(UsageError::Help));
    assert_eq!(
        args(&["--bogus"]),
        Err(UsageError::Unknown("--bogus".into()))
    );
    assert_eq!(
        args(&["--out"]),
        Err(UsageError::MissingValue("--out".into()))
    );
    for (flag, value) in [
        ("--notes", "-1"),
        ("--notes", "+1"),
        ("--tasks", "1e3"),
        ("--seed", "18446744073709551616"),
        ("--hub-inbound", ""),
    ] {
        assert_eq!(
            args(&[flag, value]),
            Err(UsageError::NotANumber {
                flag: flag.into(),
                value: value.into()
            })
        );
    }
    assert_eq!(
        args(&["--today", "tomorrow"]),
        Err(UsageError::BadToday("tomorrow".into()))
    );
    assert_eq!(
        args(&["--seed", "1", "--seed", "2"]),
        Err(UsageError::Repeated("--seed".into()))
    );
    assert_eq!(
        args(&["--force", "--force"]),
        Err(UsageError::Repeated("--force".into()))
    );
    for missing in ["--out", "--notes", "--tasks", "--seed"] {
        let i = base.iter().position(|a| *a == missing).unwrap();
        let without: Vec<&str> = base[..i].iter().chain(&base[i + 2..]).copied().collect();
        assert_eq!(args(&without), Err(UsageError::Missing(missing)));
    }
}

fn cli(list: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_gen-vault"))
        .args(list)
        .output()
        .expect("gen-vault binary runs")
}

#[test]
fn cli_exit_codes() {
    let dir = temp();
    let out = dir.path().join("v");
    let out_str = out.to_str().unwrap();
    let run = cli(&[
        "--out", out_str, "--notes", "120", "--tasks", "600", "--seed", "4",
    ]);
    assert!(run.status.success());
    let stdout = String::from_utf8(run.stdout).unwrap();
    assert!(
        stdout.starts_with("wrote 120 notes, 600 tasks, "),
        "{stdout}"
    );
    let tree = read_tree(&out);
    assert_eq!(tree.len(), 120);
    let again = dir.path().join("w");
    assert!(
        cli(&[
            "--out",
            again.to_str().unwrap(),
            "--notes",
            "120",
            "--tasks",
            "600",
            "--seed",
            "4"
        ])
        .status
        .success()
    );
    assert_eq!(read_tree(&again), tree);
    let refused = cli(&[
        "--out", out_str, "--notes", "1", "--tasks", "0", "--seed", "4",
    ]);
    assert_eq!(refused.status.code(), Some(1));
    assert!(
        String::from_utf8(refused.stderr)
            .unwrap()
            .contains("--force")
    );
    assert_eq!(read_tree(&out), tree);
    let usage = cli(&["--notes", "x"]);
    assert_eq!(usage.status.code(), Some(2));
    assert!(
        String::from_utf8(usage.stderr)
            .unwrap()
            .contains("usage: gen-vault")
    );
    let help = cli(&["--help"]);
    assert_eq!(help.status.code(), Some(0));
    assert!(
        String::from_utf8(help.stdout)
            .unwrap()
            .starts_with("usage: gen-vault")
    );
    let zero = cli(&[
        "--out",
        dir.path().join("z").to_str().unwrap(),
        "--notes",
        "0",
        "--tasks",
        "0",
        "--seed",
        "1",
    ]);
    assert_eq!(zero.status.code(), Some(1));
    assert!(!dir.path().join("z").exists());
}

#[test]
fn relative_paths() {
    let cases = [
        ("a.md", "b.md", "b.md"),
        ("a.md", "x/y/b.md", "x/y/b.md"),
        ("x/y/a.md", "b.md", "../../b.md"),
        ("x/y/a.md", "x/z/b.md", "../z/b.md"),
        ("x/y/a.md", "x/y/b.md", "b.md"),
        ("x/a.md", "xy/b.md", "../xy/b.md"),
        ("x/y/a.md", "x/b.md", "../b.md"),
        ("n.md/a.md", "n.md", "../n.md"),
    ];
    for (from, to, expected) in cases {
        assert_eq!(relative_path(from, to), expected, "{from} -> {to}");
        assert_eq!(resolve(from, expected), to);
    }
}

#[test]
fn destination_escaping() {
    assert_eq!(escape_destination("a > b.md"), "a \\> b.md");
    assert_eq!(escape_destination("<a\\b>"), "\\<a\\\\b\\>");
    assert_eq!(escape_destination("Cafe\u{301}.md"), "Cafe\u{301}.md");
    for raw in ["a > b.md", "<a\\b>", "plain"] {
        assert_eq!(unescape(&escape_destination(raw)), raw);
    }
    let note_links = links_in("[x](<a \\> b.md>) and [y](<c.md>)");
    assert_eq!(note_links, ["a > b.md", "c.md"]);
    let mut by_target: HashMap<usize, usize> = HashMap::new();
    for link in generate(&config(30, 0, 2)).unwrap().links {
        *by_target.entry(link.target).or_default() += 1;
    }
    assert!(by_target.values().any(|&c| c >= 20));
}

fn note_rows(path: &VaultPath, text: &str) -> Vec<Row> {
    let mut rows = Vec::new();
    let mut offset = 0;
    for line in text.split('\n') {
        let content = line.strip_suffix('\r').unwrap_or(line);
        if let Some(task) = parse_task_line(content) {
            let body = content.trim_start_matches(' ');
            let task_text: String = body[6..]
                .split(' ')
                .filter(|w| !w.starts_with('#') && !w.starts_with('!') && !w.starts_with('@'))
                .collect::<Vec<_>>()
                .join(" ");
            rows.push(Row {
                loc: Loc {
                    path: path.clone(),
                    byte_offset: offset,
                },
                state: task.state,
                priority: task.priority,
                dates: task.dates,
                repeat: task.repeat,
                invalid_tokens: 0,
                repeat_past_max: false,
                text: task_text,
            });
        }
        offset += line.len() + 1;
    }
    rows
}

const VISIBLE_ROWS: usize = 200;

type OpenView = fn(&AgendaIndex) -> Vec<&Row>;

fn median_and_max(mut samples: Vec<Duration>) -> (Duration, Duration) {
    samples.sort_unstable();
    (samples[samples.len() / 2], samples[samples.len() - 1])
}

#[test]
#[ignore = "timing on the full 10k-note vault; run in release with --ignored"]
fn agenda_index_timing_on_full_vault() {
    let config = config(10_000, 50_000, 42);
    let today = config.today;
    let vault = generate(&config).unwrap();
    let paths: Vec<VaultPath> = vault
        .notes
        .iter()
        .map(|n| VaultPath::new(&n.path))
        .collect();
    let rows: Vec<Row> = vault
        .notes
        .iter()
        .zip(&paths)
        .flat_map(|(note, path)| note_rows(path, &note.text))
        .collect();
    assert_eq!(rows.len(), 50_000);
    let started = Instant::now();
    let mut index = AgendaIndex::build(rows, TaskDate::new(today).expect("generated today"))
        .expect("generated locations are unique");
    let build = started.elapsed();
    let kinds = [
        SectionKind::Overdue,
        SectionKind::Today,
        SectionKind::Upcoming,
        SectionKind::Inbox,
    ];
    let sizes: Vec<usize> = kinds.iter().map(|&k| index.count(k)).collect();
    let rolled = index
        .today_rows()
        .filter(|r| r.dates.placement().is_some_and(|p| p < today))
        .count();
    assert!(rolled >= 1000, "{rolled}");
    let views: [(&str, OpenView); 5] = [
        ("Overdue head", |index| {
            index
                .overdue()
                .chain(index.today_rows())
                .chain(index.upcoming())
                .chain(index.inbox())
                .take(VISIBLE_ROWS)
                .collect()
        }),
        ("Today head", |index| {
            index
                .today_rows()
                .chain(index.upcoming())
                .chain(index.inbox())
                .take(VISIBLE_ROWS)
                .collect()
        }),
        ("Upcoming head", |index| {
            index
                .upcoming()
                .chain(index.inbox())
                .take(VISIBLE_ROWS)
                .collect()
        }),
        ("Inbox head", |index| {
            index.inbox().take(VISIBLE_ROWS).collect()
        }),
        ("every section head", |index| {
            let each = VISIBLE_ROWS / 4;
            index
                .overdue()
                .take(each)
                .chain(index.today_rows().take(each))
                .chain(index.upcoming().take(each))
                .chain(index.inbox().take(each))
                .collect()
        }),
    ];
    let mut open_report = Vec::new();
    for (name, view) in views {
        let mut opens = Vec::new();
        let mut shown = Vec::new();
        for _ in 0..200 {
            let started = Instant::now();
            let visible = view(&index);
            let headers: Vec<(usize, usize)> = kinds
                .iter()
                .map(|&k| (index.count(k), index.flagged(k)))
                .collect();
            opens.push(started.elapsed());
            assert_eq!(headers.len(), 4);
            shown = visible;
        }
        assert_eq!(shown.len(), VISIBLE_ROWS, "{name}");
        let rolled_visible = shown
            .iter()
            .filter(|r| {
                r.state == TaskState::Open
                    && r.dates.due.is_none_or(|due| due >= today)
                    && r.dates.placement().is_some_and(|p| p < today)
            })
            .count();
        if name == "Today head" || name == "every section head" {
            assert!(rolled_visible > 0, "{name} shows no rolled-forward task");
        }
        let (median, max) = median_and_max(opens);
        assert!(median < Duration::from_millis(1), "{name}: {median:?}");
        open_report.push(format!(
            "{name} median {median:?} max {max:?} ({rolled_visible} rolled forward visible)"
        ));
    }
    let edited: Vec<usize> = (0..vault.notes.len())
        .filter(|&n| vault.notes[n].text.contains("\n- [ ] "))
        .take(1000)
        .collect();
    assert_eq!(edited.len(), 1000);
    let mut saves = Vec::new();
    for &n in &edited[..500] {
        let text = vault.notes[n].text.replacen("\n- [ ] ", "\n- [x] ", 1);
        let at = vault.notes[n].text.find("\n- [ ] ").expect("open task") + 1;
        let started = Instant::now();
        let reparsed = note_rows(&paths[n], &text);
        index
            .apply_file(&paths[n], reparsed)
            .expect("reparsed note is well formed");
        let row = index
            .row(&Loc {
                path: paths[n].clone(),
                byte_offset: at,
            })
            .expect("edited row is indexed");
        saves.push(started.elapsed());
        assert_eq!(row.state, TaskState::Done);
    }
    let (save_median, save_max) = median_and_max(saves);
    let mut own_saves = Vec::new();
    for &n in &edited[500..] {
        let text = vault.notes[n].text.replacen("\n- [ ] ", "\n- [-] ", 1);
        let at = vault.notes[n].text.find("\n- [ ] ").expect("open task") + 1;
        let target = Loc {
            path: paths[n].clone(),
            byte_offset: at,
        };
        let started = Instant::now();
        let ticket = index.act(&target, Action::Cancel).expect("open task");
        let reparsed = note_rows(&paths[n], &text);
        index
            .succeed(
                ticket,
                &paths[n],
                reparsed,
                Edit {
                    start: at,
                    old_len: 6,
                    new_len: 6,
                },
            )
            .expect("reparsed note is well formed");
        let row = index.row(&target).expect("edited row is indexed");
        own_saves.push(started.elapsed());
        assert_eq!(row.state, TaskState::Cancelled);
    }
    let (own_median, own_max) = median_and_max(own_saves);
    println!(
        "agenda index on 10k notes / 50k tasks: build {build:?}; sections {sizes:?}, {rolled} rolled forward in Today, {VISIBLE_ROWS} visible rows per open; opens: {}; external save->row median {save_median:?} max {save_max:?} over 500 saves; own-write act+succeed->row median {own_median:?} max {own_max:?} over 500 saves",
        open_report.join("; ")
    );
    assert!(save_max < Duration::from_millis(16), "{save_max:?}");
    assert!(own_max < Duration::from_millis(16), "{own_max:?}");
}

const NOT_UTF8: &[&[u8]] = &[b"\xff", b"\xc3", b"\xed\xa0\x80", b"\xf0\x9f"];

fn around(limit: usize) -> impl Strategy<Value = usize> {
    prop_oneof![
        3 => 0..=limit.min(50),
        2 => limit.saturating_sub(3)..=limit.saturating_add(3),
        1 => Just(usize::MAX),
        1 => any::<usize>(),
    ]
}

fn around_the_link_limit() -> impl Strategy<Value = (usize, usize)> {
    (0..=MAX_LINKS_PER_NOTE, 0usize..4, any::<bool>()).prop_map(|(links, off, over)| {
        let notes = MAX_TOTAL_LINKS / (2 * links + 1);
        let notes = if over {
            notes + off
        } else {
            notes.saturating_sub(off)
        };
        (notes, links)
    })
}

proptest! {
    #![proptest_config(fixed_seed::cases(2000))]

    #[test]
    fn a_config_is_accepted_exactly_when_every_count_and_the_total_links_are_within_their_limits(
        (notes, links_per_note) in prop_oneof![
            (around(MAX_NOTES), around(MAX_LINKS_PER_NOTE)),
            around_the_link_limit(),
        ],
        tasks in around(MAX_TASKS),
        hub_inbound in around(MAX_TOTAL_LINKS),
    ) {
        let config = Config { links_per_note, hub_inbound, ..config(notes, tasks, 1) };
        let (n, k, h) = (notes as u128, links_per_note as u128, hub_inbound as u128);
        let links = n.saturating_mul(2 * k + 1).saturating_add(h.min(n.saturating_sub(1)));
        let expected = if notes == 0 {
            Some(GenError::NoNotes)
        } else if notes > 1_000_000 {
            Some(GenError::TooManyNotes(notes))
        } else if tasks > 5_000_000 {
            Some(GenError::TooManyTasks(tasks))
        } else if links_per_note > 1000 {
            Some(GenError::TooManyLinks(links_per_note))
        } else if links > 12_000_000 {
            Some(GenError::TooManyTotalLinks(links as usize))
        } else {
            None
        };
        let seen = validate(&config).err();
        prop_assert_eq!(seen.as_ref().map(GenError::to_string), expected.as_ref().map(GenError::to_string));
        if seen.is_some() {
            let generated = generate(&config).err();
            prop_assert_eq!(generated.map(|e| e.to_string()), expected.map(|e| e.to_string()));
        }
    }

    #[test]
    fn arguments_in_any_order_are_read_back_and_an_empty_out_is_always_refused(
        out in prop_oneof![Just(String::new()), "\\PC{1,12}"],
        (notes, tasks, seed) in any::<(usize, usize, u64)>(),
        (links, hub) in any::<(Option<usize>, Option<usize>)>(),
        force in any::<bool>(),
        order in Just((0..7).collect::<Vec<usize>>()).prop_shuffle(),
    ) {
        let pair = |flag: &str, value: String| vec![flag.to_owned(), value];
        let groups = [
            pair("--out", out.clone()),
            pair("--notes", notes.to_string()),
            pair("--tasks", tasks.to_string()),
            pair("--seed", seed.to_string()),
            links.map_or_else(Vec::new, |k| pair("--links-per-note", k.to_string())),
            hub.map_or_else(Vec::new, |h| pair("--hub-inbound", h.to_string())),
            if force { vec!["--force".to_owned()] } else { Vec::new() },
        ];
        let seen = parse_args(order.iter().flat_map(|i| groups[*i].clone()));
        if out.is_empty() {
            prop_assert_eq!(seen, Err(UsageError::EmptyOut));
        } else {
            let seen = seen.expect("every value is valid");
            prop_assert_eq!((seen.out, seen.force), (PathBuf::from(out), force));
            let expected = Config {
                links_per_note: links.unwrap_or(5),
                hub_inbound: hub.unwrap_or(200),
                ..config(notes, tasks, seed)
            };
            prop_assert_eq!(seen.config, expected);
        }
    }

    #[test]
    fn arguments_of_any_bytes_are_read_or_refused_by_the_first_that_is_not_utf8(
        args in prop::collection::vec(
            prop_oneof![
                2 => any::<String>().prop_map(String::into_bytes),
                1 => prop::collection::vec(any::<u8>(), 0..6),
                1 => (any::<String>(), prop::sample::select(NOT_UTF8), any::<String>())
                    .prop_map(|(a, bad, b)| [a.as_bytes(), bad, b.as_bytes()].concat()),
            ],
            0..5,
        ),
    ) {
        use std::os::unix::ffi::OsStringExt;
        let seen = utf8_args(args.iter().cloned().map(std::ffi::OsString::from_vec));
        let expected = args
            .iter()
            .map(|arg| {
                std::str::from_utf8(arg)
                    .map(str::to_owned)
                    .map_err(|_| UsageError::NotUtf8(String::from_utf8_lossy(arg).into_owned()))
            })
            .collect::<Result<Vec<String>, UsageError>>();
        prop_assert_eq!(seen, expected);
    }
}
