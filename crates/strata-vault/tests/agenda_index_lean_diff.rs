use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader, Write};
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use jiff::ToSpan;
use jiff::civil::Date;
use strata_vault::agenda::{Priority, SectionKind, Task, TaskState, agenda};
use strata_vault::agenda_index::{
    Action, AgendaIndex, Edit, IndexError, Loc, Refusal, Row, TaskDate, VaultPath, WriteTicket,
};
use strata_vault::dates::{Interval, RepeatRule, Unit};
use strata_vault::registry::overlap::path_key;
use strata_vault::repeat::TaskDates;

const INPUT_SPACE: &[(&str, &str)] = &[
    (
        "paths that tie when case- and Unicode-folded (a.md/A.md, NFC/NFD), '.' versus '/'",
        "agenda_index_matches_lean_model",
    ),
    (
        "today near 0000-01-01, 2024-02-29, 2026-12-31 and 9999-12-31; task dates within 4 days of today",
        "agenda_index_matches_lean_model",
    ),
    (
        "sched only, due only, both, sched after due, due today with a future sched, neither",
        "agenda_index_matches_lean_model",
    ),
    (
        "open, done and cancelled; all four priorities; equal keys broken by path then offset",
        "agenda_index_matches_lean_model",
    ),
    (
        "invalid-token counts 0..2 and the RepeatPastMax flag in every section",
        "agenda_index_matches_lean_model",
    ),
    (
        "repeats that advance, repeats that overflow 9999-12-31 by sched or by due only",
        "agenda_index_matches_lean_model",
    ),
    (
        "every action on open, closed and missing rows; defer one day at 9999-12-31",
        "agenda_index_matches_lean_model",
    ),
    (
        "date changes forward, backward, by zero days and by many days",
        "agenda_index_matches_lean_model",
    ),
    (
        "file updates that keep, edit, drop, add and shift tasks, interleaved with pending writes",
        "agenda_index_matches_lean_model",
    ),
    (
        "writes that fail, succeed with a reparse, are stacked on one row, are superseded, are resolved twice",
        "agenda_index_matches_lean_model",
    ),
    (
        "successes whose edit grows, shrinks or keeps the line, shifting other pending rows; edits before, at and after them",
        "agenda_index_matches_lean_model",
    ),
    (
        "pending rows that vanish from the reparse or fall inside the edited bytes; external updates mid-flight",
        "agenda_index_matches_lean_model",
    ),
    (
        "wrong-path succeed rejections, pure-deletion remaps (new_len == 0), and text-mismatch drops",
        "agenda_index_matches_lean_model",
    ),
    (
        "pure agenda: random lists with all task states and the days-ago label",
        "agenda_index_matches_lean_model",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("agenda_index_lean_diff.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }

    fn chance(&mut self, numerator: usize, denominator: usize) -> bool {
        self.below(denominator) < numerator
    }
}

const PATHS: &[&str] = &[
    "a.md",
    "A.md",
    "b.md",
    "B.md",
    "\u{e9}.md",
    "e\u{301}.md",
    "a/b.md",
    "a.b.md",
    "z.md",
];

struct Paths {
    vault: Vec<VaultPath>,
    rank: HashMap<VaultPath, usize>,
}

impl Paths {
    fn new() -> Paths {
        let mut order: Vec<&str> = PATHS.to_vec();
        order.sort_by_key(|p| (path_key(p, false), p.as_bytes().to_vec()));
        let vault: Vec<VaultPath> = PATHS.iter().map(|p| VaultPath::new(*p)).collect();
        let rank = PATHS
            .iter()
            .zip(&vault)
            .map(|(p, v)| {
                let r = order.iter().position(|q| q == p).expect("pool path");
                (v.clone(), r)
            })
            .collect();
        Paths { vault, rank }
    }

    fn rank(&self, path: &VaultPath) -> usize {
        self.rank[path]
    }
}

fn show_date(date: Date) -> String {
    format!("{}-{}-{}", date.year(), date.month(), date.day())
}

fn show_opt(date: Option<Date>) -> String {
    date.map_or("-".to_owned(), show_date)
}

fn show_rule(rule: Option<RepeatRule>) -> String {
    let unit = |u: Unit| match u {
        Unit::Day => "d",
        Unit::Week => "w",
        Unit::Month => "m",
        Unit::Year => "y",
    };
    match rule {
        None => "-".to_owned(),
        Some(RepeatRule::Every(iv)) => format!("e{}{}", iv.count, unit(iv.unit)),
        Some(RepeatRule::After(iv)) => format!("a{}{}", iv.count, unit(iv.unit)),
    }
}

fn show_state(state: TaskState) -> &'static str {
    match state {
        TaskState::Open => "o",
        TaskState::Done => "d",
        TaskState::Cancelled => "c",
    }
}

fn show_priority(priority: Option<Priority>) -> &'static str {
    match priority {
        Some(Priority::High) => "h",
        Some(Priority::Med) => "m",
        None => "n",
        Some(Priority::Low) => "l",
    }
}

fn show_loc(paths: &Paths, loc: &Loc) -> String {
    format!("{}:{}", paths.rank(&loc.path), loc.byte_offset)
}

fn show_row(paths: &Paths, row: &Row) -> String {
    format!(
        "{}:{}:{}:{}:{}:{}:{}:{}:{}",
        show_loc(paths, &row.loc),
        show_state(row.state),
        show_priority(row.priority),
        show_opt(row.dates.sched),
        show_opt(row.dates.due),
        show_rule(row.repeat),
        row.invalid_tokens,
        u8::from(row.repeat_past_max),
        row.text
    )
}

fn show_section<'a>(paths: &Paths, tag: &str, rows: impl Iterator<Item = &'a Row>) -> String {
    let locs: Vec<String> = rows.map(|r| show_loc(paths, &r.loc)).collect();
    if locs.is_empty() {
        format!("{tag} -")
    } else {
        format!("{tag} {}", locs.join(","))
    }
}

fn show_counts(index: &AgendaIndex) -> String {
    format!(
        "F {},{},{},{}",
        index.flagged(SectionKind::Overdue),
        index.flagged(SectionKind::Today),
        index.flagged(SectionKind::Upcoming),
        index.flagged(SectionKind::Inbox)
    )
}

fn show_view(paths: &Paths, index: &AgendaIndex) -> String {
    assert_eq!(index.count(SectionKind::Overdue), index.overdue().count());
    assert_eq!(index.count(SectionKind::Today), index.today_rows().count());
    assert_eq!(index.count(SectionKind::Upcoming), index.upcoming().count());
    assert_eq!(index.count(SectionKind::Inbox), index.inbox().count());
    [
        show_section(paths, "O", index.overdue()),
        show_section(paths, "T", index.today_rows()),
        show_section(paths, "U", index.upcoming()),
        show_section(paths, "I", index.inbox()),
        show_counts(index),
    ]
    .join(" ")
}

fn show_index(paths: &Paths, index: &AgendaIndex) -> String {
    let mut rows: Vec<&Row> = index.rows().collect();
    rows.sort_by_key(|r| (paths.rank(&r.loc.path), r.loc.byte_offset));
    let store: Vec<String> = rows.iter().map(|r| show_row(paths, r)).collect();
    format!("{} # {}", show_view(paths, index), store.join(" "))
}

fn refusal_name(r: Refusal) -> &'static str {
    match r {
        Refusal::NotOnAgenda => "NotOnAgenda",
        Refusal::RepeatPastMax => "RepeatPastMax",
        Refusal::DeferPastMax => "DeferPastMax",
        Refusal::NoSuchToken => "NoSuchToken",
    }
}

fn td(date: Date) -> TaskDate {
    TaskDate::new(date).expect("generated dates are in range")
}

fn shifted(date: Date, days: i64) -> Option<Date> {
    let shifted = date.checked_add(days.days()).ok()?;
    (shifted.year() >= 0).then_some(shifted)
}

fn near(rng: &mut Rng, today: Date) -> Option<Date> {
    shifted(today, rng.below(9) as i64 - 4)
}

fn random_today(rng: &mut Rng) -> Date {
    let bases = [
        Date::new(2026, 12, 31).expect("valid"),
        Date::new(2024, 2, 29).expect("valid"),
        Date::new(9999, 12, 31).expect("valid"),
        Date::new(9999, 12, 28).expect("valid"),
        Date::new(0, 1, 3).expect("valid"),
    ];
    let base = rng.pick(&bases);
    shifted(base, rng.below(5) as i64 - 2).unwrap_or(base)
}

fn random_rule(rng: &mut Rng) -> Option<RepeatRule> {
    if rng.chance(2, 3) {
        return None;
    }
    let count = rng.pick(&[1u32, 1, 2, 7, 13, 100_000]);
    let iv = Interval {
        count: NonZeroU32::new(count).expect("positive"),
        unit: rng.pick(&[Unit::Day, Unit::Week, Unit::Month, Unit::Year]),
    };
    Some(if rng.chance(1, 4) {
        RepeatRule::After(iv)
    } else {
        RepeatRule::Every(iv)
    })
}

fn random_row(rng: &mut Rng, path: &VaultPath, offset: usize, today: Date) -> Row {
    Row {
        loc: Loc {
            path: path.clone(),
            byte_offset: offset,
        },
        state: rng.pick(&[
            TaskState::Open,
            TaskState::Open,
            TaskState::Open,
            TaskState::Done,
            TaskState::Cancelled,
        ]),
        priority: rng.pick(&[
            None,
            None,
            Some(Priority::High),
            Some(Priority::Med),
            Some(Priority::Low),
        ]),
        dates: TaskDates {
            sched: if rng.chance(1, 2) {
                near(rng, today)
            } else {
                None
            },
            due: if rng.chance(1, 2) {
                near(rng, today)
            } else {
                None
            },
        },
        repeat: random_rule(rng),
        invalid_tokens: rng.pick(&[0u32, 0, 0, 1, 2]),
        repeat_past_max: rng.chance(1, 6),
        text: rng.below(4).to_string(),
    }
}

fn random_file(rng: &mut Rng, path: &VaultPath, today: Date) -> Vec<Row> {
    let n = rng.below(5);
    let mut offsets: Vec<usize> = (0..8).collect();
    let mut rows = Vec::new();
    for _ in 0..n {
        let at = rng.below(offsets.len());
        let offset = offsets.swap_remove(at);
        rows.push(random_row(rng, path, offset, today));
    }
    rows
}

fn edited_file(rng: &mut Rng, current: &[Row], path: &VaultPath, today: Date) -> Vec<Row> {
    let shift = rng.pick(&[0usize, 0, 1, 3]);
    let mut rows: Vec<Row> = Vec::new();
    for row in current {
        match rng.below(6) {
            0 => {}
            1 => rows.push(random_row(rng, path, row.loc.byte_offset, today)),
            2 => {
                let mut r = row.clone();
                r.priority = rng.pick(&[None, Some(Priority::High), Some(Priority::Low)]);
                rows.push(r);
            }
            _ => rows.push(row.clone()),
        }
    }
    for r in &mut rows {
        if r.loc.byte_offset >= 2 {
            r.loc.byte_offset += shift;
        }
    }
    if rng.chance(1, 3) {
        let offset = 40 + rng.below(4);
        if rows.iter().all(|r| r.loc.byte_offset != offset) {
            rows.push(random_row(rng, path, offset, today));
        }
    }
    rows
}

fn random_edit(rng: &mut Rng) -> Edit {
    Edit {
        start: rng.below(9),
        old_len: rng.pick(&[0usize, 1, 1, 2, 3, 4]),
        new_len: rng.pick(&[0usize, 1, 1, 2, 3, 5, 17]),
    }
}

fn reparsed_file(
    rng: &mut Rng,
    current: &[Row],
    path: &VaultPath,
    today: Date,
    edit: Edit,
) -> Vec<Row> {
    let mut rows: Vec<Row> = Vec::new();
    for row in current {
        let Some(offset) = edit.remap(row.loc.byte_offset) else {
            continue;
        };
        if rows.iter().any(|r| r.loc.byte_offset == offset) {
            continue;
        }
        let mut r = row.clone();
        r.loc.byte_offset = offset;
        match rng.below(8) {
            0 => continue,
            1 => r = random_row(rng, path, offset, today),
            2 => r.priority = rng.pick(&[None, Some(Priority::High), Some(Priority::Low)]),
            3 => r.text = rng.below(4).to_string(),
            _ => {}
        }
        rows.push(r);
    }
    if rng.chance(1, 4) {
        let offset = 40 + rng.below(4);
        if rows.iter().all(|r| r.loc.byte_offset != offset) {
            rows.push(random_row(rng, path, offset, today));
        }
    }
    rows
}

fn show_file(paths: &Paths, path: &VaultPath, rows: &[Row]) -> String {
    let mut out = paths.rank(path).to_string();
    for r in rows {
        out.push(' ');
        out.push_str(&show_row(paths, r));
    }
    out
}

fn random_action(rng: &mut Rng, today: Date) -> Action {
    match rng.below(8) {
        0 | 1 => Action::Done,
        2 => Action::Defer(td(near(rng, today).unwrap_or(today))),
        3 | 4 => Action::DeferOneDay,
        5 => Action::Cancel,
        6 => Action::RemoveInvalidToken,
        _ => Action::RemoveRepeatToken,
    }
}

fn show_action(action: Action) -> String {
    match action {
        Action::Done => "x".to_owned(),
        Action::Defer(d) => format!("d{}", show_date(d.get())),
        Action::DeferOneDay => "n".to_owned(),
        Action::Cancel => "c".to_owned(),
        Action::RemoveInvalidToken => "i".to_owned(),
        Action::RemoveRepeatToken => "r".to_owned(),
    }
}

struct Case {
    input: String,
    expected: String,
}

fn index_case(rng: &mut Rng, paths: &Paths) -> Case {
    let mut today = random_today(rng);
    let used: Vec<VaultPath> = (0..1 + rng.below(4))
        .map(|_| paths.vault[rng.below(paths.vault.len())].clone())
        .collect();
    let mut init: Vec<Row> = Vec::new();
    let mut seen = Vec::new();
    for path in &used {
        if seen.contains(path) {
            continue;
        }
        seen.push(path.clone());
        init.extend(random_file(rng, path, today));
    }
    let mut input = format!("R {}", show_date(today));
    for r in &init {
        input.push(' ');
        input.push_str(&show_row(paths, r));
    }
    let mut index =
        AgendaIndex::build(init, td(today)).expect("generated rows have unique locations");
    let mut outputs = vec![show_index(paths, &index)];
    let mut tickets: BTreeMap<u64, WriteTicket> = BTreeMap::new();
    let mut issued: u64 = 0;
    let mut last_act: Option<Loc> = None;
    let mut ticket_paths: BTreeMap<u64, VaultPath> = BTreeMap::new();
    for _ in 0..rng.below(14) {
        let path = seen[rng.below(seen.len())].clone();
        let (op, result) = match rng.below(11) {
            0 | 1 => {
                let current: Vec<Row> = index
                    .rows()
                    .filter(|r| r.loc.path == path)
                    .cloned()
                    .collect();
                let rows = edited_file(rng, &current, &path, today);
                let op = format!("F {}", show_file(paths, &path, &rows));
                index
                    .apply_file(&path, rows)
                    .expect("generated file is well formed");
                (op, "-".to_owned())
            }
            2 => {
                today = match rng.below(4) {
                    0 => shifted(today, -(rng.below(4) as i64)).unwrap_or(today),
                    1 => random_today(rng),
                    _ => shifted(today, rng.below(4) as i64).unwrap_or(today),
                };
                index.set_today(td(today));
                (format!("D {}", show_date(today)), "-".to_owned())
            }
            3..=6 => {
                let locs: Vec<Loc> = index.rows().map(|r| r.loc.clone()).collect();
                let loc = match &last_act {
                    Some(prev) if rng.chance(1, 3) => prev.clone(),
                    _ if !locs.is_empty() && rng.chance(9, 10) => {
                        locs[rng.below(locs.len())].clone()
                    }
                    _ => Loc {
                        path: path.clone(),
                        byte_offset: 99,
                    },
                };
                let action = random_action(rng, today);
                let op = format!("A {} {}", show_loc(paths, &loc), show_action(action));
                let result = match index.act(&loc, action) {
                    Ok(ticket) => {
                        let id = ticket.id();
                        assert_eq!(id, issued);
                        issued += 1;
                        tickets.insert(id, ticket);
                        ticket_paths.insert(id, loc.path.clone());
                        last_act = Some(loc);
                        format!("W{id}")
                    }
                    Err(r) => format!("R{}", refusal_name(r)),
                };
                (op, result)
            }
            7 | 8 => {
                let id = if issued == 0 {
                    0
                } else {
                    rng.below(issued as usize + 1) as u64
                };
                if let Some(ticket) = tickets.remove(&id) {
                    index.fail(ticket);
                }
                (format!("K {id}"), "-".to_owned())
            }
            _ => {
                let outstanding: Vec<u64> = tickets.keys().copied().collect();
                let id = if !outstanding.is_empty() && rng.chance(3, 4) {
                    outstanding[rng.below(outstanding.len())]
                } else if issued == 0 {
                    0
                } else {
                    rng.below(issued as usize + 1) as u64
                };
                let path = match ticket_paths.get(&id) {
                    Some(own) if rng.chance(4, 5) => own.clone(),
                    _ => path,
                };
                let current: Vec<Row> = index
                    .rows()
                    .filter(|r| r.loc.path == path)
                    .cloned()
                    .collect();
                match tickets.remove(&id) {
                    Some(ticket) => {
                        let edit = random_edit(rng);
                        let rows = reparsed_file(rng, &current, &path, today, edit);
                        let op = format!(
                            "S {id} {} {} {} {}",
                            edit.start,
                            edit.old_len,
                            edit.new_len,
                            show_file(paths, &path, &rows)
                        );
                        match index.succeed(ticket, &path, rows, edit) {
                            Ok(()) => (op, "-".to_owned()),
                            Err(rejected) => {
                                assert_eq!(
                                    rejected.error,
                                    IndexError::WrongPath {
                                        file: path.clone(),
                                        task: rejected.ticket.path().clone(),
                                    }
                                );
                                tickets.insert(id, rejected.ticket);
                                (op, "EWrongPath".to_owned())
                            }
                        }
                    }
                    None => {
                        let rows = edited_file(rng, &current, &path, today);
                        let op = format!("F {}", show_file(paths, &path, &rows));
                        index
                            .apply_file(&path, rows)
                            .expect("generated file is well formed");
                        (op, "-".to_owned())
                    }
                }
            }
        };
        input.push_str(" | ");
        input.push_str(&op);
        outputs.push(format!("{result} # {}", show_index(paths, &index)));
    }
    for (_, ticket) in std::mem::take(&mut tickets) {
        index.fail(ticket);
    }
    Case {
        input,
        expected: outputs.join(" | "),
    }
}

fn agenda_case(rng: &mut Rng, paths: &Paths) -> Case {
    let today = random_today(rng);
    let mut rows: Vec<Row> = Vec::new();
    for (i, path) in paths.vault.iter().enumerate() {
        if rng.chance(1, 2) {
            for offset in 0..rng.below(3) {
                let mut row = random_row(rng, path, offset * 10 + i, today);
                row.repeat = None;
                rows.push(row);
            }
        }
    }
    let mut input = format!("G {}", show_date(today));
    for r in &rows {
        input.push(' ');
        input.push_str(&show_row(paths, r));
    }
    let tasks: Vec<Task> = rows
        .iter()
        .map(|r| Task {
            state: r.state,
            dates: r.dates,
            repeat: None,
            priority: r.priority,
            tags: Vec::new(),
            path: r.loc.path.path().to_path_buf(),
            byte_offset: r.loc.byte_offset,
        })
        .collect();
    let a = agenda(&tasks, today);
    let loc = |i: usize| show_loc(paths, &rows[i].loc);
    let list = |tag: &str, ids: Vec<usize>| {
        if ids.is_empty() {
            format!("{tag} -")
        } else {
            format!(
                "{tag} {}",
                ids.into_iter().map(loc).collect::<Vec<_>>().join(",")
            )
        }
    };
    let index = AgendaIndex::build(rows.clone(), td(today)).expect("unique locations");
    let ago: Vec<String> = a
        .today
        .iter()
        .map(|e| e.scheduled_days_ago.map_or(0, NonZeroU32::get).to_string())
        .collect();
    let expected = [
        list("O", a.overdue.clone()),
        list("T", a.today.iter().map(|e| e.task).collect()),
        list(
            "U",
            a.upcoming.iter().flat_map(|d| d.tasks.clone()).collect(),
        ),
        list("I", a.inbox.clone()),
        show_counts(&index),
        format!(
            "A {}",
            if ago.is_empty() {
                "-".to_owned()
            } else {
                ago.join(",")
            }
        ),
    ]
    .join(" ");
    Case { input, expected }
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn agenda_index_matches_lean_model() {
    let lean_dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"))
        .join("../../lean");
    let lake = std::env::var("LAKE").unwrap_or_else(|_| "lake".to_owned());
    let status = Command::new(&lake)
        .args(["build", "strata-agenda-model"])
        .current_dir(&lean_dir)
        .status()
        .expect("lake runs");
    assert!(status.success(), "lake build failed");
    let paths = Paths::new();
    let mut rng = Rng(0x5eed_a6e1_da00_0001);
    let mut cases: Vec<Case> = (0..30_000).map(|_| agenda_case(&mut rng, &paths)).collect();
    cases.extend((0..20_000).map(|_| index_case(&mut rng, &paths)));
    let mut child = Command::new(lean_dir.join(".lake/build/bin/strata-agenda-model"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("model binary starts");
    let mut stdin = child.stdin.take().expect("piped stdin");
    let inputs: String = cases.iter().map(|c| format!("{}\n", c.input)).collect();
    let writer =
        std::thread::spawn(move || stdin.write_all(inputs.as_bytes()).expect("write cases"));
    let outputs: Vec<String> = BufReader::new(child.stdout.take().expect("piped stdout"))
        .lines()
        .map(|l| l.expect("utf-8 output"))
        .collect();
    writer.join().expect("writer thread");
    assert!(child.wait().expect("model exits").success());
    assert_eq!(outputs.len(), cases.len());
    let mismatches: Vec<String> = cases
        .iter()
        .zip(&outputs)
        .filter(|(c, out)| &c.expected != *out)
        .map(|(c, out)| format!("{}\n  rust: {}\n  lean: {}", c.input, c.expected, out))
        .collect();
    let ops: usize = cases
        .iter()
        .filter(|c| c.input.starts_with('R'))
        .map(|c| c.input.matches(" | ").count())
        .sum();
    let refusals = |name: &str| {
        cases
            .iter()
            .map(|c| c.expected.matches(&format!("R{name} #")).count())
            .sum::<usize>()
    };
    let count_ops = |prefix: &str| {
        cases
            .iter()
            .map(|c| c.input.matches(&format!(" | {prefix} ")).count())
            .sum::<usize>()
    };
    let shifting = cases
        .iter()
        .flat_map(|c| c.input.split(" | "))
        .filter(|op| {
            let words: Vec<&str> = op.split(' ').collect();
            words.first() == Some(&"S") && words.len() > 4 && words[3] != words[4]
        })
        .count();
    let stacked = cases
        .iter()
        .filter(|c| c.input.starts_with('R'))
        .map(|c| {
            let ops: Vec<&str> = c.input.split(" | ").collect();
            let outs: Vec<&str> = c.expected.split(" | ").collect();
            let mut written: Vec<&str> = Vec::new();
            let mut n = 0;
            for (op, out) in ops.iter().zip(outs.iter()).skip(1) {
                if op.starts_with("A ") && out.starts_with('W') {
                    let at = op.split(' ').nth(1).unwrap_or("");
                    if written.contains(&at) {
                        n += 1;
                    }
                    written.push(at);
                }
            }
            n
        })
        .sum::<usize>();
    let wrong_paths: usize = cases
        .iter()
        .map(|c| c.expected.matches("EWrongPath #").count())
        .sum();
    let pure_deletions = cases
        .iter()
        .flat_map(|c| c.input.split(" | "))
        .filter(|op| {
            let words: Vec<&str> = op.split(' ').collect();
            words.first() == Some(&"S") && words.len() > 4 && words[3] != "0" && words[4] == "0"
        })
        .count();
    println!(
        "agenda lean differential: {} successes ({} with a shifting edit, {} pure deletions, {} wrong-path rejections), {} failures, {} external file updates, {} writes stacked on a row that already had one",
        count_ops("S"),
        shifting,
        pure_deletions,
        wrong_paths,
        count_ops("K"),
        count_ops("F"),
        stacked
    );
    println!(
        "agenda lean differential: {} cases ({} pure agenda, {} index runs with {} ops; refusals: {} RepeatPastMax, {} DeferPastMax, {} NoSuchToken, {} NotOnAgenda; {} writes issued), {} mismatches",
        cases.len(),
        cases.iter().filter(|c| c.input.starts_with('G')).count(),
        cases.iter().filter(|c| c.input.starts_with('R')).count(),
        ops,
        refusals("RepeatPastMax"),
        refusals("DeferPastMax"),
        refusals("NoSuchToken"),
        refusals("NotOnAgenda"),
        cases
            .iter()
            .map(|c| c.expected.matches(" | W").count())
            .sum::<usize>(),
        mismatches.len()
    );
    assert!(
        mismatches.is_empty(),
        "{}",
        mismatches
            .iter()
            .take(10)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
