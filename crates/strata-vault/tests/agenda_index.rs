use std::collections::BTreeMap;
use std::num::NonZeroU32;

use jiff::ToSpan;
use jiff::civil::Date;
use proptest::prelude::*;
use strata_vault::agenda::{PathOrder, Priority, SectionKind, TaskState, section_kind};
use strata_vault::agenda_index::{
    Action, AgendaIndex, IndexError, Loc, Refusal, Row, VaultPath, WriteTicket, apply_action,
};
use strata_vault::dates::{Interval, RepeatRule, Unit, parse_date};
use strata_vault::repeat::TaskDates;

const INPUT_SPACE: &[(&str, &str)] = &[
    ("empty index", "empty_index_has_empty_sections"),
    (
        "every section rule, including due today with a future sched and due-only tomorrow",
        "section_rules_table",
    ),
    (
        "ordering inside each section and the folded path tie-break",
        "sections_are_in_display_order",
    ),
    ("flagged counts per section", "flag_counts_per_section"),
    (
        "date change forward, backward and across a due date with a future sched",
        "date_changes_move_only_crossing_tasks",
    ),
    (
        "every refusal: missing, closed, repeat past max, defer past max, no token",
        "refusals",
    ),
    (
        "defer one day from past, future and missing sched",
        "defer_one_day",
    ),
    (
        "failed write, failed write after an external edit, stacked writes, superseded ticket",
        "failed_writes",
    ),
    (
        "successful write applies the reparse and shifts later offsets",
        "successful_write_applies_reparse",
    ),
    (
        "malformed file updates and builds are rejected without side effects",
        "malformed_input_is_rejected",
    ),
    (
        "random operation sequences against a slow reference of the spec",
        "index_matches_reference",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("agenda_index.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

fn d(text: &str) -> Date {
    parse_date(text).expect("test input is a valid fixture")
}

fn opt(text: &str) -> Option<Date> {
    (text != "-").then(|| d(text))
}

fn loc(path: &str, byte_offset: usize) -> Loc {
    Loc {
        path: VaultPath::new(path),
        byte_offset,
    }
}

fn row(path: &str, byte_offset: usize, sched: &str, due: &str) -> Row {
    Row {
        loc: loc(path, byte_offset),
        state: TaskState::Open,
        priority: None,
        dates: TaskDates {
            sched: opt(sched),
            due: opt(due),
        },
        repeat: None,
        invalid_tokens: 0,
        repeat_past_max: false,
    }
}

fn every(count: u32, unit: Unit) -> Option<RepeatRule> {
    Some(RepeatRule::Every(Interval {
        count: NonZeroU32::new(count).expect("positive"),
        unit,
    }))
}

fn locs<'a>(rows: impl Iterator<Item = &'a Row>) -> Vec<(String, usize)> {
    rows.map(|r| {
        (
            r.loc.path.path().to_string_lossy().into_owned(),
            r.loc.byte_offset,
        )
    })
    .collect()
}

fn section_of(index: &AgendaIndex, at: &Loc) -> Option<SectionKind> {
    let has = |rows: Vec<&Row>| rows.iter().any(|r| r.loc == *at);
    if has(index.overdue().collect()) {
        Some(SectionKind::Overdue)
    } else if has(index.today_rows().collect()) {
        Some(SectionKind::Today)
    } else if has(index.upcoming().collect()) {
        Some(SectionKind::Upcoming)
    } else if has(index.inbox().collect()) {
        Some(SectionKind::Inbox)
    } else {
        None
    }
}

#[test]
fn empty_index_has_empty_sections() {
    let index = AgendaIndex::build(Vec::new(), d("2026-12-05")).expect("empty build");
    assert_eq!(index.overdue().count(), 0);
    assert_eq!(index.today_rows().count(), 0);
    assert_eq!(index.upcoming().count(), 0);
    assert_eq!(index.inbox().count(), 0);
    for kind in [
        SectionKind::Overdue,
        SectionKind::Today,
        SectionKind::Upcoming,
        SectionKind::Inbox,
    ] {
        assert_eq!(index.flagged(kind), 0);
    }
}

#[test]
fn section_rules_table() {
    let today = d("2026-12-05");
    let cases = [
        ("-", "2026-12-04", Some(SectionKind::Overdue)),
        ("2026-12-09", "2026-12-04", Some(SectionKind::Overdue)),
        ("-", "2026-12-05", Some(SectionKind::Today)),
        ("2026-12-06", "2026-12-05", Some(SectionKind::Today)),
        ("2026-12-01", "-", Some(SectionKind::Today)),
        ("2026-12-05", "-", Some(SectionKind::Today)),
        ("2026-12-01", "2026-12-09", Some(SectionKind::Today)),
        ("-", "2026-12-06", Some(SectionKind::Upcoming)),
        ("2026-12-06", "-", Some(SectionKind::Upcoming)),
        ("2026-12-08", "2026-12-06", Some(SectionKind::Upcoming)),
        ("-", "-", Some(SectionKind::Inbox)),
    ];
    for (i, (sched, due, want)) in cases.iter().enumerate() {
        let r = row("n.md", i, sched, due);
        let index = AgendaIndex::build(vec![r.clone()], today).expect("one row");
        assert_eq!(section_of(&index, &r.loc), *want, "{sched} {due}");
        assert_eq!(
            section_kind(r.state, &r.dates, today),
            *want,
            "{sched} {due}"
        );
    }
    for state in [TaskState::Done, TaskState::Cancelled] {
        let mut r = row("n.md", 0, "2026-12-01", "2026-12-02");
        r.state = state;
        let index = AgendaIndex::build(vec![r.clone()], today).expect("one row");
        assert_eq!(section_of(&index, &r.loc), None);
    }
}

#[test]
fn sections_are_in_display_order() {
    let today = d("2026-12-05");
    let with = |mut r: Row, p: Option<Priority>| {
        r.priority = p;
        r
    };
    let rows = vec![
        with(row("b.md", 1, "-", "2026-12-01"), None),
        with(row("a.md", 9, "-", "2026-12-01"), None),
        with(row("z.md", 0, "-", "2026-12-01"), Some(Priority::High)),
        with(row("a.md", 0, "-", "2026-11-01"), Some(Priority::Low)),
        with(row("B.md", 0, "2026-12-01", "-"), None),
        with(row("a.md", 1, "2026-12-03", "-"), None),
        with(row("A.md", 0, "2026-12-03", "-"), None),
        with(row("c.md", 0, "2026-12-05", "-"), Some(Priority::High)),
        with(row("c.md", 1, "2026-12-02", "-"), Some(Priority::Low)),
        with(row("q.md", 0, "2026-12-09", "-"), None),
        with(row("q.md", 1, "2026-12-07", "-"), Some(Priority::Low)),
        with(row("q.md", 2, "2026-12-09", "-"), Some(Priority::Med)),
        with(row("i.md", 0, "-", "-"), Some(Priority::Low)),
        with(row("i.md", 1, "-", "-"), Some(Priority::Med)),
        with(row("I.md", 2, "-", "-"), Some(Priority::Med)),
    ];
    let index = AgendaIndex::build(rows, today).expect("unique rows");
    let s = |p: &str, o: usize| (p.to_owned(), o);
    assert_eq!(
        locs(index.overdue()),
        vec![s("a.md", 0), s("z.md", 0), s("a.md", 9), s("b.md", 1)]
    );
    assert_eq!(
        locs(index.today_rows()),
        vec![
            s("c.md", 0),
            s("B.md", 0),
            s("A.md", 0),
            s("a.md", 1),
            s("c.md", 1)
        ]
    );
    assert_eq!(
        locs(index.upcoming()),
        vec![s("q.md", 1), s("q.md", 2), s("q.md", 0)]
    );
    assert_eq!(
        locs(index.inbox()),
        vec![s("I.md", 2), s("i.md", 1), s("i.md", 0)]
    );
    assert!(PathOrder::of("A.md".as_ref()) < PathOrder::of("a.md".as_ref()));
    assert!(PathOrder::of("a.md".as_ref()) < PathOrder::of("B.md".as_ref()));
}

#[test]
fn flag_counts_per_section() {
    let today = d("2026-12-05");
    let flagged = |mut r: Row, invalid: u32, past_max: bool| {
        r.invalid_tokens = invalid;
        r.repeat_past_max = past_max;
        r
    };
    let rows = vec![
        flagged(row("n.md", 0, "-", "2026-12-01"), 1, false),
        flagged(row("n.md", 1, "2026-12-05", "-"), 0, true),
        flagged(row("n.md", 2, "2026-12-04", "-"), 2, false),
        flagged(row("n.md", 3, "2026-12-08", "-"), 1, true),
        flagged(row("n.md", 4, "-", "-"), 0, false),
        flagged(row("n.md", 5, "-", "-"), 3, false),
        flagged(row("n.md", 6, "-", "-"), 1, false),
    ];
    let mut index = AgendaIndex::build(rows, today).expect("unique rows");
    assert_eq!(index.flagged(SectionKind::Overdue), 1);
    assert_eq!(index.flagged(SectionKind::Today), 2);
    assert_eq!(index.flagged(SectionKind::Upcoming), 1);
    assert_eq!(index.flagged(SectionKind::Inbox), 2);
    let ticket = index
        .act(&loc("n.md", 5), Action::RemoveInvalidToken)
        .expect("has invalid tokens");
    assert_eq!(index.flagged(SectionKind::Inbox), 2);
    index.fail(ticket);
    let ticket = index
        .act(&loc("n.md", 6), Action::RemoveInvalidToken)
        .expect("has an invalid token");
    assert_eq!(index.flagged(SectionKind::Inbox), 1);
    index.fail(ticket);
    assert_eq!(index.flagged(SectionKind::Inbox), 2);
    index.set_today(d("2026-12-08"));
    assert_eq!(index.flagged(SectionKind::Upcoming), 0);
    assert_eq!(index.flagged(SectionKind::Today), 3);
}

#[test]
fn date_changes_move_only_crossing_tasks() {
    let rows = vec![
        row("n.md", 0, "2026-12-08", "2026-12-06"),
        row("n.md", 1, "-", "2026-12-05"),
        row("n.md", 2, "2026-12-03", "-"),
        row("n.md", 3, "2026-12-20", "-"),
        row("n.md", 4, "-", "-"),
    ];
    let mut index = AgendaIndex::build(rows, d("2026-12-05")).expect("unique rows");
    let at = |i: usize| loc("n.md", i);
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Upcoming));
    index.set_today(d("2026-12-06"));
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Today));
    assert_eq!(section_of(&index, &at(1)), Some(SectionKind::Overdue));
    index.set_today(d("2026-12-07"));
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Overdue));
    index.set_today(d("2026-12-02"));
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Upcoming));
    assert_eq!(section_of(&index, &at(1)), Some(SectionKind::Upcoming));
    assert_eq!(section_of(&index, &at(2)), Some(SectionKind::Upcoming));
    index.set_today(d("2026-12-25"));
    assert_eq!(section_of(&index, &at(3)), Some(SectionKind::Today));
    assert_eq!(section_of(&index, &at(4)), Some(SectionKind::Inbox));
    index.set_today(d("2026-12-25"));
    assert_eq!(index.today(), d("2026-12-25"));
    assert_eq!(index.today_rows().count(), 2);
}

#[test]
fn refusals() {
    let today = d("2026-12-05");
    let mut closed = row("n.md", 1, "-", "-");
    closed.state = TaskState::Done;
    let mut due_overflow = row("n.md", 2, "9999-12-30", "9999-12-31");
    due_overflow.repeat = every(1, Unit::Day);
    let mut sched_overflow = row("n.md", 3, "9999-12-31", "-");
    sched_overflow.repeat = every(1, Unit::Year);
    let at_max = row("n.md", 4, "9999-12-31", "-");
    let plain = row("n.md", 5, "2026-12-05", "-");
    let rows = vec![closed, due_overflow, sched_overflow, at_max, plain.clone()];
    let mut index = AgendaIndex::build(rows, today).expect("unique rows");
    let before: Vec<Row> = index.rows().cloned().collect();
    let cases = [
        (loc("n.md", 0), Action::Done, Refusal::NotOnAgenda),
        (loc("x.md", 5), Action::Done, Refusal::NotOnAgenda),
        (loc("n.md", 1), Action::Cancel, Refusal::NotOnAgenda),
        (loc("n.md", 2), Action::Done, Refusal::RepeatPastMax),
        (loc("n.md", 3), Action::Done, Refusal::RepeatPastMax),
        (loc("n.md", 4), Action::DeferOneDay, Refusal::DeferPastMax),
        (
            loc("n.md", 5),
            Action::RemoveInvalidToken,
            Refusal::NoSuchToken,
        ),
        (
            loc("n.md", 5),
            Action::RemoveRepeatToken,
            Refusal::NoSuchToken,
        ),
    ];
    for (at, action, want) in cases {
        assert_eq!(
            index.act(&at, action).map(|t| t.id()),
            Err(want),
            "{action:?}"
        );
        assert_eq!(index.rows().cloned().collect::<Vec<_>>(), before);
    }
    assert_eq!(
        Refusal::RepeatPastMax.to_string(),
        "Can't advance: next date would be past 9999-12-31"
    );
    let ticket = index
        .act(&loc("n.md", 4), Action::Defer(d("2026-12-01")))
        .expect("plain defer always applies");
    assert_eq!(ticket.id(), 0);
    index.fail(ticket);
    assert_eq!(index.rows().cloned().collect::<Vec<_>>(), before);
}

#[test]
fn defer_one_day() {
    let today = d("2026-12-05");
    let cases = [
        ("2026-12-01", "-", "2026-12-06"),
        ("2026-12-05", "-", "2026-12-06"),
        ("2026-12-09", "2026-12-07", "2026-12-10"),
        ("-", "2026-12-05", "2026-12-06"),
        ("-", "-", "2026-12-06"),
        ("9999-12-30", "-", "9999-12-31"),
    ];
    for (sched, due, want) in cases {
        let r = row("n.md", 0, sched, due);
        let next = apply_action(&r, Action::DeferOneDay, today).expect("not at the maximum");
        assert_eq!(next.dates.sched, Some(d(want)), "{sched} {due}");
        assert_eq!(next.dates.due, r.dates.due);
    }
    let late = d("9999-12-31");
    assert_eq!(
        apply_action(&row("n.md", 0, "-", "-"), Action::DeferOneDay, late),
        Err(Refusal::DeferPastMax)
    );
}

fn store(index: &AgendaIndex) -> Vec<Row> {
    index.rows().cloned().collect()
}

#[test]
fn failed_writes() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "2026-12-05", "-"), row("n.md", 10, "-", "-")];
    let mut index = AgendaIndex::build(original.clone(), today).expect("unique rows");
    let at = loc("n.md", 0);

    let ticket = index.act(&at, Action::Done).expect("open row");
    assert_eq!(index.row(&at).map(|r| r.state), Some(TaskState::Done));
    assert_eq!(section_of(&index, &at), None);
    index.fail(ticket);
    assert_eq!(store(&index), original);
    assert_eq!(section_of(&index, &at), Some(SectionKind::Today));

    let ticket = index.act(&at, Action::Done).expect("open row");
    let mut edited = original.clone();
    edited[0].priority = Some(Priority::High);
    index
        .apply_file(&path, edited.clone())
        .expect("well formed");
    index.fail(ticket);
    assert_eq!(store(&index), edited);

    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let second = index.act(&at, Action::DeferOneDay).expect("open row");
    assert_eq!(
        index.row(&at).and_then(|r| r.dates.sched),
        Some(d("2026-12-07"))
    );
    index.fail(first);
    assert_eq!(
        index.row(&at).and_then(|r| r.dates.sched),
        Some(d("2026-12-07"))
    );
    index.fail(second);
    assert_eq!(store(&index), edited);

    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let second = index.act(&at, Action::DeferOneDay).expect("open row");
    index.fail(second);
    assert_eq!(
        index.row(&at).and_then(|r| r.dates.sched),
        Some(d("2026-12-06"))
    );
    index.fail(first);
    assert_eq!(store(&index), edited);
}

#[test]
fn successful_write_applies_reparse() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "2026-12-05", "-"), row("n.md", 10, "-", "-")];
    let mut index = AgendaIndex::build(original.clone(), today).expect("unique rows");
    let ticket: WriteTicket = index.act(&loc("n.md", 0), Action::Done).expect("open row");
    let mut reparsed = vec![original[0].clone(), original[1].clone()];
    reparsed[0].state = TaskState::Done;
    reparsed[1].loc.byte_offset = 12;
    index
        .succeed(ticket, &path, reparsed.clone())
        .expect("well formed reparse");
    assert_eq!(store(&index), reparsed);
    assert_eq!(locs(index.inbox()), vec![("n.md".to_owned(), 12)]);
}

#[test]
fn malformed_input_is_rejected() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "2026-12-05", "-")];
    let mut index = AgendaIndex::build(original.clone(), today).expect("unique rows");
    let dup = vec![row("n.md", 3, "-", "-"), row("n.md", 3, "-", "-")];
    assert_eq!(
        index.apply_file(&path, dup.clone()),
        Err(IndexError::DuplicateLoc(loc("n.md", 3)))
    );
    assert_eq!(store(&index), original);
    let other = vec![row("m.md", 0, "-", "-")];
    assert_eq!(
        index.apply_file(&path, other.clone()),
        Err(IndexError::WrongPath {
            file: path.clone(),
            task: VaultPath::new("m.md"),
        })
    );
    assert_eq!(store(&index), original);
    assert!(
        IndexError::WrongPath {
            file: path.clone(),
            task: VaultPath::new("m.md"),
        }
        .to_string()
        .contains("m.md")
    );
    assert_eq!(
        AgendaIndex::build(dup.clone(), today).map(|_| ()),
        Err(IndexError::DuplicateLoc(loc("n.md", 3)))
    );
    let ticket = index
        .act(&loc("n.md", 0), Action::Cancel)
        .expect("open row");
    assert_eq!(
        index.succeed(ticket, &path, other),
        Err(IndexError::WrongPath {
            file: path.clone(),
            task: VaultPath::new("m.md"),
        })
    );
    assert_eq!(store(&index), original);
}

struct Reference {
    today: Date,
    disk: BTreeMap<Loc, Row>,
    pending: Vec<(u64, Row)>,
    next: u64,
}

impl Reference {
    fn display(&self) -> BTreeMap<Loc, Row> {
        let mut shown = self.disk.clone();
        for (_, row) in &self.pending {
            if let Some(slot) = shown.get_mut(&row.loc) {
                *slot = row.clone();
            }
        }
        shown
    }

    fn sections(&self) -> (Vec<Vec<Loc>>, Vec<usize>) {
        let shown = self.display();
        let mut lists: Vec<Vec<(OrderKey, Loc)>> = vec![Vec::new(); 4];
        let mut flags = vec![0; 4];
        for row in shown.values() {
            let Some(kind) = section_kind(row.state, &row.dates, self.today) else {
                continue;
            };
            let slot = match kind {
                SectionKind::Overdue => 0,
                SectionKind::Today => 1,
                SectionKind::Upcoming => 2,
                SectionKind::Inbox => 3,
            };
            lists[slot].push((order_key(row, self.today), row.loc.clone()));
            if row.flagged() {
                flags[slot] += 1;
            }
        }
        let sorted = lists
            .into_iter()
            .map(|mut l| {
                l.sort();
                l.into_iter().map(|(_, loc)| loc).collect()
            })
            .collect();
        (sorted, flags)
    }
}

type OrderKey = (Option<Date>, u8, Option<Date>);

fn order_key(row: &Row, today: Date) -> OrderKey {
    let rank = match row.priority {
        Some(Priority::High) => 0u8,
        Some(Priority::Med) => 1,
        None => 2,
        Some(Priority::Low) => 3,
    };
    match section_kind(row.state, &row.dates, today) {
        Some(SectionKind::Overdue) => (row.dates.due, rank, None),
        Some(SectionKind::Today) => (None, rank, row.dates.placement()),
        Some(SectionKind::Upcoming) => (row.dates.placement(), rank, None),
        _ => (None, rank, None),
    }
}

#[derive(Debug, Clone)]
enum Op {
    File(usize, Vec<Row>),
    Date(i64),
    Act(usize, usize, Action),
    Fail(u64),
    Succeed(u64, usize, Vec<Row>),
}

const POOL: &[&str] = &["a.md", "A.md", "b.md", "e\u{301}.md", "\u{e9}.md"];

fn base() -> Date {
    d("2026-12-30")
}

fn date_strategy() -> impl Strategy<Value = Option<Date>> {
    proptest::option::of((-4i64..=4).prop_map(|k| base().checked_add(k.days()).expect("in range")))
}

fn row_strategy(path: usize) -> impl Strategy<Value = Row> {
    (
        0usize..6,
        prop_oneof![
            3 => Just(TaskState::Open),
            1 => Just(TaskState::Done),
            1 => Just(TaskState::Cancelled)
        ],
        prop_oneof![
            Just(None),
            Just(Some(Priority::High)),
            Just(Some(Priority::Med)),
            Just(Some(Priority::Low))
        ],
        date_strategy(),
        date_strategy(),
        prop_oneof![
            3 => Just(None),
            1 => Just(every(1, Unit::Week)),
            1 => Just(every(3, Unit::Month))
        ],
        0u32..3,
        any::<bool>(),
    )
        .prop_map(
            move |(
                offset,
                state,
                priority,
                sched,
                due,
                repeat,
                invalid_tokens,
                repeat_past_max,
            )| Row {
                loc: loc(POOL[path], offset),
                state,
                priority,
                dates: TaskDates { sched, due },
                repeat,
                invalid_tokens,
                repeat_past_max,
            },
        )
}

fn file_strategy(path: usize) -> impl Strategy<Value = Vec<Row>> {
    proptest::collection::vec(row_strategy(path), 0..5).prop_map(|rows| {
        let mut seen = BTreeMap::new();
        for r in rows {
            seen.insert(r.loc.clone(), r);
        }
        seen.into_values().collect()
    })
}

fn action_strategy() -> impl Strategy<Value = Action> {
    prop_oneof![
        Just(Action::Done),
        date_strategy().prop_map(|d| Action::Defer(d.unwrap_or_else(base))),
        Just(Action::DeferOneDay),
        Just(Action::Cancel),
        Just(Action::RemoveInvalidToken),
        Just(Action::RemoveRepeatToken)
    ]
}

fn op_strategy() -> impl Strategy<Value = Op> {
    prop_oneof![
        1 => (0..POOL.len()).prop_flat_map(|p| file_strategy(p).prop_map(move |rows| Op::File(p, rows))),
        1 => (-3i64..=3).prop_map(Op::Date),
        3 => (0..POOL.len(), 0usize..6, action_strategy()).prop_map(|(p, o, a)| Op::Act(p, o, a)),
        1 => (0u64..6).prop_map(Op::Fail),
        1 => (0u64..6, 0..POOL.len())
            .prop_flat_map(|(k, p)| file_strategy(p).prop_map(move |rows| Op::Succeed(k, p, rows))),
    ]
}

fn initial_strategy() -> impl Strategy<Value = Vec<Row>> {
    proptest::collection::vec((0..POOL.len()).prop_flat_map(file_strategy), 0..4).prop_map(
        |files| {
            let mut seen = BTreeMap::new();
            for r in files.into_iter().flatten() {
                seen.insert(r.loc.clone(), r);
            }
            seen.into_values().collect()
        },
    )
}

fn reference_file(reference: &mut Reference, path: &VaultPath, rows: &[Row]) {
    reference.disk.retain(|l, _| l.path != *path);
    for r in rows {
        reference.disk.insert(r.loc.clone(), r.clone());
    }
    reference.pending.retain(|(_, r)| r.loc.path != *path);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(600))]

    #[test]
    fn index_matches_reference(init in initial_strategy(), ops in proptest::collection::vec(op_strategy(), 0..14)) {
        let mut index = AgendaIndex::build(init.clone(), base()).expect("unique rows");
        let mut reference = Reference {
            today: base(),
            disk: init.iter().map(|r| (r.loc.clone(), r.clone())).collect(),
            pending: Vec::new(),
            next: 0,
        };
        let mut tickets: BTreeMap<u64, WriteTicket> = BTreeMap::new();
        for op in ops {
            match op {
                Op::File(p, rows) => {
                    let path = VaultPath::new(POOL[p]);
                    index.apply_file(&path, rows.clone()).expect("well formed");
                    reference_file(&mut reference, &path, &rows);
                }
                Op::Date(k) => {
                    let day = base().checked_add(k.days()).expect("in range");
                    index.set_today(day);
                    reference.today = day;
                }
                Op::Act(p, o, action) => {
                    let at = loc(POOL[p], o);
                    let shown = reference.display();
                    let want = match shown.get(&at) {
                        Some(r) if r.state == TaskState::Open => apply_action(r, action, reference.today),
                        _ => Err(Refusal::NotOnAgenda),
                    };
                    match (index.act(&at, action), want) {
                        (Ok(ticket), Ok(next)) => {
                            prop_assert_eq!(ticket.id(), reference.next);
                            reference.pending.push((reference.next, next));
                            reference.next += 1;
                            tickets.insert(ticket.id(), ticket);
                        }
                        (Err(got), Err(want)) => prop_assert_eq!(got, want),
                        (got, want) => prop_assert!(false, "{:?} vs {:?}", got.map(|t| t.id()), want),
                    }
                }
                Op::Fail(k) => {
                    if let Some(ticket) = tickets.remove(&k) {
                        index.fail(ticket);
                    }
                    reference.pending.retain(|(id, _)| *id != k);
                }
                Op::Succeed(k, p, rows) => {
                    let path = VaultPath::new(POOL[p]);
                    match tickets.remove(&k) {
                        Some(ticket) => index.succeed(ticket, &path, rows.clone()).expect("well formed"),
                        None => index.apply_file(&path, rows.clone()).expect("well formed"),
                    }
                    reference.pending.retain(|(id, _)| *id != k);
                    reference_file(&mut reference, &path, &rows);
                }
            }
            let (lists, flags) = reference.sections();
            let got: Vec<Vec<Loc>> = vec![
                index.overdue().map(|r| r.loc.clone()).collect(),
                index.today_rows().map(|r| r.loc.clone()).collect(),
                index.upcoming().map(|r| r.loc.clone()).collect(),
                index.inbox().map(|r| r.loc.clone()).collect(),
            ];
            prop_assert_eq!(&got, &lists);
            let got_flags: Vec<usize> = [SectionKind::Overdue, SectionKind::Today, SectionKind::Upcoming, SectionKind::Inbox]
                .into_iter()
                .map(|k| index.flagged(k))
                .collect();
            prop_assert_eq!(got_flags, flags);
            let got_counts: Vec<usize> = [SectionKind::Overdue, SectionKind::Today, SectionKind::Upcoming, SectionKind::Inbox]
                .into_iter()
                .map(|k| index.count(k))
                .collect();
            prop_assert_eq!(got_counts, lists.iter().map(Vec::len).collect::<Vec<_>>());
            prop_assert_eq!(store(&index), reference.display().into_values().collect::<Vec<_>>());
            prop_assert_eq!(index.today(), reference.today);
        }
        for (_, ticket) in tickets {
            index.fail(ticket);
        }
    }
}
