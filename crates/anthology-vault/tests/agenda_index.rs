use std::collections::BTreeMap;
use std::num::NonZeroU32;

use anthology_vault::agenda::{PathOrder, Priority, SectionKind, TaskState, section_kind};
use anthology_vault::agenda_index::{
    Action, AgendaIndex, Edit, IndexError, Loc, Refusal, Row, TaskDate, VaultPath, WriteTicket,
};
use anthology_vault::dates::{Interval, RepeatRule, Unit, parse_date};
use anthology_vault::repeat::{TaskDates, advance};
use jiff::ToSpan;
use jiff::civil::Date;
use proptest::prelude::*;

#[path = "../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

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
        "failed write, failed write after an external edit, stacked writes where the first or the last fails",
        "failed_writes",
    ),
    (
        "successful write applies the reparse and shifts later offsets",
        "successful_write_applies_reparse",
    ),
    (
        "a successful write keeps other in-flight writes on the same file and the same row",
        "success_keeps_other_writes",
    ),
    (
        "a successful write that inserts bytes shifts a later pending row, which then fails or succeeds",
        "success_shifts_pending_offsets",
    ),
    (
        "a pending row that disappears from the reparse, or lies inside the edited bytes, is dropped",
        "vanished_target_is_dropped",
    ),
    (
        "an external file update mid-flight drops every pending write on that file",
        "external_update_drops_pending",
    ),
    (
        "an action refused on replay is not shown, and its ticket still resolves",
        "replay_refusal_is_not_shown",
    ),
    (
        "edit offset map: before, at, inside, after the edited bytes, growth, shrink, pure deletion, overflow",
        "edit_remap",
    ),
    (
        "pure deletion remap is strictly monotone, injective, and drops the entire deleted span",
        "edit_remap_strict_mono_and_deleted_span",
    ),
    (
        "succeed with a ticket from another file is rejected with WrongPath and leaves both files untouched",
        "succeed_wrong_path_is_rejected_without_side_effects",
    ),
    (
        "succeed drops a remapped pending action when the reparsed row text differs, and keeps stacked writes when text matches",
        "success_drops_pending_on_text_mismatch",
    ),
    (
        "malformed file updates, builds and reparses are rejected without side effects",
        "malformed_input_is_rejected",
    ),
    (
        "dates before 0000-01-01 are rejected at the boundary",
        "dates_before_year_zero_are_rejected",
    ),
    (
        "random operation sequences against a slow reference of the spec",
        "index_matches_reference",
    ),
    (
        "random acts, failures and successes aimed at live rows and tickets, with four kinds of refused reparse",
        "pending_writes_follow_their_own_tasks_and_a_refused_success_changes_nothing",
    ),
    (
        "random rows with days on both sides of 0000-01-01, built, applied and as single dates",
        "a_day_before_year_zero_is_refused_wherever_it_enters",
    ),
    (
        "randomly deleting or replacing some lines of a file or typing into one, against recomputed line starts",
        "a_row_moves_with_its_line_and_a_deleted_line_takes_its_row_away",
    ),
    (
        "the same for every file of up to four lines of 1 to 3 bytes and up to 4 new bytes",
        "every_change_to_a_small_file_moves_and_deletes_rows_with_their_lines",
    ),
    (
        "every edit that deletes or replaces some lines of a small file, with every choice of pending writes",
        "a_pending_write_stays_with_its_line_whichever_lines_an_edit_takes_away",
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

fn td(date: Date) -> TaskDate {
    TaskDate::new(date).expect("test dates are in range")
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
        text: "task".to_owned(),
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
    let index = AgendaIndex::build(Vec::new(), td(d("2026-12-05"))).expect("empty build");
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
        let index = AgendaIndex::build(vec![r.clone()], td(today)).expect("one row");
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
        let index = AgendaIndex::build(vec![r.clone()], td(today)).expect("one row");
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
    let index = AgendaIndex::build(rows, td(today)).expect("unique rows");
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
    let mut index = AgendaIndex::build(rows, td(today)).expect("unique rows");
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
    index.set_today(td(d("2026-12-08")));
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
    let mut index = AgendaIndex::build(rows, td(d("2026-12-05"))).expect("unique rows");
    let at = |i: usize| loc("n.md", i);
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Upcoming));
    index.set_today(td(d("2026-12-06")));
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Today));
    assert_eq!(section_of(&index, &at(1)), Some(SectionKind::Overdue));
    index.set_today(td(d("2026-12-07")));
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Overdue));
    index.set_today(td(d("2026-12-02")));
    assert_eq!(section_of(&index, &at(0)), Some(SectionKind::Upcoming));
    assert_eq!(section_of(&index, &at(1)), Some(SectionKind::Upcoming));
    assert_eq!(section_of(&index, &at(2)), Some(SectionKind::Upcoming));
    index.set_today(td(d("2026-12-25")));
    assert_eq!(section_of(&index, &at(3)), Some(SectionKind::Today));
    assert_eq!(section_of(&index, &at(4)), Some(SectionKind::Inbox));
    index.set_today(td(d("2026-12-25")));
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
    let mut index = AgendaIndex::build(rows, td(today)).expect("unique rows");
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
        .act(&loc("n.md", 4), Action::Defer(td(d("2026-12-01"))))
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
        let mut index = AgendaIndex::build(vec![r.clone()], td(today)).expect("one row");
        let ticket = index
            .act(&r.loc, Action::DeferOneDay)
            .expect("not at the maximum");
        let next = index.row(&r.loc).expect("row stays indexed");
        assert_eq!(next.dates.sched, Some(d(want)), "{sched} {due}");
        assert_eq!(next.dates.due, r.dates.due);
        index.fail(ticket);
        assert_eq!(store(&index), vec![r]);
    }
    let r = row("n.md", 0, "-", "-");
    let mut index = AgendaIndex::build(vec![r.clone()], td(d("9999-12-31"))).expect("one row");
    assert_eq!(
        index.act(&r.loc, Action::DeferOneDay).map(|t| t.id()),
        Err(Refusal::DeferPastMax)
    );
    assert_eq!(store(&index), vec![r]);
}

fn store(index: &AgendaIndex) -> Vec<Row> {
    index.rows().cloned().collect()
}

fn sched_at(index: &AgendaIndex, at: &Loc) -> Option<Date> {
    index.row(at).and_then(|r| r.dates.sched)
}

fn state_at(index: &AgendaIndex, at: &Loc) -> Option<TaskState> {
    index.row(at).map(|r| r.state)
}

fn same_size(start: usize) -> Edit {
    Edit {
        start,
        old_len: 10,
        new_len: 10,
    }
}

#[test]
fn failed_writes() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "2026-12-05", "-"), row("n.md", 10, "-", "-")];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let at = loc("n.md", 0);

    let ticket = index.act(&at, Action::Done).expect("open row");
    assert_eq!(state_at(&index, &at), Some(TaskState::Done));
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
    assert_eq!(store(&index), edited);
    index.fail(ticket);
    assert_eq!(store(&index), edited);

    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let second = index.act(&at, Action::DeferOneDay).expect("open row");
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-07")));
    index.fail(first);
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-05")));
    assert_eq!(store(&index), edited);
    index.fail(second);
    assert_eq!(store(&index), edited);

    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let second = index.act(&at, Action::DeferOneDay).expect("open row");
    index.fail(second);
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-06")));
    index.fail(first);
    assert_eq!(store(&index), edited);

    let other = loc("n.md", 10);
    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let elsewhere = index.act(&other, Action::Cancel).expect("open row");
    let second = index.act(&at, Action::Cancel).expect("open row");
    index.fail(first);
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-05")));
    assert_eq!(state_at(&index, &at), Some(TaskState::Open));
    assert_eq!(state_at(&index, &other), Some(TaskState::Cancelled));
    index.fail(second);
    index.fail(elsewhere);
    assert_eq!(store(&index), edited);

    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let second = index.act(&at, Action::DeferOneDay).expect("open row");
    let third = index.act(&at, Action::DeferOneDay).expect("open row");
    index.fail(second);
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-06")));
    index.fail(third);
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-06")));
    index
        .succeed(first, &path, edited.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), edited);
}

#[test]
fn successful_write_applies_reparse() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "2026-12-05", "-"), row("n.md", 10, "-", "-")];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let ticket: WriteTicket = index.act(&loc("n.md", 0), Action::Done).expect("open row");
    let mut reparsed = vec![original[0].clone(), original[1].clone()];
    reparsed[0].state = TaskState::Done;
    reparsed[1].loc.byte_offset = 12;
    index
        .succeed(
            ticket,
            &path,
            reparsed.clone(),
            Edit {
                start: 0,
                old_len: 9,
                new_len: 11,
            },
        )
        .expect("well formed reparse");
    assert_eq!(store(&index), reparsed);
    assert_eq!(locs(index.inbox()), vec![("n.md".to_owned(), 12)]);

    let mut elsewhere = AgendaIndex::build(
        vec![row("n.md", 0, "2026-12-05", "-"), row("m.md", 0, "-", "-")],
        td(today),
    )
    .expect("unique rows");
    let ticket = elsewhere
        .act(&loc("n.md", 0), Action::Cancel)
        .expect("open row");
    let before = store(&elsewhere);
    let m_reparse = vec![row("m.md", 0, "2026-12-09", "-")];
    let rejected = elsewhere
        .succeed(ticket, &VaultPath::new("m.md"), m_reparse, same_size(0))
        .expect_err("wrong path ticket is rejected");
    assert_eq!(
        rejected.error,
        IndexError::WrongPath {
            file: VaultPath::new("m.md"),
            task: VaultPath::new("n.md"),
        }
    );
    assert_eq!(store(&elsewhere), before);
    elsewhere.fail(rejected.ticket);
    assert_eq!(
        store(&elsewhere),
        vec![row("m.md", 0, "-", "-"), row("n.md", 0, "2026-12-05", "-")]
    );
}

#[test]
fn success_keeps_other_writes() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![
        row("n.md", 0, "2026-12-05", "-"),
        row("n.md", 20, "2026-12-05", "-"),
    ];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let first = index.act(&loc("n.md", 0), Action::Done).expect("open row");
    let second = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    let mut reparsed = original.clone();
    reparsed[0].state = TaskState::Done;
    index
        .succeed(first, &path, reparsed.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(state_at(&index, &loc("n.md", 0)), Some(TaskState::Done));
    assert_eq!(state_at(&index, &loc("n.md", 20)), Some(TaskState::Done));
    assert_eq!(section_of(&index, &loc("n.md", 20)), None);
    index.fail(second);
    assert_eq!(store(&index), reparsed);
    assert_eq!(
        section_of(&index, &loc("n.md", 20)),
        Some(SectionKind::Today)
    );

    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let at = loc("n.md", 0);
    let first = index.act(&at, Action::DeferOneDay).expect("open row");
    let second = index.act(&at, Action::DeferOneDay).expect("open row");
    let mut reparsed = original.clone();
    reparsed[0].dates.sched = Some(d("2026-12-06"));
    index
        .succeed(first, &path, reparsed.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(sched_at(&index, &at), Some(d("2026-12-07")));
    let mut twice = reparsed.clone();
    twice[0].dates.sched = Some(d("2026-12-07"));
    index
        .succeed(second, &path, twice.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), twice);
}

#[test]
fn success_shifts_pending_offsets() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "-", "-"), row("n.md", 20, "2026-12-05", "-")];
    let inserted = Edit {
        start: 0,
        old_len: 10,
        new_len: 27,
    };
    let mut reparsed = vec![
        row("n.md", 0, "2026-12-08", "-"),
        row("n.md", 37, "2026-12-05", "-"),
    ];
    reparsed[0].dates.sched = Some(d("2026-12-08"));

    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let defer = index
        .act(&loc("n.md", 0), Action::Defer(td(d("2026-12-08"))))
        .expect("open row");
    let done = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    index
        .succeed(defer, &path, reparsed.clone(), inserted)
        .expect("well formed reparse");
    assert_eq!(index.row(&loc("n.md", 20)), None);
    assert_eq!(state_at(&index, &loc("n.md", 37)), Some(TaskState::Done));
    assert_eq!(sched_at(&index, &loc("n.md", 0)), Some(d("2026-12-08")));
    index.fail(done);
    assert_eq!(store(&index), reparsed);

    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let defer = index
        .act(&loc("n.md", 0), Action::Defer(td(d("2026-12-08"))))
        .expect("open row");
    let done = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    index
        .succeed(defer, &path, reparsed.clone(), inserted)
        .expect("well formed reparse");
    let mut final_rows = reparsed.clone();
    final_rows[1].state = TaskState::Done;
    index
        .succeed(done, &path, final_rows.clone(), same_size(37))
        .expect("well formed reparse");
    assert_eq!(store(&index), final_rows);

    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let defer = index
        .act(&loc("n.md", 0), Action::Defer(td(d("2026-12-08"))))
        .expect("open row");
    let done = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    let mut shrunk = vec![
        row("n.md", 0, "2026-12-08", "-"),
        row("n.md", 15, "2026-12-05", "-"),
    ];
    shrunk[0].dates.sched = Some(d("2026-12-08"));
    index
        .succeed(
            defer,
            &path,
            shrunk.clone(),
            Edit {
                start: 0,
                old_len: 10,
                new_len: 5,
            },
        )
        .expect("well formed reparse");
    assert_eq!(state_at(&index, &loc("n.md", 15)), Some(TaskState::Done));
    index.fail(done);
    assert_eq!(store(&index), shrunk);
}

#[test]
fn vanished_target_is_dropped() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "-", "-"), row("n.md", 20, "2026-12-05", "-")];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let first = index
        .act(&loc("n.md", 0), Action::Cancel)
        .expect("open row");
    let second = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    let mut reparsed = vec![original[0].clone()];
    reparsed[0].state = TaskState::Cancelled;
    index
        .succeed(first, &path, reparsed.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), reparsed);
    index.fail(second);
    assert_eq!(store(&index), reparsed);

    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let first = index
        .act(&loc("n.md", 0), Action::Cancel)
        .expect("open row");
    let second = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    let mut reparsed = original.clone();
    reparsed[0].state = TaskState::Cancelled;
    reparsed[1].loc.byte_offset = 25;
    index
        .succeed(first, &path, reparsed.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), reparsed);
    let later = reparsed.clone();
    index
        .succeed(second, &path, later.clone(), same_size(25))
        .expect("well formed reparse");
    assert_eq!(store(&index), later);

    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let first = index
        .act(&loc("n.md", 0), Action::Cancel)
        .expect("open row");
    let second = index.act(&loc("n.md", 20), Action::Done).expect("open row");
    let mut reparsed = original.clone();
    reparsed[0].state = TaskState::Cancelled;
    index
        .succeed(
            first,
            &path,
            reparsed.clone(),
            Edit {
                start: 0,
                old_len: 30,
                new_len: 30,
            },
        )
        .expect("well formed reparse");
    assert_eq!(store(&index), reparsed);
    index.fail(second);
    assert_eq!(store(&index), reparsed);
}

#[test]
fn external_update_drops_pending() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![
        row("n.md", 0, "2026-12-05", "-"),
        row("n.md", 20, "2026-12-05", "-"),
        row("m.md", 0, "2026-12-05", "-"),
    ];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let first = index.act(&loc("n.md", 0), Action::Done).expect("open row");
    let second = index
        .act(&loc("n.md", 20), Action::DeferOneDay)
        .expect("open row");
    let kept = index
        .act(&loc("m.md", 0), Action::Cancel)
        .expect("open row");
    let external = vec![row("n.md", 0, "2026-12-01", "-"), row("n.md", 20, "-", "-")];
    index
        .apply_file(&path, external.clone())
        .expect("well formed");
    assert_eq!(state_at(&index, &loc("n.md", 0)), Some(TaskState::Open));
    assert_eq!(sched_at(&index, &loc("n.md", 20)), None);
    assert_eq!(
        state_at(&index, &loc("m.md", 0)),
        Some(TaskState::Cancelled)
    );
    index.fail(second);
    let mut after_write = external.clone();
    after_write[0].state = TaskState::Done;
    index
        .succeed(first, &path, after_write.clone(), same_size(0))
        .expect("well formed reparse");
    let mut want = after_write.clone();
    let mut m = original[2].clone();
    m.state = TaskState::Cancelled;
    want.insert(0, m);
    assert_eq!(store(&index), want);
    index.fail(kept);
    assert_eq!(state_at(&index, &loc("m.md", 0)), Some(TaskState::Open));
}

#[test]
fn replay_refusal_is_not_shown() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let mut flagged = row("n.md", 0, "2026-12-05", "-");
    flagged.invalid_tokens = 1;
    let mut index = AgendaIndex::build(vec![flagged.clone()], td(today)).expect("one row");
    let at = loc("n.md", 0);
    let defer = index.act(&at, Action::DeferOneDay).expect("open row");
    let remove = index
        .act(&at, Action::RemoveInvalidToken)
        .expect("one invalid token");
    assert_eq!(index.row(&at).map(|r| r.invalid_tokens), Some(0));
    let mut raced = flagged.clone();
    raced.invalid_tokens = 0;
    raced.dates.sched = Some(d("2026-12-06"));
    index
        .succeed(defer, &path, vec![raced.clone()], same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), vec![raced.clone()]);
    index.fail(remove);
    assert_eq!(store(&index), vec![raced.clone()]);

    let mut index = AgendaIndex::build(vec![flagged.clone()], td(today)).expect("one row");
    let done = index.act(&at, Action::Done).expect("open row");
    let mut closed = flagged.clone();
    closed.state = TaskState::Cancelled;
    let cancel_stacked = index.act(&at, Action::Cancel);
    assert_eq!(cancel_stacked.map(|t| t.id()), Err(Refusal::NotOnAgenda));
    index
        .succeed(done, &path, vec![closed.clone()], same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), vec![closed]);
}

#[test]
fn edit_remap() {
    let grow = Edit {
        start: 10,
        old_len: 5,
        new_len: 8,
    };
    assert_eq!(grow.remap(0), Some(0));
    assert_eq!(grow.remap(9), Some(9));
    assert_eq!(grow.remap(10), Some(10));
    assert_eq!(grow.remap(11), None);
    assert_eq!(grow.remap(14), None);
    assert_eq!(grow.remap(15), Some(18));
    assert_eq!(grow.remap(40), Some(43));
    let shrink = Edit {
        start: 10,
        old_len: 5,
        new_len: 2,
    };
    assert_eq!(shrink.remap(15), Some(12));
    assert_eq!(shrink.remap(16), Some(13));
    let huge = Edit {
        start: 0,
        old_len: 1,
        new_len: usize::MAX,
    };
    assert_eq!(huge.remap(1), Some(usize::MAX));
    assert_eq!(huge.remap(2), None);
    let empty = Edit {
        start: 10,
        old_len: 0,
        new_len: 3,
    };
    assert_eq!(empty.remap(10), Some(10));
    assert_eq!(empty.remap(11), Some(14));
    let empty_zero = Edit {
        start: 10,
        old_len: 0,
        new_len: 0,
    };
    assert_eq!(empty_zero.remap(10), Some(10));
    assert_eq!(empty_zero.remap(11), Some(11));
    let delete = Edit {
        start: 10,
        old_len: 5,
        new_len: 0,
    };
    assert_eq!(delete.remap(9), Some(9));
    assert_eq!(delete.remap(10), None);
    assert_eq!(delete.remap(14), None);
    assert_eq!(delete.remap(15), Some(10));
    assert_eq!(delete.remap(20), Some(15));
}

#[test]
fn succeed_wrong_path_is_rejected_without_side_effects() {
    let today = d("2026-12-05");
    let a = VaultPath::new("a.md");
    let b = VaultPath::new("b.md");
    let original = vec![
        row("a.md", 0, "2026-12-05", "-"),
        row("b.md", 0, "2026-12-05", "-"),
    ];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    let ticket_a = index.act(&loc("a.md", 0), Action::Done).expect("open row");
    assert_eq!(ticket_a.path(), &a);
    let ticket_b = index
        .act(&loc("b.md", 0), Action::Cancel)
        .expect("open row");
    assert_eq!(ticket_b.path(), &b);

    let before_store = store(&index);
    let before_today: Vec<Loc> = index.today_rows().map(|r| r.loc.clone()).collect();
    let replacement_b = vec![row("b.md", 40, "-", "-")];
    let rejected = index
        .succeed(ticket_a, &b, replacement_b, same_size(0))
        .expect_err("wrong path ticket is rejected");
    assert_eq!(
        rejected.error,
        IndexError::WrongPath {
            file: b.clone(),
            task: a.clone(),
        }
    );
    assert_eq!(store(&index), before_store);
    assert_eq!(
        index
            .today_rows()
            .map(|r| r.loc.clone())
            .collect::<Vec<_>>(),
        before_today
    );

    let mut done_a = original[0].clone();
    done_a.state = TaskState::Done;
    index
        .succeed(rejected.ticket, &a, vec![done_a.clone()], same_size(0))
        .expect("ticket still resolves on its own file");
    assert_eq!(state_at(&index, &loc("a.md", 0)), Some(TaskState::Done));
    assert_eq!(
        state_at(&index, &loc("b.md", 0)),
        Some(TaskState::Cancelled)
    );
    index.fail(ticket_b);
    assert_eq!(state_at(&index, &loc("b.md", 0)), Some(TaskState::Open));
}

#[test]
fn success_drops_pending_on_text_mismatch() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let mut first_row = row("n.md", 0, "2026-12-05", "-");
    first_row.text = "first task".to_owned();
    let mut second_row = row("n.md", 20, "2026-12-05", "-");
    second_row.text = "second task".to_owned();
    let mut index =
        AgendaIndex::build(vec![first_row.clone(), second_row.clone()], td(today)).expect("rows");

    let t1 = index
        .act(&loc("n.md", 0), Action::Defer(td(d("2026-12-08"))))
        .expect("open row");
    let t2 = index.act(&loc("n.md", 20), Action::Done).expect("open row");

    let mut reparsed_first = first_row.clone();
    reparsed_first.dates.sched = Some(d("2026-12-08"));
    let mut replaced_second = second_row.clone();
    replaced_second.loc.byte_offset = 37;
    replaced_second.text = "completely different task".to_owned();
    let inserted = Edit {
        start: 0,
        old_len: 10,
        new_len: 27,
    };
    index
        .succeed(
            t1,
            &path,
            vec![reparsed_first.clone(), replaced_second.clone()],
            inserted,
        )
        .expect("well formed");
    assert_eq!(state_at(&index, &loc("n.md", 37)), Some(TaskState::Open));
    assert_eq!(
        index.row(&loc("n.md", 37)).map(|r| r.text.as_str()),
        Some("completely different task")
    );
    index.fail(t2);
    assert_eq!(store(&index), vec![reparsed_first, replaced_second]);

    let mut index = AgendaIndex::build(vec![first_row.clone()], td(today)).expect("one row");
    let s1 = index
        .act(&loc("n.md", 0), Action::Defer(td(d("2026-12-08"))))
        .expect("open row");
    let s2 = index.act(&loc("n.md", 0), Action::Done).expect("open row");
    let mut after_first = first_row.clone();
    after_first.dates.sched = Some(d("2026-12-08"));
    index
        .succeed(s1, &path, vec![after_first.clone()], same_size(0))
        .expect("well formed");
    assert_eq!(state_at(&index, &loc("n.md", 0)), Some(TaskState::Done));
    index.fail(s2);
    assert_eq!(store(&index), vec![after_first]);
}

#[test]
fn malformed_input_is_rejected() {
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let original = vec![row("n.md", 0, "2026-12-05", "-")];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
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
        AgendaIndex::build(dup.clone(), td(today)).map(|_| ()),
        Err(IndexError::DuplicateLoc(loc("n.md", 3)))
    );
    let at = loc("n.md", 0);
    let ticket = index.act(&at, Action::Cancel).expect("open row");
    let rejected = index
        .succeed(ticket, &path, other, same_size(0))
        .expect_err("wrong path");
    assert_eq!(
        rejected.error,
        IndexError::WrongPath {
            file: path.clone(),
            task: VaultPath::new("m.md"),
        }
    );
    assert!(rejected.to_string().contains("m.md"));
    assert_eq!(state_at(&index, &at), Some(TaskState::Cancelled));
    let rejected = index
        .succeed(rejected.ticket, &path, dup, same_size(0))
        .expect_err("duplicate");
    assert_eq!(rejected.error, IndexError::DuplicateLoc(loc("n.md", 3)));
    assert_eq!(state_at(&index, &at), Some(TaskState::Cancelled));
    index.fail(rejected.ticket);
    assert_eq!(store(&index), original);

    let ticket = index.act(&at, Action::Cancel).expect("open row");
    let rejected = index
        .succeed(
            ticket,
            &path,
            vec![row("n.md", 1, "-", "-"), row("m.md", 1, "-", "-")],
            same_size(0),
        )
        .expect_err("wrong path");
    let mut cancelled = original.clone();
    cancelled[0].state = TaskState::Cancelled;
    index
        .succeed(rejected.ticket, &path, cancelled.clone(), same_size(0))
        .expect("well formed reparse");
    assert_eq!(store(&index), cancelled);
}

#[test]
fn dates_before_year_zero_are_rejected() {
    let early = Date::new(-1, 12, 31).expect("jiff date");
    assert_eq!(TaskDate::new(early), Err(IndexError::DateOutOfRange(early)));
    let first = Date::new(0, 1, 1).expect("jiff date");
    assert_eq!(TaskDate::new(first).map(TaskDate::get), Ok(first));
    assert!(
        IndexError::DateOutOfRange(early)
            .to_string()
            .contains("0000-01-01")
    );
    let today = d("2026-12-05");
    let path = VaultPath::new("n.md");
    let mut bad = row("n.md", 4, "-", "-");
    bad.dates.due = Some(early);
    assert_eq!(
        AgendaIndex::build(vec![bad.clone()], td(today)).map(|_| ()),
        Err(IndexError::RowDateOutOfRange(loc("n.md", 4)))
    );
    let mut bad_sched = row("n.md", 4, "-", "-");
    bad_sched.dates.sched = Some(early);
    assert_eq!(
        AgendaIndex::build(vec![bad_sched.clone()], td(today)).map(|_| ()),
        Err(IndexError::RowDateOutOfRange(loc("n.md", 4)))
    );
    let original = vec![row("n.md", 0, "2026-12-05", "-")];
    let mut index = AgendaIndex::build(original.clone(), td(today)).expect("unique rows");
    assert_eq!(
        index.apply_file(&path, vec![bad.clone()]),
        Err(IndexError::RowDateOutOfRange(loc("n.md", 4)))
    );
    assert_eq!(store(&index), original);
    let ticket = index.act(&loc("n.md", 0), Action::Done).expect("open row");
    let rejected = index
        .succeed(ticket, &path, vec![bad_sched], same_size(0))
        .expect_err("date out of range");
    assert_eq!(
        rejected.error,
        IndexError::RowDateOutOfRange(loc("n.md", 4))
    );
    assert!(rejected.error.to_string().contains("n.md"));
    index.fail(rejected.ticket);
    assert_eq!(store(&index), original);
    let mut first_row = row("n.md", 0, "-", "-");
    first_row.dates.sched = Some(first);
    first_row.repeat = every(1, Unit::Day);
    let mut index = AgendaIndex::build(vec![first_row.clone()], td(first)).expect("one row");
    index
        .act(&first_row.loc, Action::Done)
        .expect("advances")
        .id();
    assert_eq!(
        sched_at(&index, &first_row.loc),
        Some(Date::new(0, 1, 2).expect("jiff date"))
    );
}

struct Reference {
    today: Date,
    disk: BTreeMap<Loc, Row>,
    pending: Vec<(u64, Loc, Action, Date, String)>,
    next: u64,
}

fn reference_action(row: &Row, action: Action, today: Date) -> Result<Row, Refusal> {
    let mut next = row.clone();
    match action {
        Action::Done => match row.repeat {
            None => next.state = TaskState::Done,
            Some(rule) => {
                next.dates = advance(row.dates, rule, today).map_err(|_| Refusal::RepeatPastMax)?;
            }
        },
        Action::Defer(date) => next.dates.sched = Some(date.get()),
        Action::DeferOneDay => {
            let from = row.dates.sched.unwrap_or(today).max(today);
            next.dates.sched = Some(from.tomorrow().map_err(|_| Refusal::DeferPastMax)?);
        }
        Action::Cancel => next.state = TaskState::Cancelled,
        Action::RemoveInvalidToken => {
            if row.invalid_tokens == 0 {
                return Err(Refusal::NoSuchToken);
            }
            next.invalid_tokens -= 1;
        }
        Action::RemoveRepeatToken => {
            if !row.repeat_past_max {
                return Err(Refusal::NoSuchToken);
            }
            next.repeat = None;
            next.repeat_past_max = false;
        }
    }
    Ok(next)
}

fn reference_remap(edit: Edit, offset: usize) -> Option<usize> {
    let (o, s, old, new) = (
        offset as i128,
        edit.start as i128,
        edit.old_len as i128,
        edit.new_len as i128,
    );
    if o < s || (o == s && (old == 0 || new > 0)) {
        Some(offset)
    } else if o < s + old {
        None
    } else {
        usize::try_from(o - old + new).ok()
    }
}

impl Reference {
    fn display(&self) -> BTreeMap<Loc, Row> {
        let mut shown = self.disk.clone();
        for (at, row) in shown.iter_mut() {
            for (_, loc, action, today, _) in &self.pending {
                if loc == at
                    && row.state == TaskState::Open
                    && let Ok(next) = reference_action(row, *action, *today)
                {
                    *row = next;
                }
            }
        }
        shown
    }

    fn file(&mut self, path: &VaultPath, rows: &[Row]) {
        self.disk.retain(|l, _| l.path != *path);
        for r in rows {
            self.disk.insert(r.loc.clone(), r.clone());
        }
    }

    fn fail(&mut self, k: u64) {
        if let Some((_, at, _, _, _)) = self.pending.iter().find(|p| p.0 == k).cloned() {
            self.pending
                .retain(|(id, loc, _, _, _)| !(*loc == at && *id >= k));
        }
    }

    fn succeed(&mut self, k: u64, path: &VaultPath, rows: &[Row], edit: Edit) {
        self.pending.retain(|(id, _, _, _, _)| *id != k);
        let mut kept = Vec::new();
        for (id, mut loc, action, today, text) in std::mem::take(&mut self.pending) {
            if loc.path == *path {
                let Some(offset) = reference_remap(edit, loc.byte_offset) else {
                    continue;
                };
                loc.byte_offset = offset;
                if !rows.iter().any(|r| r.loc == loc && r.text == text) {
                    continue;
                }
            }
            kept.push((id, loc, action, today, text));
        }
        self.pending = kept;
        self.file(path, rows);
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
    Succeed(u64, usize, Vec<Row>, Edit),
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
        0u8..3,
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
                text_id,
            )| Row {
                loc: loc(POOL[path], offset),
                state,
                priority,
                dates: TaskDates { sched, due },
                repeat,
                invalid_tokens,
                repeat_past_max,
                text: format!("t{text_id}"),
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
        date_strategy().prop_map(|d| Action::Defer(td(d.unwrap_or_else(base)))),
        Just(Action::DeferOneDay),
        Just(Action::Cancel),
        Just(Action::RemoveInvalidToken),
        Just(Action::RemoveRepeatToken)
    ]
}

fn edit_strategy() -> impl Strategy<Value = Edit> {
    (0usize..6, 0usize..3, 0usize..4).prop_map(|(start, old_len, new_len)| Edit {
        start,
        old_len,
        new_len,
    })
}

fn op_strategy() -> impl Strategy<Value = Op> {
    prop_oneof![
        1 => (0..POOL.len()).prop_flat_map(|p| file_strategy(p).prop_map(move |rows| Op::File(p, rows))),
        1 => (-3i64..=3).prop_map(Op::Date),
        4 => (0..POOL.len(), 0usize..6, action_strategy()).prop_map(|(p, o, a)| Op::Act(p, o, a)),
        1 => (0u64..8).prop_map(Op::Fail),
        2 => (0u64..8, 0..POOL.len(), edit_strategy())
            .prop_flat_map(|(k, p, e)| file_strategy(p).prop_map(move |rows| Op::Succeed(k, p, rows, e))),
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

proptest! {
    #![proptest_config(ProptestConfig::with_cases(600))]

    #[test]
    fn index_matches_reference(init in initial_strategy(), ops in proptest::collection::vec(op_strategy(), 0..14)) {
        let mut index = AgendaIndex::build(init.clone(), td(base())).expect("unique rows");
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
                    reference.pending.retain(|(_, l, _, _, _)| l.path != path);
                    reference.file(&path, &rows);
                }
                Op::Date(k) => {
                    let day = base().checked_add(k.days()).expect("in range");
                    index.set_today(td(day));
                    reference.today = day;
                }
                Op::Act(p, o, action) => {
                    let at = loc(POOL[p], o);
                    let shown = reference.display();
                    let want = match shown.get(&at) {
                        Some(r) if r.state == TaskState::Open => reference_action(r, action, reference.today),
                        _ => Err(Refusal::NotOnAgenda),
                    };
                    match (index.act(&at, action), want) {
                        (Ok(ticket), Ok(next)) => {
                            prop_assert_eq!(ticket.id(), reference.next);
                            reference.pending.push((reference.next, at, action, reference.today, next.text));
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
                        reference.fail(k);
                    }
                }
                Op::Succeed(k, p, rows, edit) => {
                    let path = VaultPath::new(POOL[p]);
                    match tickets.remove(&k) {
                        Some(ticket) => {
                            match index.succeed(ticket, &path, rows.clone(), edit) {
                                Ok(()) => reference.succeed(k, &path, &rows, edit),
                                Err(rejected) => {
                                    prop_assert_eq!(
                                        rejected.error,
                                        IndexError::WrongPath {
                                            file: path.clone(),
                                            task: rejected.ticket.path().clone(),
                                        }
                                    );
                                    tickets.insert(k, rejected.ticket);
                                }
                            }
                        }
                        None => {
                            index.apply_file(&path, rows.clone()).expect("well formed");
                            reference.pending.retain(|(_, l, _, _, _)| l.path != path);
                            reference.file(&path, &rows);
                        }
                    }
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

    #[test]
    fn edit_remap_strict_mono_and_deleted_span(
        start in 0usize..32,
        old_len in 0usize..16,
        new_len in 0usize..16,
        o1 in 0usize..48,
        o2 in 0usize..48,
    ) {
        let edit = Edit { start, old_len, new_len };
        if let (Some(r1), Some(r2)) = (edit.remap(o1), edit.remap(o2)) {
            if o1 < o2 {
                prop_assert!(r1 < r2);
            } else if o2 < o1 {
                prop_assert!(r2 < r1);
            } else {
                prop_assert_eq!(r1, r2);
            }
        }
        if new_len == 0 && o1 >= start && o1 - start < old_len {
            prop_assert_eq!(edit.remap(o1), None);
        }
    }
}

const LINE: usize = 10;

#[derive(Debug, Clone, Copy)]
enum Reparse {
    WellFormed,
    OfAnotherFile,
    HoldsARowTwice,
    HoldsARowOfAnotherFile,
    HoldsADayBeforeYearZero,
}

#[derive(Debug, Clone)]
enum Live {
    Act(prop::sample::Index, Action),
    Fail(prop::sample::Index),
    Succeed {
        ticket: prop::sample::Index,
        edited: prop::sample::Index,
        old_len: usize,
        new_len: usize,
        retext: bool,
        reparse: Reparse,
    },
    Date(i64),
}

fn lines_of(path: usize) -> impl Strategy<Value = Vec<Row>> {
    prop::collection::vec(row_strategy(path), 2..5).prop_map(|mut rows| {
        for (line, row) in rows.iter_mut().enumerate() {
            row.loc.byte_offset = line * LINE;
            row.state = TaskState::Open;
        }
        rows
    })
}

fn live_strategy() -> impl Strategy<Value = Live> {
    let index = any::<prop::sample::Index>;
    prop_oneof![
        6 => (index(), action_strategy()).prop_map(|(row, action)| Live::Act(row, action)),
        2 => index().prop_map(Live::Fail),
        5 => (
            index(),
            index(),
            prop_oneof![(1usize..4).prop_map(|lines| lines * LINE), 0..=LINE],
            prop_oneof![Just(0), 0..2 * LINE],
            any::<bool>(),
            prop_oneof![
                6 => Just(Reparse::WellFormed),
                1 => Just(Reparse::OfAnotherFile),
                1 => Just(Reparse::HoldsARowTwice),
                1 => Just(Reparse::HoldsARowOfAnotherFile),
                1 => Just(Reparse::HoldsADayBeforeYearZero),
            ],
        )
            .prop_map(|(ticket, edited, old_len, new_len, retext, reparse)| Live::Succeed {
                ticket, edited, old_len, new_len, retext, reparse,
            }),
        1 => (-3i64..=3).prop_map(Live::Date),
    ]
}

fn after_edit(disk: &BTreeMap<Loc, Row>, path: &VaultPath, edit: Edit, retext: bool) -> Vec<Row> {
    let in_file = disk.values().filter(|row| row.loc.path == *path);
    let moved = in_file.filter_map(|row| {
        let offset = reference_remap(edit, row.loc.byte_offset)?;
        let mut row = row.clone();
        row.loc.byte_offset = offset;
        if retext && offset >= edit.start {
            row.text.push('!');
        }
        Some((row.loc.clone(), row))
    });
    moved.collect::<BTreeMap<_, _>>().into_values().collect()
}

fn shows(index: &AgendaIndex, reference: &Reference) -> Result<(), TestCaseError> {
    prop_assert_eq!(
        store(index),
        reference.display().into_values().collect::<Vec<_>>()
    );
    let (lists, flags) = reference.sections();
    let locs = |rows: Vec<&Row>| rows.iter().map(|r| r.loc.clone()).collect::<Vec<_>>();
    let got = [
        (SectionKind::Overdue, locs(index.overdue().collect())),
        (SectionKind::Today, locs(index.today_rows().collect())),
        (SectionKind::Upcoming, locs(index.upcoming().collect())),
        (SectionKind::Inbox, locs(index.inbox().collect())),
    ];
    for (slot, (kind, rows)) in got.into_iter().enumerate() {
        prop_assert_eq!(index.count(kind), rows.len());
        prop_assert_eq!(index.flagged(kind), flags[slot]);
        prop_assert_eq!(&rows, &lists[slot]);
    }
    Ok(())
}

fn rows_around_year_zero() -> impl Strategy<Value = Vec<Row>> {
    let day = || {
        prop::option::of((-400i64..4000).prop_map(|days| {
            Date::new(0, 1, 1)
                .expect("jiff date")
                .checked_add(days.days())
                .expect("in range")
        }))
    };
    prop::collection::vec((day(), day()), 1..4).prop_map(|days| {
        let rows = days
            .into_iter()
            .enumerate()
            .map(|(line, (sched, due))| Row {
                dates: TaskDates { sched, due },
                ..row("n.md", line * LINE, "-", "-")
            });
        rows.collect()
    })
}

proptest! {
    #![proptest_config(fixed_seed::cases(600))]

    #[test]
    fn pending_writes_follow_their_own_tasks_and_a_refused_success_changes_nothing(
        files in (lines_of(0), lines_of(2)),
        ops in prop::collection::vec(live_strategy(), 1..20),
    ) {
        let (first, second) = (VaultPath::new(POOL[0]), VaultPath::new(POOL[2]));
        let rows = [files.0, files.1].concat();
        let mut index = AgendaIndex::build(rows.clone(), td(base())).expect("unique rows");
        let mut reference = Reference {
            today: base(),
            disk: rows.into_iter().map(|r| (r.loc.clone(), r)).collect(),
            pending: Vec::new(),
            next: 0,
        };
        let mut tickets: BTreeMap<u64, WriteTicket> = BTreeMap::new();
        for op in ops {
            match op {
                Live::Date(k) => {
                    reference.today = base().checked_add(k.days()).expect("in range");
                    index.set_today(td(reference.today));
                }
                Live::Act(pick, action) => {
                    let mut open = reference.display();
                    open.retain(|_, row| row.state == TaskState::Open);
                    if open.is_empty() {
                        continue;
                    }
                    let shown = pick.get(&open.into_values().collect::<Vec<_>>()).clone();
                    match (index.act(&shown.loc, action), reference_action(&shown, action, reference.today)) {
                        (Ok(ticket), Ok(next)) => {
                            reference.pending.push((ticket.id(), shown.loc, action, reference.today, next.text));
                            tickets.insert(ticket.id(), ticket);
                        }
                        (got, want) => prop_assert_eq!(got.map(|t| t.id()).err(), want.err()),
                    }
                }
                Live::Fail(pick) => {
                    if tickets.is_empty() {
                        continue;
                    }
                    let id = *pick.get(&tickets.keys().copied().collect::<Vec<_>>());
                    index.fail(tickets.remove(&id).expect("a live ticket"));
                    reference.fail(id);
                }
                Live::Succeed { ticket, edited, old_len, new_len, retext, reparse } => {
                    if tickets.is_empty() {
                        continue;
                    }
                    let id = *ticket.get(&tickets.keys().copied().collect::<Vec<_>>());
                    let ticket = tickets.remove(&id).expect("a live ticket");
                    let own = ticket.path().clone();
                    let other = if own == first { second.clone() } else { first.clone() };
                    let path = if matches!(reparse, Reparse::OfAnotherFile) { other.clone() } else { own.clone() };
                    let starts: Vec<usize> = reference
                        .disk
                        .keys()
                        .filter(|at| at.path == path)
                        .map(|at| at.byte_offset)
                        .collect();
                    let start = if starts.is_empty() { 0 } else { *edited.get(&starts) };
                    let edit = Edit { start, old_len, new_len };
                    let mut rows = after_edit(&reference.disk, &path, edit, retext);
                    let spare = Row { loc: loc(POOL[0], 1000), ..row("n.md", 0, "-", "-") };
                    let expected = match reparse {
                        Reparse::WellFormed => None,
                        Reparse::OfAnotherFile => {
                            Some(IndexError::WrongPath { file: path.clone(), task: own.clone() })
                        }
                        Reparse::HoldsARowTwice => {
                            let at = Loc { path: path.clone(), byte_offset: 1000 };
                            rows.extend([Row { loc: at.clone(), ..spare.clone() }, Row { loc: at.clone(), ..spare }]);
                            Some(IndexError::DuplicateLoc(at))
                        }
                        Reparse::HoldsARowOfAnotherFile => {
                            rows.push(Row { loc: Loc { path: other.clone(), byte_offset: 0 }, ..spare });
                            Some(IndexError::WrongPath { file: path.clone(), task: other })
                        }
                        Reparse::HoldsADayBeforeYearZero => {
                            let at = Loc { path: path.clone(), byte_offset: 1000 };
                            let due = Date::new(-1, 12, 31).ok();
                            rows.push(Row { loc: at.clone(), dates: TaskDates { sched: None, due }, ..spare });
                            Some(IndexError::RowDateOutOfRange(at))
                        }
                    };
                    match (index.succeed(ticket, &path, rows.clone(), edit), expected) {
                        (Ok(()), None) => reference.succeed(id, &path, &rows, edit),
                        (Err(rejected), Some(error)) => {
                            prop_assert_eq!(rejected.error, error);
                            prop_assert_eq!(rejected.ticket.id(), id);
                            tickets.insert(id, rejected.ticket);
                        }
                        (got, want) => prop_assert!(false, "{:?} but expected {:?}", got, want),
                    }
                }
            }
            shows(&index, &reference)?;
        }
        for (id, ticket) in tickets {
            index.fail(ticket);
            reference.fail(id);
            shows(&index, &reference)?;
        }
        prop_assert_eq!(store(&index), reference.disk.into_values().collect::<Vec<_>>());
    }

    #[test]
    fn a_day_before_year_zero_is_refused_wherever_it_enters(rows in rows_around_year_zero()) {
        let early = |day: Option<Date>| day.is_some_and(|day| day.year() < 0);
        for day in rows.iter().flat_map(|row| [row.dates.sched, row.dates.due]).flatten() {
            let want = if day.year() < 0 { Err(IndexError::DateOutOfRange(day)) } else { Ok(day) };
            prop_assert_eq!(TaskDate::new(day).map(TaskDate::get), want);
        }
        let want = match rows.iter().find(|row| early(row.dates.sched) || early(row.dates.due)) {
            Some(row) => Err(IndexError::RowDateOutOfRange(row.loc.clone())),
            None => Ok(rows.clone()),
        };
        let built = AgendaIndex::build(rows.clone(), td(base()));
        prop_assert_eq!(built.map(|index| store(&index)), want.clone());
        let mut index = AgendaIndex::new(td(base()));
        let applied = index.apply_file(&VaultPath::new("n.md"), rows);
        prop_assert_eq!(applied.map(|()| store(&index)), want.clone());
        prop_assert_eq!(store(&index), want.unwrap_or_default());
    }
}

#[derive(Debug, Clone, Copy)]
enum LineEdit {
    Delete(usize),
    Replace(usize, usize),
    Insert(usize, usize),
}

fn line_starts(lengths: &[usize]) -> Vec<usize> {
    (0..lengths.len())
        .map(|line| lengths[..line].iter().sum())
        .collect()
}

fn check_line_edit(lengths: &[usize], line: usize, change: LineEdit) {
    let before = line_starts(lengths);
    let mut after = lengths.to_vec();
    let (at, old_len, new_len, gone) = match change {
        LineEdit::Delete(count) => {
            let old_len = after.splice(line..line + count, vec![0; count]).sum();
            (0, old_len, 0, line..line + count)
        }
        LineEdit::Replace(count, new_len) => {
            let old_len = after.splice(line..line + count, vec![0; count]).sum();
            after[line] = new_len;
            (0, old_len, new_len, line + 1..line + count)
        }
        LineEdit::Insert(at, new_len) => {
            after[line] += new_len;
            (at, 0, new_len, 0..0)
        }
    };
    let edit = Edit {
        start: before[line] + at,
        old_len,
        new_len,
    };
    for (row, start) in line_starts(&after).into_iter().enumerate() {
        assert_eq!(
            edit.remap(before[row]),
            (!gone.contains(&row)).then_some(start),
            "line {row} of {lengths:?} after {change:?} at line {line}"
        );
    }
}

proptest! {
    #![proptest_config(fixed_seed::cases(256))]

    #[test]
    fn a_row_moves_with_its_line_and_a_deleted_line_takes_its_row_away(
        lengths in prop::collection::vec(1usize..12, 1..6),
        line in any::<prop::sample::Index>(),
        count in any::<prop::sample::Index>(),
        at in any::<prop::sample::Index>(),
        new_len in 1usize..20,
        kind in 0..3,
    ) {
        let line = line.index(lengths.len());
        let count = 1 + count.index(lengths.len() - line);
        let change = match kind {
            0 => LineEdit::Delete(count),
            1 => LineEdit::Replace(count, new_len),
            _ => LineEdit::Insert(at.index(lengths[line]), new_len),
        };
        check_line_edit(&lengths, line, change);
    }
}

fn runs_of_lines(lines: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..lines).flat_map(move |line| (1..=lines - line).map(move |count| (line, count)))
}

#[test]
fn every_change_to_a_small_file_moves_and_deletes_rows_with_their_lines() {
    for lines in 1..=4 {
        for choice in 0..3usize.pow(lines as u32) {
            let lengths: Vec<usize> = (0..lines as u32)
                .map(|line| 1 + choice / 3usize.pow(line) % 3)
                .collect();
            for (line, count) in runs_of_lines(lines) {
                check_line_edit(&lengths, line, LineEdit::Delete(count));
                for new_len in 1..=4 {
                    check_line_edit(&lengths, line, LineEdit::Replace(count, new_len));
                }
            }
            for (line, length) in lengths.iter().enumerate() {
                for at in 0..*length {
                    for new_len in 1..=4 {
                        check_line_edit(&lengths, line, LineEdit::Insert(at, new_len));
                    }
                }
            }
        }
    }
}

fn check_pending_writes_after(
    before: &[Row],
    pending: &[bool],
    written: usize,
    taken: std::ops::Range<usize>,
    replacement: Option<&Row>,
) {
    let mut index = AgendaIndex::build(before.to_vec(), td(base())).expect("unique rows");
    let own = index
        .act(&before[written].loc, Action::DeferOneDay)
        .expect("an open row");
    let others: Vec<WriteTicket> = before
        .iter()
        .zip(pending)
        .filter(|(_, pending)| **pending)
        .map(|(row, _)| index.act(&row.loc, Action::Cancel).expect("an open row"))
        .collect();

    let mut file: Vec<(Row, bool)> = before
        .iter()
        .cloned()
        .zip(pending.iter().copied())
        .collect();
    file.splice(taken.clone(), replacement.map(|row| (row.clone(), false)));
    for (line, (row, _)) in file.iter_mut().enumerate() {
        row.loc.byte_offset = line * LINE;
    }
    let rows: Vec<Row> = file.iter().map(|(row, _)| row.clone()).collect();
    let shown: Vec<Row> = file
        .into_iter()
        .map(|(row, pending)| Row {
            state: if pending {
                TaskState::Cancelled
            } else {
                TaskState::Open
            },
            ..row
        })
        .collect();

    let edit = Edit {
        start: taken.start * LINE,
        old_len: taken.len() * LINE,
        new_len: if replacement.is_some() { LINE } else { 0 },
    };
    let texts: Vec<&str> = before.iter().map(|row| row.text.as_str()).collect();
    let case = format!("{texts:?}, pending {pending:?}, line {written} written, {edit:?}");
    index
        .succeed(own, &before[0].loc.path, rows.clone(), edit)
        .expect("the rows of the file");
    assert_eq!(store(&index), shown, "{case}");
    for ticket in others {
        index.fail(ticket);
    }
    assert_eq!(store(&index), rows, "{case}");
}

#[test]
fn a_pending_write_stays_with_its_line_whichever_lines_an_edit_takes_away() {
    let row_of = |line: usize, text: &str| {
        let day = base().checked_add((line as i64).days()).expect("in range");
        Row {
            dates: TaskDates {
                sched: Some(day),
                due: None,
            },
            text: text.to_owned(),
            ..row("n.md", line * LINE, "-", "-")
        }
    };
    let replacement = row_of(9, "new");
    for lines in 1..=4 {
        let choices = || {
            (0..1usize << lines).map(|choice| (0..lines).map(move |line| choice >> line & 1 == 1))
        };
        for texts in choices() {
            let before: Vec<Row> = texts
                .enumerate()
                .map(|(line, first)| row_of(line, if first { "a" } else { "b" }))
                .collect();
            for pending in choices() {
                let pending: Vec<bool> = pending.collect();
                for (line, count) in runs_of_lines(lines) {
                    for written in 0..lines {
                        for replacement in [None, Some(&replacement)] {
                            check_pending_writes_after(
                                &before,
                                &pending,
                                written,
                                line..line + count,
                                replacement,
                            );
                        }
                    }
                }
            }
        }
    }
}
