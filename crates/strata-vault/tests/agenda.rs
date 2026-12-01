use std::num::NonZeroU32;

use jiff::ToSpan;
use jiff::civil::Date;
use proptest::prelude::*;
use strata_vault::agenda::{
    Agenda, Priority, Section, Task, TaskState, TodayEntry, UpcomingDay, agenda, classify,
};
use strata_vault::dates::parse_date;
use strata_vault::repeat::TaskDates;

const INPUT_SPACE: &[(&str, &str)] = &[
    ("empty task list", "empty"),
    (
        "done and cancelled tasks with every date shape",
        "closed_tasks_are_in_no_section",
    ),
    (
        "due yesterday, due today, due tomorrow",
        "classification_table",
    ),
    (
        "sched yesterday with and without due, sched today, sched tomorrow",
        "classification_table",
    ),
    ("overdue wins over a future sched", "classification_table"),
    ("sched after due", "classification_table"),
    (
        "missed sched across a year boundary and many days ago",
        "classification_table",
    ),
    ("no dates", "classification_table"),
    (
        "ordering ties keep input order in every section",
        "ordering",
    ),
    ("upcoming far in the future, no horizon", "ordering"),
    (
        "priority and tags do not affect placement",
        "priority_and_tags_are_ignored",
    ),
    (
        "random task lists: partition and section definitions",
        "partition",
    ),
    (
        "DST does not apply: dates are civil, no time zone is involved",
        "classification_table",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("agenda.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

fn d(text: &str) -> Date {
    parse_date(text).expect("test input is a valid fixture")
}

fn task(state: TaskState, sched: &str, due: &str) -> Task {
    let opt = |t: &str| (t != "-").then(|| d(t));
    Task {
        state,
        dates: TaskDates {
            sched: opt(sched),
            due: opt(due),
        },
        repeat: None,
        priority: None,
        tags: Vec::new(),
    }
}

fn open(sched: &str, due: &str) -> Task {
    task(TaskState::Open, sched, due)
}

fn ago(n: u32) -> Section {
    Section::Today {
        scheduled_days_ago: NonZeroU32::new(n),
    }
}

#[test]
fn empty() {
    assert_eq!(agenda(&[], d("2026-12-01")), Agenda::default());
}

#[test]
fn classification_table() {
    let today = d("2026-12-01");
    let cases = [
        ("-", "2026-11-30", Section::Overdue),
        ("-", "2026-12-01", ago(0)),
        ("-", "2026-12-02", Section::Upcoming(d("2026-12-02"))),
        ("2026-11-30", "-", ago(1)),
        ("2026-11-30", "2026-12-05", ago(1)),
        ("2026-11-30", "2026-12-01", ago(1)),
        ("2026-11-30", "2026-11-30", Section::Overdue),
        ("2026-12-01", "-", ago(0)),
        ("2026-12-02", "-", Section::Upcoming(d("2026-12-02"))),
        ("2026-12-10", "2026-11-30", Section::Overdue),
        (
            "2026-12-10",
            "2026-12-05",
            Section::Upcoming(d("2026-12-10")),
        ),
        ("2025-12-31", "-", ago(335)),
        ("2016-12-01", "2030-01-01", ago(3652)),
        ("-", "-", Section::Inbox),
    ];
    for (sched, due, want) in cases {
        assert_eq!(
            classify(&open(sched, due), today),
            Some(want),
            "{sched} {due}"
        );
    }
    let new_year = d("2027-01-01");
    assert_eq!(classify(&open("2026-12-31", "-"), new_year), Some(ago(1)));
    assert_eq!(
        classify(&open("-", "2026-12-31"), new_year),
        Some(Section::Overdue)
    );
}

#[test]
fn closed_tasks_are_in_no_section() {
    let today = d("2026-12-01");
    for state in [TaskState::Done, TaskState::Cancelled] {
        for (sched, due) in [
            ("-", "-"),
            ("-", "2026-11-01"),
            ("2026-11-01", "-"),
            ("2026-12-01", "2026-12-01"),
            ("2027-01-01", "2027-01-02"),
        ] {
            let t = task(state, sched, due);
            assert_eq!(classify(&t, today), None);
            assert_eq!(agenda(&[t], today), Agenda::default());
        }
    }
}

#[test]
fn ordering() {
    let today = d("2026-12-01");
    let tasks = [
        open("-", "2026-11-20"),
        open("2026-12-01", "-"),
        open("2026-12-09", "-"),
        open("-", "2026-11-10"),
        open("-", "-"),
        open("2026-11-25", "-"),
        open("-", "2026-11-20"),
        open("2026-12-03", "-"),
        open("-", "-"),
        open("2026-11-30", "-"),
        open("-", "2026-12-01"),
        open("2026-12-09", "2026-12-20"),
        open("2026-11-25", "2026-12-02"),
        open("2126-01-01", "-"),
    ];
    let got = agenda(&tasks, today);
    let entry = |task, n| TodayEntry {
        task,
        scheduled_days_ago: NonZeroU32::new(n),
    };
    let day = |date: &str, tasks: Vec<usize>| UpcomingDay {
        date: d(date),
        tasks,
    };
    assert_eq!(
        got,
        Agenda {
            overdue: vec![3, 0, 6],
            today: vec![
                entry(5, 6),
                entry(12, 6),
                entry(9, 1),
                entry(1, 0),
                entry(10, 0)
            ],
            upcoming: vec![
                day("2026-12-03", vec![7]),
                day("2026-12-09", vec![2, 11]),
                day("2126-01-01", vec![13]),
            ],
            inbox: vec![4, 8],
        }
    );
}

#[test]
fn priority_and_tags_are_ignored() {
    let today = d("2026-12-01");
    let plain = [
        open("-", "2026-11-30"),
        open("2026-12-04", "-"),
        open("-", "-"),
    ];
    let decorated: Vec<Task> = plain
        .iter()
        .cloned()
        .zip([Priority::High, Priority::Med, Priority::Low])
        .map(|(mut t, p)| {
            t.priority = Some(p);
            t.tags = vec!["ml".to_owned(), "work".to_owned()];
            t
        })
        .collect();
    assert_eq!(agenda(&plain, today), agenda(&decorated, today));
}

fn date_near() -> impl Strategy<Value = Date> {
    (-12i64..=12).prop_map(|k| {
        parse_date("2026-12-31")
            .expect("valid fixture date")
            .checked_add(k.days())
            .expect("within the civil range")
    })
}

fn any_task() -> impl Strategy<Value = Task> {
    (
        prop_oneof![
            3 => Just(TaskState::Open),
            1 => Just(TaskState::Done),
            1 => Just(TaskState::Cancelled)
        ],
        proptest::option::of(date_near()),
        proptest::option::of(date_near()),
    )
        .prop_map(|(state, sched, due)| Task {
            state,
            dates: TaskDates { sched, due },
            repeat: None,
            priority: None,
            tags: Vec::new(),
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2000))]

    #[test]
    fn partition(tasks in proptest::collection::vec(any_task(), 0..30), today in date_near()) {
        let a = agenda(&tasks, today);
        let mut seen = vec![0usize; tasks.len()];
        for &i in &a.overdue {
            seen[i] += 1;
            let due = tasks[i].dates.due;
            prop_assert!(due.is_some_and(|x| x < today));
        }
        for e in &a.today {
            seen[e.task] += 1;
            let t = &tasks[e.task];
            prop_assert!(!t.dates.due.is_some_and(|x| x < today));
            let p = t.dates.placement().unwrap();
            prop_assert!(p <= today);
            prop_assert_eq!(
                e.scheduled_days_ago.map_or(0, |n| i64::from(n.get())),
                i64::from((today - p).get_days())
            );
        }
        for day in &a.upcoming {
            prop_assert!(day.date > today);
            prop_assert!(!day.tasks.is_empty());
            for &i in &day.tasks {
                seen[i] += 1;
                let t = &tasks[i];
                prop_assert!(!t.dates.due.is_some_and(|x| x < today));
                prop_assert_eq!(t.dates.placement(), Some(day.date));
            }
            prop_assert!(day.tasks.windows(2).all(|w| w[0] < w[1]));
        }
        prop_assert!(a.upcoming.windows(2).all(|w| w[0].date < w[1].date));
        for &i in &a.inbox {
            seen[i] += 1;
            prop_assert_eq!(tasks[i].dates, TaskDates::default());
        }
        prop_assert!(a.inbox.windows(2).all(|w| w[0] < w[1]));
        let overdue_sorted = a
            .overdue
            .windows(2)
            .all(|w| (tasks[w[0]].dates.due, w[0]) < (tasks[w[1]].dates.due, w[1]));
        prop_assert!(overdue_sorted);
        let today_key = |e: &TodayEntry| (std::cmp::Reverse(e.scheduled_days_ago), e.task);
        let today_sorted = a.today.windows(2).all(|w| today_key(&w[0]) < today_key(&w[1]));
        prop_assert!(today_sorted);
        for (i, t) in tasks.iter().enumerate() {
            let want = usize::from(t.state == TaskState::Open);
            prop_assert_eq!(seen[i], want, "task {}", i);
        }
    }
}
