use std::num::NonZeroU32;
use std::path::PathBuf;

use anthology_vault::agenda::{
    Agenda, PathOrder, Priority, Section, Task, TaskState, TodayEntry, UpcomingDay, agenda,
    classify,
};
use anthology_vault::dates::parse_date;
use anthology_vault::repeat::TaskDates;
use jiff::ToSpan;
use jiff::civil::Date;
use proptest::prelude::*;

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
    (
        "due today wins over a future sched: the task is in Today",
        "classification_table",
    ),
    ("sched after due", "classification_table"),
    (
        "missed sched across a year boundary and many days ago",
        "classification_table",
    ),
    ("no dates", "classification_table"),
    (
        "ordering: due, priority (high > med > none > low), days ago, then path bytes and offset",
        "ordering",
    ),
    (
        "path ties compared case- and Unicode-folded, then by raw bytes: a.md and A.md and NFC/NFD names",
        "paths_compare_folded_then_bytes",
    ),
    ("same path, different byte offsets", "ordering"),
    (
        "random lists: agenda is the same for every permutation of the input",
        "permutation_invariant",
    ),
    ("upcoming far in the future, no horizon", "ordering"),
    (
        "priority and tags do not affect which section a task is in",
        "priority_and_tags_do_not_change_sections",
    ),
    (
        "random task lists: partition, section definitions and sort keys",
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
        path: PathBuf::from("note.md"),
        byte_offset: 0,
    }
}

fn at(sched: &str, due: &str, priority: Option<Priority>, path: &str, byte_offset: usize) -> Task {
    Task {
        priority,
        path: PathBuf::from(path),
        byte_offset,
        ..open(sched, due)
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
        ("2026-12-10", "2026-12-01", ago(0)),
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
    use Priority::{High, Low, Med};
    let today = d("2026-12-01");
    let tasks = [
        at("-", "2026-11-20", None, "b.md", 10),
        at("-", "2026-11-10", Some(Low), "a.md", 0),
        at("-", "2026-11-20", Some(High), "z.md", 5),
        at("-", "2026-11-20", None, "a.md", 99),
        at("-", "2026-11-20", None, "b.md", 2),
        at("2026-12-01", "-", Some(High), "c.md", 0),
        at("2026-11-25", "-", None, "a.md", 0),
        at("2026-11-30", "-", Some(High), "a.md", 0),
        at("2026-11-25", "-", Some(Low), "a.md", 1),
        at("-", "2026-12-01", None, "A.md", 0),
        at("2026-11-25", "-", None, "B.md", 0),
        at("2026-12-09", "-", None, "b.md", 0),
        at("2026-12-03", "-", Some(Med), "a.md", 2),
        at("2026-12-09", "-", Some(High), "c.md", 1),
        at("2026-12-09", "2026-12-20", None, "a.md", 7),
        at("2126-01-01", "-", Some(Low), "x", 0),
        at("-", "-", None, "b.md", 3),
        at("-", "-", Some(Low), "a.md", 4),
        at("-", "-", Some(Med), "z.md", 0),
        at("-", "-", None, "a.md", 3),
        at("-", "-", Some(High), "z.md", 1),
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
            overdue: vec![1, 2, 3, 4, 0],
            today: vec![
                entry(7, 1),
                entry(5, 0),
                entry(6, 6),
                entry(10, 6),
                entry(9, 0),
                entry(8, 6),
            ],
            upcoming: vec![
                day("2026-12-03", vec![12]),
                day("2026-12-09", vec![13, 14, 11]),
                day("2126-01-01", vec![15]),
            ],
            inbox: vec![20, 18, 19, 16, 17],
        }
    );
}

#[test]
fn paths_compare_folded_then_bytes() {
    let today = d("2026-12-01");
    let tasks = [
        at("-", "-", None, "z.md", 0),
        at("-", "-", None, "\u{e9}.md", 0),
        at("-", "-", None, "a/b.md", 0),
        at("-", "-", None, "a.b.md", 0),
        at("-", "-", None, "Z.md", 0),
        at("-", "-", None, "e\u{301}.md", 0),
        at("-", "-", None, "B.md", 0),
        at("-", "-", None, "b.md", 0),
    ];
    assert_eq!(agenda(&tasks, today).inbox, vec![3, 2, 6, 7, 4, 0, 5, 1]);
}

#[test]
fn priority_and_tags_do_not_change_sections() {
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
        prop_oneof![
            Just(None),
            Just(Some(Priority::High)),
            Just(Some(Priority::Med)),
            Just(Some(Priority::Low))
        ],
        prop_oneof![
            Just("a.md"),
            Just("b.md"),
            Just("A.md"),
            Just("a/b.md"),
            Just("a.b.md"),
            Just("é.md")
        ],
        0usize..4,
    )
        .prop_map(|(state, sched, due, priority, path, offset)| Task {
            state,
            dates: TaskDates { sched, due },
            repeat: None,
            priority,
            tags: Vec::new(),
            path: PathBuf::from(path),
            byte_offset: offset,
        })
}

fn unique_tasks() -> impl Strategy<Value = Vec<Task>> {
    proptest::collection::vec(any_task(), 0..30).prop_map(|mut tasks| {
        for (i, t) in tasks.iter_mut().enumerate() {
            t.byte_offset = t.byte_offset * 100 + i;
        }
        tasks
    })
}

fn rank(task: &Task) -> usize {
    [
        Some(Priority::High),
        Some(Priority::Med),
        None,
        Some(Priority::Low),
    ]
    .iter()
    .position(|p| *p == task.priority)
    .expect("every priority is listed")
}

fn location(task: &Task) -> (PathOrder, usize) {
    (PathOrder::of(&task.path), task.byte_offset)
}

type Keyed = (
    Vec<(PathOrder, usize)>,
    Vec<((PathOrder, usize), Option<NonZeroU32>)>,
    Vec<(Date, Vec<(PathOrder, usize)>)>,
    Vec<(PathOrder, usize)>,
);

fn keyed(a: &Agenda, tasks: &[Task]) -> Keyed {
    let loc = |i: usize| location(&tasks[i]);
    (
        a.overdue.iter().map(|&i| loc(i)).collect(),
        a.today
            .iter()
            .map(|e| (loc(e.task), e.scheduled_days_ago))
            .collect(),
        a.upcoming
            .iter()
            .map(|u| (u.date, u.tasks.iter().map(|&i| loc(i)).collect()))
            .collect(),
        a.inbox.iter().map(|&i| loc(i)).collect(),
    )
}

proptest! {
    #![proptest_config(test_knobs::cases_replaying_failures(2000))]

    #[test]
    fn partition(tasks in unique_tasks(), today in date_near()) {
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
            prop_assert!(p <= today || t.dates.due == Some(today));
            prop_assert_eq!(
                e.scheduled_days_ago.map_or(0, |n| i64::from(n.get())),
                i64::from((today - p).get_days()).max(0)
            );
        }
        for day in &a.upcoming {
            prop_assert!(day.date > today);
            prop_assert!(!day.tasks.is_empty());
            for &i in &day.tasks {
                seen[i] += 1;
                let t = &tasks[i];
                prop_assert!(!t.dates.due.is_some_and(|x| x <= today));
                prop_assert_eq!(t.dates.placement(), Some(day.date));
            }
            let day_sorted = day
                .tasks
                .windows(2)
                .all(|w| (rank(&tasks[w[0]]), location(&tasks[w[0]])) < (rank(&tasks[w[1]]), location(&tasks[w[1]])));
            prop_assert!(day_sorted);
        }
        prop_assert!(a.upcoming.windows(2).all(|w| w[0].date < w[1].date));
        for &i in &a.inbox {
            seen[i] += 1;
            prop_assert_eq!(tasks[i].dates, TaskDates::default());
        }
        let inbox_key = |i: usize| (rank(&tasks[i]), location(&tasks[i]));
        let inbox_sorted = a.inbox.windows(2).all(|w| inbox_key(w[0]) < inbox_key(w[1]));
        prop_assert!(inbox_sorted);
        let overdue_key = |i: usize| (tasks[i].dates.due, rank(&tasks[i]), location(&tasks[i]));
        let overdue_sorted = a.overdue.windows(2).all(|w| overdue_key(w[0]) < overdue_key(w[1]));
        prop_assert!(overdue_sorted);
        let today_key = |e: &TodayEntry| {
            let t = &tasks[e.task];
            (rank(t), t.dates.placement(), location(t))
        };
        let today_sorted = a.today.windows(2).all(|w| today_key(&w[0]) < today_key(&w[1]));
        prop_assert!(today_sorted);
        let ago_matches = a.today.iter().all(|e| {
            let p = tasks[e.task].dates.placement();
            p.is_some_and(|p| e.scheduled_days_ago.map_or(0, |n| i64::from(n.get())) == i64::from((today - p).get_days()).max(0))
        });
        prop_assert!(ago_matches);
        for (i, t) in tasks.iter().enumerate() {
            let want = usize::from(t.state == TaskState::Open);
            prop_assert_eq!(seen[i], want, "task {}", i);
        }
    }

    #[test]
    fn permutation_invariant(
        (tasks, shuffled) in unique_tasks().prop_flat_map(|t| (Just(t.clone()), Just(t).prop_shuffle())),
        today in date_near(),
    ) {
        prop_assert_eq!(
            keyed(&agenda(&tasks, today), &tasks),
            keyed(&agenda(&shuffled, today), &shuffled)
        );
    }
}
