use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Write};
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use jiff::ToSpan;
use jiff::civil::Date;
use strata_vault::agenda::{Task, TaskState, agenda};
use strata_vault::dates::{Interval, RepeatRule, Unit, format_date};
use strata_vault::repeat::{TaskDates, advance};

const INPUT_SPACE: &[(&str, &str)] = &[
    (
        "grid dates: month ends, Feb 28/29, years 0, 1999-2001, 2099-2100, 2399-2400, 9998-9999",
        "lean_model_matches_rust",
    ),
    (
        "today == placement, placement +/- 1, last day of month, far before and after",
        "lean_model_matches_rust",
    ),
    (
        "sched only, due only, both, sched after due, neither",
        "lean_model_matches_rust",
    ),
    (
        "counts 1..13, 16, 48, 100, 400, 4800, 100000, u32::MAX and random 1..1000, all units",
        "lean_model_matches_rust",
    ),
    (
        "results past 9999-12-31 must be errors on both sides",
        "lean_model_matches_rust",
    ),
    (
        "random agenda lists around month and year ends with all task states",
        "lean_model_matches_rust",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("lean_diff.rs");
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
}

fn grid() -> Vec<Date> {
    let mut dates = BTreeSet::new();
    for year in [
        0i16, 1, 1999, 2000, 2001, 2023, 2024, 2026, 2099, 2100, 2399, 2400, 9998, 9999,
    ] {
        for month in 1i8..=12 {
            let first = Date::new(year, month, 1).expect("grid year and month are valid");
            for day in [1i8, 2, 15, 28, 29, 30, 31] {
                dates.insert(
                    first
                        .with()
                        .day(day.min(first.days_in_month()))
                        .build()
                        .expect("clamped day"),
                );
            }
        }
    }
    dates.into_iter().collect()
}

fn random_date(rng: &mut Rng) -> Date {
    let year = rng.below(10000) as i16;
    let month = rng.below(12) as i8 + 1;
    let first = Date::new(year, month, 1).expect("year 0..9999 and month 1..12");
    let day = rng.below(first.days_in_month() as usize) as i8 + 1;
    Date::new(year, month, day).expect("day within month")
}

fn shifted(date: Date, days: i64) -> Option<Date> {
    let shifted = date.checked_add(days.days()).ok()?;
    (shifted.year() >= 0).then_some(shifted)
}

fn unit_letter(unit: Unit) -> &'static str {
    match unit {
        Unit::Day => "d",
        Unit::Week => "w",
        Unit::Month => "m",
        Unit::Year => "y",
    }
}

fn opt(date: Option<Date>) -> String {
    date.map_or("-".to_owned(), format_date)
}

struct Case {
    input: String,
    expected: String,
}

fn advance_case(rule: RepeatRule, dates: TaskDates, today: Date) -> Case {
    let (kind, interval) = match rule {
        RepeatRule::Every(iv) => ("every", iv),
        RepeatRule::After(iv) => ("after", iv),
    };
    let input = format!(
        "A {kind} {} {} {} {} {}",
        interval.count,
        unit_letter(interval.unit),
        opt(dates.sched),
        opt(dates.due),
        format_date(today)
    );
    let expected = match advance(dates, rule, today) {
        Ok(out) => format!("{} {}", opt(out.sched), opt(out.due)),
        Err(_) => "ERR".to_owned(),
    };
    Case { input, expected }
}

fn agenda_case(tasks: &[Task], today: Date) -> Case {
    let mut input = format!("G {}", format_date(today));
    for task in tasks {
        let state = match task.state {
            TaskState::Open => "o",
            TaskState::Done => "d",
            TaskState::Cancelled => "c",
        };
        input.push_str(&format!(
            " {state},{},{}",
            opt(task.dates.sched),
            opt(task.dates.due)
        ));
    }
    let a = agenda(tasks, today);
    let labels: Vec<String> = (0..tasks.len())
        .map(|i| {
            let mut marks = Vec::new();
            if a.overdue.contains(&i) {
                marks.push("O".to_owned());
            }
            for e in a.today.iter().filter(|e| e.task == i) {
                marks.push(format!(
                    "T{}",
                    e.scheduled_days_ago.map_or(0, NonZeroU32::get)
                ));
            }
            for day in a.upcoming.iter().filter(|d| d.tasks.contains(&i)) {
                marks.push(format!("U{}", format_date(day.date)));
            }
            if a.inbox.contains(&i) {
                marks.push("I".to_owned());
            }
            if marks.is_empty() {
                "-".to_owned()
            } else {
                marks.join("+")
            }
        })
        .collect();
    Case {
        input,
        expected: labels.join(" "),
    }
}

const COUNTS: &[u32] = &[
    1,
    2,
    3,
    4,
    6,
    7,
    12,
    13,
    16,
    48,
    100,
    400,
    4800,
    100_000,
    u32::MAX,
];
const UNITS: &[Unit] = &[Unit::Day, Unit::Week, Unit::Month, Unit::Year];

fn rule(rng: &mut Rng) -> RepeatRule {
    let count = if rng.below(3) == 0 {
        rng.below(1000) as u32 + 1
    } else {
        rng.pick(COUNTS)
    };
    let iv = Interval {
        count: NonZeroU32::new(count).expect("counts are positive"),
        unit: rng.pick(UNITS),
    };
    if rng.below(4) == 0 {
        RepeatRule::After(iv)
    } else {
        RepeatRule::Every(iv)
    }
}

fn cases() -> Vec<Case> {
    let grid = grid();
    let mut rng = Rng(0x5eed_1234_abcd_0001);
    let mut cases = Vec::new();
    for &p in &grid {
        for &count in &[1u32, 2, 12, 13] {
            for &unit in UNITS {
                let iv = Interval {
                    count: NonZeroU32::new(count).expect("positive"),
                    unit,
                };
                for rule in [RepeatRule::Every(iv), RepeatRule::After(iv)] {
                    let todays = [
                        Some(p),
                        shifted(p, 1),
                        Some(p.last_of_month()),
                        shifted(p, -1),
                    ];
                    for today in todays.into_iter().flatten() {
                        for dates in [
                            TaskDates {
                                sched: Some(p),
                                due: None,
                            },
                            TaskDates {
                                sched: None,
                                due: Some(p),
                            },
                            TaskDates {
                                sched: Some(p),
                                due: shifted(p, 3),
                            },
                            TaskDates {
                                sched: Some(p),
                                due: shifted(p, -3),
                            },
                            TaskDates {
                                sched: None,
                                due: None,
                            },
                        ] {
                            cases.push(advance_case(rule, dates, today));
                        }
                    }
                }
            }
        }
    }
    for _ in 0..150_000 {
        let date = |rng: &mut Rng| match rng.below(3) {
            0 => rng.pick(&grid),
            _ => random_date(rng),
        };
        let sched = (rng.below(4) != 0).then(|| date(&mut rng));
        let due = match rng.below(4) {
            0 => None,
            1 => sched.and_then(|s| shifted(s, rng.below(60) as i64 - 30)),
            _ => Some(date(&mut rng)),
        };
        let dates = TaskDates { sched, due };
        let today = match (rng.below(3), dates.placement()) {
            (0, Some(p)) => shifted(p, rng.below(800) as i64 - 400).unwrap_or(p),
            (1, _) => rng.pick(&grid),
            _ => random_date(&mut rng),
        };
        let r = rule(&mut rng);
        cases.push(advance_case(r, dates, today));
    }
    for _ in 0..30_000 {
        let today = if rng.below(2) == 0 {
            rng.pick(&grid)
        } else {
            random_date(&mut rng)
        };
        let near = |rng: &mut Rng| shifted(today, rng.below(9) as i64 - 4);
        let tasks: Vec<Task> = (0..rng.below(12))
            .map(|_| Task {
                state: rng.pick(&[
                    TaskState::Open,
                    TaskState::Open,
                    TaskState::Done,
                    TaskState::Cancelled,
                ]),
                dates: TaskDates {
                    sched: if rng.below(2) == 0 {
                        near(&mut rng)
                    } else {
                        None
                    },
                    due: if rng.below(2) == 0 {
                        near(&mut rng)
                    } else {
                        None
                    },
                },
                repeat: None,
                priority: None,
                tags: Vec::new(),
                path: std::path::PathBuf::from(format!("n{}.md", rng.below(5))),
                byte_offset: rng.below(1000),
            })
            .collect();
        cases.push(agenda_case(&tasks, today));
    }
    cases
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_model_matches_rust() {
    let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let lake = std::env::var("LAKE").unwrap_or_else(|_| "lake".to_owned());
    let status = Command::new(&lake)
        .arg("build")
        .current_dir(&lean_dir)
        .status()
        .expect("lake runs");
    assert!(status.success(), "lake build failed");
    let cases = cases();
    let mut child = Command::new(lean_dir.join(".lake/build/bin/strata-model"))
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
    let advance_cases = cases.iter().filter(|c| c.input.starts_with('A')).count();
    let errors = cases.iter().filter(|c| c.expected == "ERR").count();
    println!(
        "lean differential: {} cases ({} advance, {} agenda, {} out-of-range errors), {} mismatches",
        cases.len(),
        advance_cases,
        cases.len() - advance_cases,
        errors,
        mismatches.len()
    );
    assert!(
        mismatches.is_empty(),
        "{}",
        mismatches
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
