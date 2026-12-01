use jiff::civil::Date;
use jiff::{Span, ToSpan};
use proptest::prelude::*;
use strata_vault::dates::{Interval, RepeatRule, Unit, parse_date, parse_interval};
use strata_vault::repeat::{AdvanceError, TaskDates, advance};

const INPUT_SPACE: &[(&str, &str)] = &[
    ("today == sched takes exactly one step", "table"),
    (
        "month end Jan 31 + 1m, leap and non-leap Februaries",
        "table",
    ),
    (
        "Feb 29 + 1y and Feb 29 + 4y across a non-leap century",
        "table",
    ),
    ("year rollover Dec 31 + 1d and Dec + 1m", "table"),
    ("catch-up over thousands of missed occurrences", "table"),
    (
        "catch-up through a clamped month keeps the clamped day",
        "table",
    ),
    ("placement lands exactly on today", "table"),
    (
        "month step where the first candidate month is today's month but earlier day",
        "table",
    ),
    (
        "sched after due (deferred) heals to due == sched, all units",
        "table",
    ),
    (
        "month step with both dates keeps the day gap, not the month gap",
        "table",
    ),
    (
        "huge negative gap that used to reach before 0000-01-01",
        "table",
    ),
    ("due-only and no-date repeats, @every and @after", "table"),
    ("@after ignores how far behind the dates are", "table"),
    ("placement far in the future still takes one step", "table"),
    (
        "results past 9999-12-31 for every unit and u32::MAX counts, and due pushed past 9999-12-31 by the gap",
        "out_of_range",
    ),
    (
        "DST does not apply: dates are civil, no time zone is involved",
        "table",
    ),
    (
        "random dates 1995..2105 aimed at month ends vs one-step-at-a-time reference",
        "matches_reference",
    ),
    ("random @after vs reference", "after_matches_reference"),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("repeat.rs");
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

fn rule(text: &str) -> RepeatRule {
    let (kind, arg) = text.split_once(' ').expect("test input is a valid fixture");
    let interval = parse_interval(arg).expect("test input is a valid fixture");
    match kind {
        "every" => RepeatRule::Every(interval),
        "after" => RepeatRule::After(interval),
        _ => panic!("{kind}"),
    }
}

#[test]
fn table() {
    let cases = [
        (
            "every 1d",
            "2026-12-01",
            "-",
            "2026-12-01",
            "2026-12-02",
            "-",
        ),
        (
            "every 1w",
            "2026-11-03",
            "-",
            "2026-12-01",
            "2026-12-01",
            "-",
        ),
        (
            "every 1w",
            "2026-11-02",
            "-",
            "2026-12-01",
            "2026-12-07",
            "-",
        ),
        (
            "every 1m",
            "2026-01-31",
            "-",
            "2026-01-31",
            "2026-02-28",
            "-",
        ),
        (
            "every 1m",
            "2000-01-31",
            "-",
            "2000-01-31",
            "2000-02-29",
            "-",
        ),
        (
            "every 1m",
            "2100-01-31",
            "-",
            "2100-01-31",
            "2100-02-28",
            "-",
        ),
        (
            "every 1m",
            "2400-01-31",
            "-",
            "2400-01-31",
            "2400-02-29",
            "-",
        ),
        (
            "every 1y",
            "1999-02-28",
            "-",
            "1999-03-01",
            "2000-02-28",
            "-",
        ),
        (
            "every 1m",
            "2028-01-31",
            "-",
            "2028-01-15",
            "2028-02-29",
            "-",
        ),
        (
            "every 1y",
            "2024-02-29",
            "-",
            "2024-02-29",
            "2025-02-28",
            "-",
        ),
        (
            "every 4y",
            "2024-02-29",
            "-",
            "2024-03-01",
            "2028-02-29",
            "-",
        ),
        (
            "every 4y",
            "2096-02-29",
            "-",
            "2097-01-01",
            "2100-02-28",
            "-",
        ),
        (
            "every 1m",
            "2026-01-31",
            "-",
            "2026-03-15",
            "2026-03-28",
            "-",
        ),
        (
            "every 1d",
            "2026-12-31",
            "-",
            "2026-12-31",
            "2027-01-01",
            "-",
        ),
        (
            "every 1m",
            "2026-12-15",
            "-",
            "2026-12-15",
            "2027-01-15",
            "-",
        ),
        (
            "every 1d",
            "2020-01-01",
            "-",
            "2026-12-01",
            "2026-12-01",
            "-",
        ),
        (
            "every 1y",
            "2016-02-29",
            "-",
            "2026-12-01",
            "2027-02-28",
            "-",
        ),
        (
            "every 1m",
            "2026-03-31",
            "-",
            "2026-04-30",
            "2026-04-30",
            "-",
        ),
        (
            "every 1m",
            "2026-03-31",
            "-",
            "2026-05-01",
            "2026-05-30",
            "-",
        ),
        (
            "every 1m",
            "2026-01-10",
            "-",
            "2026-03-20",
            "2026-04-10",
            "-",
        ),
        (
            "every 6m",
            "2026-01-31",
            "-",
            "2026-02-01",
            "2026-07-31",
            "-",
        ),
        (
            "every 6m",
            "0000-01-31",
            "-",
            "9999-07-01",
            "9999-07-31",
            "-",
        ),
        (
            "every 7m",
            "0000-01-31",
            "-",
            "9999-07-01",
            "9999-07-28",
            "-",
        ),
        (
            "every 1w",
            "2027-06-01",
            "-",
            "2026-12-01",
            "2027-06-08",
            "-",
        ),
        (
            "every 1w",
            "2026-11-20",
            "2026-11-18",
            "2026-12-01",
            "2026-12-04",
            "2026-12-04",
        ),
        (
            "every 1m",
            "2026-01-30",
            "2026-01-31",
            "2026-01-30",
            "2026-02-28",
            "2026-03-01",
        ),
        (
            "every 1y",
            "2025-12-31",
            "2026-01-02",
            "2026-12-01",
            "2026-12-31",
            "2027-01-02",
        ),
        (
            "every 2w",
            "-",
            "2026-11-01",
            "2026-12-01",
            "-",
            "2026-12-13",
        ),
        (
            "every 1m",
            "-",
            "2026-10-31",
            "2026-12-01",
            "-",
            "2026-12-30",
        ),
        ("every 1w", "-", "-", "2026-12-01", "2026-12-08", "-"),
        (
            "after 1w",
            "2026-10-01",
            "2026-10-05",
            "2026-12-01",
            "2026-12-08",
            "2026-12-12",
        ),
        (
            "after 1w",
            "2026-10-05",
            "2026-10-01",
            "2026-12-01",
            "2026-12-08",
            "2026-12-08",
        ),
        (
            "after 1m",
            "-",
            "2026-11-01",
            "2027-01-31",
            "-",
            "2027-02-28",
        ),
        ("after 1d", "-", "-", "2026-12-31", "2027-01-01", "-"),
        (
            "after 3d",
            "2027-05-01",
            "-",
            "2026-12-01",
            "2026-12-04",
            "-",
        ),
        (
            "after 1y",
            "2020-01-01",
            "2020-03-01",
            "2028-02-29",
            "2029-02-28",
            "2029-04-29",
        ),
        (
            "every 1m",
            "2026-11-15",
            "2026-10-31",
            "2026-12-01",
            "2026-12-15",
            "2026-12-15",
        ),
        (
            "every 1y",
            "2026-11-30",
            "2025-01-01",
            "2026-12-01",
            "2027-11-30",
            "2027-11-30",
        ),
        (
            "every 1d",
            "2026-12-05",
            "2026-12-01",
            "2026-12-01",
            "2026-12-06",
            "2026-12-06",
        ),
        (
            "after 1d",
            "6159-12-27",
            "2001-08-30",
            "2026-12-01",
            "2026-12-02",
            "2026-12-02",
        ),
        (
            "after 1m",
            "9999-12-31",
            "0000-01-01",
            "0001-01-01",
            "0001-02-01",
            "0001-02-01",
        ),
    ];
    for (r, sched, due, today, want_sched, want_due) in cases {
        let input = TaskDates {
            sched: opt(sched),
            due: opt(due),
        };
        let got = advance(input, rule(r), d(today));
        assert_eq!(
            got,
            Ok(reference(input, rule(r), d(today))),
            "{r} {sched} {due} {today}"
        );
        assert_eq!(
            got,
            Ok(TaskDates {
                sched: opt(want_sched),
                due: opt(want_due)
            }),
            "{r} sched={sched} due={due} today={today}"
        );
    }
}

#[test]
fn error_message() {
    assert_eq!(
        AdvanceError::OutOfRange.to_string(),
        "advanced date would be after 9999-12-31"
    );
}

#[test]
fn out_of_range() {
    let cases = [
        ("every 1d", "9999-12-31", "-", "9999-12-31"),
        ("every 1w", "9999-12-25", "-", "9999-12-31"),
        ("every 1m", "9999-12-01", "-", "9999-12-01"),
        ("every 1y", "9999-01-01", "-", "9999-01-01"),
        ("every 4294967295d", "2026-01-01", "-", "2026-01-01"),
        ("every 4294967295w", "2026-01-01", "-", "2026-01-01"),
        ("every 4294967295m", "2026-01-01", "-", "2026-01-01"),
        ("every 4294967295y", "2026-01-01", "-", "2026-01-01"),
        ("after 4294967295y", "-", "-", "2026-01-01"),
        ("after 1d", "9999-12-01", "9999-12-31", "9999-12-25"),
        ("every 1d", "9999-12-30", "9999-12-31", "9999-12-30"),
        ("every 1m", "9999-11-01", "9999-12-31", "9999-10-15"),
    ];
    for (r, sched, due, today) in cases {
        assert_eq!(
            advance(
                TaskDates {
                    sched: opt(sched),
                    due: opt(due)
                },
                rule(r),
                d(today)
            ),
            Err(AdvanceError::OutOfRange),
            "{r} {sched} {due} {today}"
        );
    }
}

fn one_step(date: Date, interval: Interval) -> Date {
    let n = i64::from(interval.count.get());
    let span: Span = match interval.unit {
        Unit::Day => n.days(),
        Unit::Week => (7 * n).days(),
        Unit::Month => n.months(),
        Unit::Year => (12 * n).months(),
    };
    date.checked_add(span)
        .expect("test input is a valid fixture")
}

fn reference(dates: TaskDates, rule: RepeatRule, today: Date) -> TaskDates {
    let placed = match (rule, dates.placement()) {
        (RepeatRule::Every(iv), Some(placement)) => {
            let mut cur = one_step(placement, iv);
            while cur < today {
                cur = one_step(cur, iv);
            }
            cur
        }
        (RepeatRule::Every(iv) | RepeatRule::After(iv), _) => one_step(today, iv),
    };
    match (dates.sched, dates.due) {
        (Some(s), Some(x)) => {
            let gap = if x > s { x - s } else { Span::new() };
            TaskDates {
                sched: Some(placed),
                due: Some(
                    placed
                        .checked_add(gap)
                        .expect("generated dates stay far from 9999-12-31"),
                ),
            }
        }
        (None, Some(_)) => TaskDates {
            sched: None,
            due: Some(placed),
        },
        _ => TaskDates {
            sched: Some(placed),
            due: None,
        },
    }
}

fn check_invariant(input: TaskDates, out: TaskDates, today: Date) -> Result<(), TestCaseError> {
    let placement = out.placement().expect("advance always sets a placement");
    prop_assert!(placement >= today);
    if let (Some(s), Some(d)) = (input.sched, input.due) {
        let (s2, d2) = (out.sched.expect("sched kept"), out.due.expect("due kept"));
        prop_assert!(d2 >= s2);
        prop_assert_eq!((d2 - s2).get_days(), (d - s).get_days().max(0));
    }
    prop_assert_eq!(
        out.sched.is_some(),
        input.sched.is_some() || input.due.is_none()
    );
    prop_assert_eq!(out.due.is_some(), input.due.is_some());
    Ok(())
}

fn boundary_date() -> impl Strategy<Value = Date> {
    (
        1995i16..2105,
        1i8..=12,
        prop_oneof![1i8..=3, 27i8..=31, 1i8..=31],
    )
        .prop_map(|(y, m, day)| {
            let first = Date::new(y, m, 1).expect("test input is a valid fixture");
            Date::new(y, m, day.min(first.days_in_month())).expect("test input is a valid fixture")
        })
}

fn interval() -> impl Strategy<Value = Interval> {
    (
        prop_oneof![Just(1u32), Just(2), 1u32..=40],
        prop_oneof![
            Just(Unit::Day),
            Just(Unit::Week),
            Just(Unit::Month),
            Just(Unit::Year)
        ],
    )
        .prop_map(|(n, unit)| Interval {
            count: std::num::NonZeroU32::new(n).expect("test input is a valid fixture"),
            unit,
        })
}

fn dates() -> impl Strategy<Value = TaskDates> {
    (
        proptest::option::of(boundary_date()),
        proptest::option::of(boundary_date()),
    )
        .prop_map(|(sched, due)| TaskDates { sched, due })
}

fn today_near(dates: TaskDates) -> BoxedStrategy<Date> {
    match dates.placement() {
        Some(p) => prop_oneof![
            Just(p),
            (-40i64..=40).prop_map(move |k| p
                .checked_add(k.days())
                .expect("test input is a valid fixture")),
            boundary_date(),
        ]
        .boxed(),
        None => boundary_date().boxed(),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    #[test]
    fn matches_reference(
        (dates, today) in dates().prop_flat_map(|t| (Just(t), today_near(t))),
        iv in interval(),
    ) {
        let rule = RepeatRule::Every(iv);
        let out = advance(dates, rule, today);
        prop_assert_eq!(out, Ok(reference(dates, rule, today)));
        check_invariant(dates, out.expect("in range"), today)?;
    }

    #[test]
    fn after_matches_reference(dates in dates(), today in boundary_date(), iv in interval()) {
        let rule = RepeatRule::After(iv);
        let out = advance(dates, rule, today);
        prop_assert_eq!(out, Ok(reference(dates, rule, today)));
        check_invariant(dates, out.expect("in range"), today)?;
    }
}
