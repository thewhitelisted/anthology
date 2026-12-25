use anthology_vault::dates::{DateError, IntervalError, format_date, parse_date};
use anthology_vault::nldate::{NlError, NlOutcome, parse_nl_date};
use jiff::civil::Date;
use proptest::prelude::*;

const INPUT_SPACE: &[(&str, &str)] = &[
    ("today, tomorrow, tomorrow across a year end", "fixed_words"),
    (
        "every weekday abbreviation and full name, today's own weekday",
        "weekdays",
    ),
    ("next + weekday equals the bare weekday", "weekdays"),
    (
        "upper and mixed case, extra whitespace",
        "case_and_whitespace",
    ),
    (
        "month day this year, today, already passed, Feb 29 in non-leap years",
        "month_days",
    ),
    (
        "relative intervals with month-end clamping and leap days",
        "relative",
    ),
    ("ISO dates, valid and invalid", "iso"),
    (
        "every weekday, every interval with and without existing sched, after",
        "repeats",
    ),
    ("every error variant", "errors"),
    ("trailing junk after every form", "trailing_junk"),
    (
        "zero-padded day 01-09 accepted; 0, 00, 005, 32 rejected",
        "month_days",
    ),
    (
        "sep and sept accepted; other 4+ letter prefixes rejected",
        "errors",
    ),
    (
        "dates near 9999-12-31 and a today before 0000-01-01",
        "out_of_range",
    ),
    ("random unicode input never panics", "never_panics"),
    (
        "random month names, days, paddings and letter cases against a day-by-day search",
        "a_month_and_day_name_the_next_such_day_however_they_are_spelled",
    ),
    (
        "random inputs of each form with today and sched on both sides of 0000-01-01",
        "days_before_year_zero_are_refused_and_all_others_give_a_day_a_note_can_hold",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("nldate.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

fn d(text: &str) -> Date {
    parse_date(text).expect("test input is a valid fixture")
}

fn canon(input: &str, today: &str, sched: Option<&str>) -> String {
    parse_nl_date(input, d(today), sched.map(d))
        .unwrap_or_else(|e| panic!("{input:?}: {e:?}"))
        .canonical()
}

const TUE: &str = "2026-12-01";

#[test]
fn fixed_words() {
    assert_eq!(canon("today", TUE, None), "2026-12-01");
    assert_eq!(canon("tomorrow", TUE, None), "2026-12-02");
    assert_eq!(canon("tomorrow", "2026-12-31", None), "2027-01-01");
    assert_eq!(
        parse_nl_date("today", d(TUE), None),
        Ok(NlOutcome::Date(d(TUE)))
    );
}

#[test]
fn weekdays() {
    let expected = [
        ("mon", "monday", "2026-12-07"),
        ("tue", "tuesday", "2026-12-08"),
        ("wed", "wednesday", "2026-12-02"),
        ("thu", "thursday", "2026-12-03"),
        ("fri", "friday", "2026-12-04"),
        ("sat", "saturday", "2026-12-05"),
        ("sun", "sunday", "2026-12-06"),
    ];
    for (short, long, date) in expected {
        for word in [short, long] {
            assert_eq!(canon(word, TUE, None), date, "{word}");
            assert_eq!(
                canon(&format!("next {word}"), TUE, None),
                date,
                "next {word}"
            );
        }
    }
    assert_eq!(canon("fri", "2026-12-31", None), "2027-01-01");
}

#[test]
fn case_and_whitespace() {
    assert_eq!(canon("TODAY", TUE, None), "2026-12-01");
    assert_eq!(canon("  Next   TUESDAY \t", TUE, None), "2026-12-08");
    assert_eq!(canon("Dec 5", TUE, None), "2026-12-05");
    assert_eq!(canon("+3D", TUE, None), "2026-12-04");
    assert_eq!(
        canon("EVERY 2W", TUE, None),
        "@every(2w) @sched(2026-12-01)"
    );
}

#[test]
fn month_days() {
    assert_eq!(canon("dec 5", TUE, None), "2026-12-05");
    assert_eq!(canon("dec 05", TUE, None), "2026-12-05");
    assert_eq!(canon("dec 09", TUE, None), "2026-12-09");
    assert_eq!(canon("jan 01", TUE, None), "2027-01-01");
    assert_eq!(canon("sept 5", TUE, None), "2027-09-05");
    assert_eq!(canon("SEPT 5", TUE, None), "2027-09-05");
    assert_eq!(canon("Sep 5", TUE, None), "2027-09-05");
    assert_eq!(canon("december 1", TUE, None), "2026-12-01");
    assert_eq!(canon("nov 30", TUE, None), "2027-11-30");
    assert_eq!(canon("jan 1", TUE, None), "2027-01-01");
    assert_eq!(canon("feb 29", TUE, None), "2028-02-29");
    assert_eq!(canon("feb 29", "2028-02-29", None), "2028-02-29");
    assert_eq!(canon("feb 29", "2028-03-01", None), "2032-02-29");
    assert_eq!(canon("feb 29", "2097-01-01", None), "2104-02-29");
    for (word, month) in [
        ("january", 1),
        ("february", 2),
        ("march", 3),
        ("april", 4),
        ("may", 5),
        ("june", 6),
        ("july", 7),
        ("august", 8),
        ("september", 9),
        ("october", 10),
        ("november", 11),
        ("jan", 1),
        ("feb", 2),
        ("mar", 3),
        ("apr", 4),
        ("jun", 6),
        ("jul", 7),
        ("aug", 8),
        ("sep", 9),
        ("oct", 10),
        ("nov", 11),
        ("dec", 12),
    ] {
        let got = parse_nl_date(&format!("{word} 15"), d(TUE), None).unwrap();
        let NlOutcome::Date(date) = got else {
            panic!("{word}")
        };
        assert_eq!(date.month(), month, "{word}");
        assert_eq!(date.day(), 15);
    }
}

#[test]
fn relative() {
    assert_eq!(canon("+3d", TUE, None), "2026-12-04");
    assert_eq!(canon("+3d", TUE, Some("2026-12-10")), "2026-12-04");
    assert_eq!(canon("+2w", TUE, None), "2026-12-15");
    assert_eq!(canon("+1m", "2026-01-31", None), "2026-02-28");
    assert_eq!(canon("+1m", "2028-01-31", None), "2028-02-29");
    assert_eq!(canon("+1y", "2028-02-29", None), "2029-02-28");
    assert_eq!(canon("+1m", "2026-12-31", None), "2027-01-31");
    assert_eq!(canon("+365d", TUE, None), "2027-12-01");
}

#[test]
fn iso() {
    assert_eq!(canon("2026-12-03", TUE, None), "2026-12-03");
    assert_eq!(canon("2020-01-01", TUE, None), "2020-01-01");
    assert_eq!(
        parse_nl_date("2026-02-30", d(TUE), None),
        Err(NlError::Date(DateError::InvalidDate {
            year: 2026,
            month: 2,
            day: 30
        }))
    );
    assert_eq!(
        parse_nl_date("2026-1-3", d(TUE), None),
        Err(NlError::Date(DateError::Malformed))
    );
}

#[test]
fn repeats() {
    assert_eq!(
        canon("every mon", TUE, None),
        "@every(1w) @sched(2026-12-07)"
    );
    assert_eq!(
        canon("every tuesday", TUE, Some("2026-12-25")),
        "@every(1w) @sched(2026-12-08)"
    );
    assert_eq!(
        canon("every 2w", TUE, None),
        "@every(2w) @sched(2026-12-01)"
    );
    assert_eq!(
        canon("every 2w", TUE, Some("2027-03-09")),
        "@every(2w) @sched(2027-03-09)"
    );
    assert_eq!(
        canon("every 1m", TUE, Some("2020-01-31")),
        "@every(1m) @sched(2020-01-31)"
    );
    assert_eq!(canon("after 1w", TUE, None), "@after(1w)");
    assert_eq!(canon("after 3y", TUE, Some("2027-01-01")), "@after(3y)");
    assert_eq!(
        canon("every 1d", TUE, None),
        "@every(1d) @sched(2026-12-01)"
    );
}

fn err(input: &str) -> NlError {
    parse_nl_date(input, d(TUE), None).expect_err("input is an error case")
}

#[test]
fn error_messages() {
    let all = [
        NlError::Empty,
        NlError::UnknownWord("x".to_owned()),
        NlError::MissingArgument("x".to_owned()),
        NlError::ExpectedWeekday("x".to_owned()),
        NlError::BadDayOfMonth("x".to_owned()),
        NlError::NoSuchDate { month: 2, day: 30 },
        NlError::Date(DateError::Malformed),
        NlError::Interval(IntervalError::Zero),
        NlError::TrailingInput("x".to_owned()),
        NlError::OutOfRange,
    ];
    let messages: std::collections::HashSet<String> = all.iter().map(|e| e.to_string()).collect();
    assert_eq!(messages.len(), all.len());
    assert!(messages.iter().all(|m| !m.is_empty()));
    assert_eq!(
        NlError::Date(DateError::Malformed).to_string(),
        DateError::Malformed.to_string()
    );
    assert_eq!(
        NlError::Interval(IntervalError::Zero).to_string(),
        IntervalError::Zero.to_string()
    );
}

#[test]
fn errors() {
    assert_eq!(err(""), NlError::Empty);
    assert_eq!(err("   \t "), NlError::Empty);
    assert_eq!(
        err("yesterday"),
        NlError::UnknownWord("yesterday".to_owned())
    );
    assert_eq!(err("tues"), NlError::UnknownWord("tues".to_owned()));
    assert_eq!(err("in 2w"), NlError::UnknownWord("in".to_owned()));
    assert_eq!(err("octo 5"), NlError::UnknownWord("octo".to_owned()));
    assert_eq!(err("janu 5"), NlError::UnknownWord("janu".to_owned()));
    assert_eq!(err("septe 5"), NlError::UnknownWord("septe".to_owned()));
    assert_eq!(err("tödäy"), NlError::UnknownWord("tödäy".to_owned()));
    assert_eq!(err("next"), NlError::MissingArgument("next".to_owned()));
    assert_eq!(err("every"), NlError::MissingArgument("every".to_owned()));
    assert_eq!(err("after"), NlError::MissingArgument("after".to_owned()));
    assert_eq!(err("dec"), NlError::MissingArgument("dec".to_owned()));
    assert_eq!(
        err("next week"),
        NlError::ExpectedWeekday("week".to_owned())
    );
    assert_eq!(err("next 1w"), NlError::ExpectedWeekday("1w".to_owned()));
    for day in ["0", "00", "005", "32", "99", "x", "5th", "123", "-1", "+5"] {
        assert_eq!(
            err(&format!("dec {day}")),
            NlError::BadDayOfMonth(day.to_owned()),
            "{day}"
        );
    }
    assert_eq!(err("feb 30"), NlError::NoSuchDate { month: 2, day: 30 });
    assert_eq!(err("apr 31"), NlError::NoSuchDate { month: 4, day: 31 });
    assert_eq!(
        err("2026-13-01"),
        NlError::Date(DateError::InvalidDate {
            year: 2026,
            month: 13,
            day: 1
        })
    );
    assert_eq!(err("5 dec"), NlError::Date(DateError::Malformed));
    assert_eq!(err("+0d"), NlError::Interval(IntervalError::Zero));
    assert_eq!(err("+"), NlError::Interval(IntervalError::Empty));
    assert_eq!(err("+-1d"), NlError::Interval(IntervalError::Negative));
    assert_eq!(err("+01d"), NlError::Interval(IntervalError::LeadingZero));
    assert_eq!(
        err("+3h"),
        NlError::Interval(IntervalError::UnknownUnit('h'))
    );
    assert_eq!(err("+3"), NlError::Interval(IntervalError::MissingUnit));
    assert_eq!(err("+3dd"), NlError::Interval(IntervalError::TrailingInput));
    assert_eq!(
        err("+99999999999d"),
        NlError::Interval(IntervalError::Overflow)
    );
    assert_eq!(
        err("every day"),
        NlError::Interval(IntervalError::MissingCount)
    );
    assert_eq!(err("every 0w"), NlError::Interval(IntervalError::Zero));
    assert_eq!(
        err("after mon"),
        NlError::Interval(IntervalError::MissingCount)
    );
    assert_eq!(err("+10000y"), NlError::OutOfRange);
}

#[test]
fn trailing_junk() {
    for input in [
        "today x",
        "tomorrow tomorrow",
        "tue 5",
        "next tue x",
        "dec 5 2027",
        "+3d x",
        "2026-12-03 x",
        "every mon tue",
        "every 2w x",
        "after 1w x",
    ] {
        let e = err(input);
        assert!(matches!(e, NlError::TrailingInput(_)), "{input}: {e:?}");
    }
    assert_eq!(
        err("dec 5 at noon"),
        NlError::TrailingInput("at noon".to_owned())
    );
}

#[test]
fn out_of_range() {
    let before_year_zero = Date::new(-1, 12, 31).expect("jiff supports negative years");
    for input in [
        "today",
        "tomorrow",
        "dec 5",
        "every 1w",
        "after 1w",
        "2026-12-03",
    ] {
        assert_eq!(
            parse_nl_date(input, before_year_zero, None),
            Err(NlError::OutOfRange),
            "{input}"
        );
        assert_eq!(
            parse_nl_date(input, d(TUE), Some(before_year_zero)),
            Err(NlError::OutOfRange),
            "{input} with an existing sched before 0000-01-01"
        );
    }
    let early_sched = Date::new(-5, 3, 1).expect("jiff supports negative years");
    assert_eq!(
        parse_nl_date("every 2w", d("2026-12-01"), Some(early_sched)),
        Err(NlError::OutOfRange)
    );
    assert_eq!(
        canon("every 2w", TUE, Some("0000-01-01")),
        "@every(2w) @sched(0000-01-01)"
    );
    let last = d("9999-12-31");
    for input in [
        "tomorrow",
        "fri",
        "next fri",
        "+1d",
        "+1m",
        "+1y",
        "dec 30",
        "every mon",
    ] {
        assert_eq!(
            parse_nl_date(input, last, None),
            Err(NlError::OutOfRange),
            "{input}"
        );
    }
    assert_eq!(format_date(last), "9999-12-31");
    assert_eq!(
        parse_nl_date("dec 31", last, None),
        Ok(NlOutcome::Date(last))
    );
    assert_eq!(
        parse_nl_date("feb 29", d("9997-01-01"), None),
        Err(NlError::OutOfRange)
    );
}

proptest! {
    #![proptest_config(test_knobs::cases_replaying_failures(256))]

    #[test]
    fn never_panics(input in "\\PC{0,24}") {
        let _ = parse_nl_date(&input, d(TUE), None);
    }

    #[test]
    fn date_outcomes_are_canonical_iso(input in prop_oneof![
        Just("today".to_owned()), Just("tomorrow".to_owned()),
        "(mon|tue|wed|thu|fri|sat|sun)", "\\+[1-9][0-9]{0,2}[dwmy]",
        "(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec) [1-9]",
    ], offset in 0i64..3000) {
        let today = d("2024-01-01").checked_add(jiff::Span::new().days(offset)).unwrap();
        if let Ok(NlOutcome::Date(date)) = parse_nl_date(&input, today, None) {
            prop_assert!(date >= today);
            prop_assert_eq!(parse_date(&format_date(date)), Ok(date));
        } else {
            prop_assert!(false, "{} did not give a date", input);
        }
    }
}

const MONTH_NAMES: &[(i8, i8, &[&str])] = &[
    (1, 31, &["jan", "january"]),
    (2, 29, &["feb", "february"]),
    (3, 31, &["mar", "march"]),
    (4, 30, &["apr", "april"]),
    (5, 31, &["may"]),
    (6, 30, &["jun", "june"]),
    (7, 31, &["jul", "july"]),
    (8, 31, &["aug", "august"]),
    (9, 30, &["sep", "sept", "september"]),
    (10, 31, &["oct", "october"]),
    (11, 30, &["nov", "november"]),
    (12, 31, &["dec", "december"]),
];

fn spelled_month() -> impl Strategy<Value = (i8, i8, String)> {
    (
        prop::sample::select(MONTH_NAMES),
        any::<prop::sample::Index>(),
        0..3,
    )
        .prop_map(|((month, longest, names), pick, case)| {
            let name = names[pick.index(names.len())];
            let name = match case {
                0 => name.to_owned(),
                1 => name.to_ascii_uppercase(),
                _ => name[..1].to_ascii_uppercase() + &name[1..],
            };
            (month, longest, name)
        })
}

fn day_around(year: i16) -> impl Strategy<Value = Date> {
    (-4i16..=4, 1i8..=12, 1i8..=28).prop_map(move |(years, month, day)| {
        Date::new(year + years, month, day).expect("a real day")
    })
}

proptest! {
    #![proptest_config(test_knobs::cases(500))]

    #[test]
    fn a_month_and_day_name_the_next_such_day_however_they_are_spelled(
        (month, longest, name) in spelled_month(),
        day in prop_oneof![1i8..=9, 1i8..=31],
        padded in any::<bool>(),
        today in day_around(2026),
    ) {
        let input = if padded { format!("{name} {day:02}") } else { format!("{name} {day}") };
        let expected = if day > longest {
            Err(NlError::NoSuchDate { month, day })
        } else {
            Ok(NlOutcome::Date(
                today
                    .series(jiff::Span::new().days(1))
                    .find(|date| (date.month(), date.day()) == (month, day))
                    .expect("every such day comes round within eight years"),
            ))
        };
        prop_assert_eq!(parse_nl_date(&input, today, None), expected, "{}", input);
    }

    #[test]
    fn days_before_year_zero_are_refused_and_all_others_give_a_day_a_note_can_hold(
        input in prop_oneof![
            "(today|tomorrow|2026-12-03)", "(next |every |)(mon|thu|sunday)", "(every |after |\\+)[1-9][dwmy]",
            "(jan|jun|dec) (01|9|28)",
        ],
        today in prop_oneof![day_around(0), day_around(2026)],
        sched in prop::option::of(prop_oneof![day_around(0), day_around(2026)]),
    ) {
        let outcome = parse_nl_date(&input, today, sched);
        if today.year() < 0 || sched.is_some_and(|sched| sched.year() < 0) {
            prop_assert_eq!(outcome, Err(NlError::OutOfRange), "{}", input);
        } else {
            let day = match outcome.expect("a well formed input and days far from year 9999") {
                NlOutcome::Date(date) => Some(date),
                NlOutcome::Repeat { sched, .. } => sched,
            };
            prop_assert!(day.is_none_or(|day| parse_date(&format_date(day)) == Ok(day)), "{}", input);
        }
    }
}
