use std::num::NonZeroU32;

use anthology_vault::dates::{
    DateError, Interval, IntervalError, RepeatRule, Unit, format_date, parse_date, parse_interval,
};
use jiff::civil::Date;
use proptest::prelude::*;

const INPUT_SPACE: &[(&str, &str)] = &[
    (
        "canonical dates incl. 0000-01-01 and 9999-12-31",
        "canonical_dates_round_trip",
    ),
    ("leap day valid and invalid", "leap_days"),
    (
        "impossible calendar dates",
        "impossible_dates_are_typed_errors",
    ),
    (
        "non-canonical date shapes",
        "non_canonical_dates_are_malformed",
    ),
    (
        "unicode and whitespace in dates",
        "non_canonical_dates_are_malformed",
    ),
    (
        "every interval unit and large counts",
        "canonical_intervals_round_trip",
    ),
    ("u32::MAX and u32::MAX + 1 counts", "count_bounds"),
    ("every interval error variant", "interval_errors"),
    ("random canonical dates", "date_print_parse_identity"),
    (
        "random canonical intervals",
        "interval_print_parse_identity",
    ),
    ("repeat rule token text", "repeat_rule_tokens"),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("tokens.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

fn date(y: i16, m: i8, d: i8) -> Date {
    Date::new(y, m, d).expect("test input is a valid fixture")
}

#[test]
fn canonical_dates_round_trip() {
    for text in [
        "2026-12-03",
        "0000-01-01",
        "9999-12-31",
        "2026-01-01",
        "1970-06-15",
    ] {
        assert_eq!(format_date(parse_date(text).unwrap()), text);
    }
    assert_eq!(parse_date("2026-12-03").unwrap(), date(2026, 12, 3));
}

#[test]
fn leap_days() {
    assert_eq!(parse_date("2024-02-29").unwrap(), date(2024, 2, 29));
    assert_eq!(parse_date("2000-02-29").unwrap(), date(2000, 2, 29));
    assert_eq!(
        parse_date("1900-02-29"),
        Err(DateError::InvalidDate {
            year: 1900,
            month: 2,
            day: 29
        })
    );
    assert_eq!(
        parse_date("2026-02-29"),
        Err(DateError::InvalidDate {
            year: 2026,
            month: 2,
            day: 29
        })
    );
}

#[test]
fn impossible_dates_are_typed_errors() {
    for (text, year, month, day) in [
        ("2026-02-30", 2026, 2, 30),
        ("2026-04-31", 2026, 4, 31),
        ("2026-13-01", 2026, 13, 1),
        ("2026-00-10", 2026, 0, 10),
        ("2026-01-00", 2026, 1, 0),
        ("2026-99-99", 2026, 99, 99),
    ] {
        assert_eq!(
            parse_date(text),
            Err(DateError::InvalidDate { year, month, day }),
            "{text}"
        );
    }
}

#[test]
fn non_canonical_dates_are_malformed() {
    for text in [
        "",
        "2026-1-3",
        "2026-01-3",
        "26-01-03",
        "02026-01-03",
        "2026/01/03",
        "2026-01-03 ",
        "2026-01-031",
        " 2026-01-03",
        "2026-01-03T00:00",
        "+2026-01-03",
        "-2026-01-03",
        "2026-0a-03",
        "２026-01-03",
        "2026-01-0é",
        "20260103",
    ] {
        assert_eq!(parse_date(text), Err(DateError::Malformed), "{text:?}");
    }
}

fn interval(count: u32, unit: Unit) -> Interval {
    Interval {
        count: NonZeroU32::new(count).expect("test input is a valid fixture"),
        unit,
    }
}

#[test]
fn canonical_intervals_round_trip() {
    for (text, expected) in [
        ("1d", interval(1, Unit::Day)),
        ("2w", interval(2, Unit::Week)),
        ("1m", interval(1, Unit::Month)),
        ("10y", interval(10, Unit::Year)),
        ("365d", interval(365, Unit::Day)),
    ] {
        assert_eq!(parse_interval(text), Ok(expected));
        assert_eq!(expected.to_string(), text);
    }
}

#[test]
fn count_bounds() {
    assert_eq!(
        parse_interval("4294967295d"),
        Ok(interval(u32::MAX, Unit::Day))
    );
    assert_eq!(parse_interval("4294967296d"), Err(IntervalError::Overflow));
    assert_eq!(
        parse_interval("99999999999999999999999w"),
        Err(IntervalError::Overflow)
    );
}

#[test]
fn interval_errors() {
    for (text, err) in [
        ("", IntervalError::Empty),
        ("-1w", IntervalError::Negative),
        ("w", IntervalError::MissingCount),
        ("+1w", IntervalError::MissingCount),
        (" 1w", IntervalError::MissingCount),
        ("01w", IntervalError::LeadingZero),
        ("00w", IntervalError::LeadingZero),
        ("0w", IntervalError::Zero),
        ("0", IntervalError::Zero),
        ("1", IntervalError::MissingUnit),
        ("1W", IntervalError::UnknownUnit('W')),
        ("1h", IntervalError::UnknownUnit('h')),
        ("1 w", IntervalError::UnknownUnit(' ')),
        ("1.0w", IntervalError::UnknownUnit('.')),
        ("1é", IntervalError::UnknownUnit('é')),
        ("1wk", IntervalError::TrailingInput),
        ("1w ", IntervalError::TrailingInput),
        ("1w1d", IntervalError::TrailingInput),
    ] {
        assert_eq!(parse_interval(text), Err(err), "{text:?}");
    }
}

#[test]
fn error_messages() {
    for (argument, message) in [
        ("fri", "Not an ISO date: use YYYY-MM-DD"),
        ("10000-01-01", "Not an ISO date: use YYYY-MM-DD"),
        ("2026-02-30", "No such date: Feb 30, 2026"),
        ("0007-12-00", "No such date: Dec 0, 0007"),
        ("2026-13-01", "No such date: 2026-13-01"),
        ("2026-00-10", "No such date: 2026-00-10"),
        ("0007-99-00", "No such date: 0007-99-00"),
    ] {
        let error = parse_date(argument).expect_err(argument);
        assert_eq!(error.to_string(), message, "{argument}");
    }
    let months = [
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
    ];
    for (month, name) in (1..).zip(months) {
        let error = parse_date(&format!("2026-{month:02}-32")).expect_err(name);
        assert_eq!(error.to_string(), format!("No such date: {name} 32, 2026"));
    }
    for (argument, message) in [
        ("", "Missing interval, e.g. 1w"),
        ("-1w", "Repeat count must be positive"),
        ("w", "Interval must start with a number"),
        ("02w", "Remove the leading zero"),
        ("0w", "Repeat count must be at least 1"),
        ("4294967296d", "Repeat count is too large"),
        ("3", "Add a unit: d, w, m or y"),
        ("1W", "Unknown unit 'W': use d, w, m or y"),
        ("1w2d", "Unexpected text after the unit"),
    ] {
        let error = parse_interval(argument).expect_err(argument);
        assert_eq!(error.to_string(), message, "{argument}");
    }
}

#[test]
fn repeat_rule_tokens() {
    assert_eq!(
        RepeatRule::Every(interval(2, Unit::Week)).to_string(),
        "@every(2w)"
    );
    assert_eq!(
        RepeatRule::After(interval(1, Unit::Month)).to_string(),
        "@after(1m)"
    );
}

fn canonical_date() -> impl Strategy<Value = Date> {
    (0i16..=9999, 1i8..=12, 1i8..=31)
        .prop_filter_map("calendar date", |(y, m, d)| Date::new(y, m, d).ok())
}

fn unit() -> impl Strategy<Value = Unit> {
    prop_oneof![
        Just(Unit::Day),
        Just(Unit::Week),
        Just(Unit::Month),
        Just(Unit::Year)
    ]
}

proptest! {
    #![proptest_config(test_knobs::cases_replaying_failures(256))]

    #[test]
    fn date_print_parse_identity(d in canonical_date()) {
        let text = format_date(d);
        prop_assert_eq!(text.len(), 10);
        prop_assert_eq!(parse_date(&text), Ok(d));
        prop_assert_eq!(format_date(parse_date(&text).unwrap()), text);
    }

    #[test]
    fn interval_print_parse_identity(count in 1u32..=u32::MAX, unit in unit()) {
        let iv = interval(count, unit);
        let text = iv.to_string();
        prop_assert_eq!(parse_interval(&text), Ok(iv));
        prop_assert_eq!(parse_interval(&text).unwrap().to_string(), text);
    }
}
