use std::fmt;
use std::num::NonZeroU32;

use jiff::civil::{Date, Weekday};

use crate::dates::{
    DateError, Interval, IntervalError, RepeatRule, Unit, format_date, parse_date, parse_interval,
};
use crate::repeat::{AdvanceError, add_days, in_canonical_range, jump};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NlOutcome {
    Date(Date),
    Repeat {
        rule: RepeatRule,
        sched: Option<Date>,
        on_weekday: bool,
    },
}

impl NlOutcome {
    pub fn canonical(&self) -> String {
        match self {
            NlOutcome::Date(date) => format_date(*date),
            NlOutcome::Repeat {
                rule,
                sched: Some(sched),
                ..
            } => format!("{rule} @sched({})", format_date(*sched)),
            NlOutcome::Repeat {
                rule, sched: None, ..
            } => rule.to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NlError {
    Empty,
    UnknownWord(String),
    MissingArgument(String),
    ExpectedWeekday(String),
    BadDayOfMonth(String),
    NoSuchDate { month: i8, day: i8 },
    Date(DateError),
    Interval(IntervalError),
    TrailingInput(String),
    OutOfRange,
}

impl fmt::Display for NlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NlError::Empty => write!(f, "expected a date"),
            NlError::UnknownWord(word) => write!(f, "unknown date word {word:?}"),
            NlError::MissingArgument(word) => write!(f, "{word:?} needs something after it"),
            NlError::ExpectedWeekday(word) => write!(f, "expected a weekday, found {word:?}"),
            NlError::BadDayOfMonth(word) => {
                write!(f, "expected a day of month 1-31, found {word:?}")
            }
            NlError::NoSuchDate { month, day } => {
                write!(f, "month {month} never has a day {day}")
            }
            NlError::Date(err) => err.fmt(f),
            NlError::Interval(err) => err.fmt(f),
            NlError::TrailingInput(rest) => write!(f, "unexpected {rest:?} after the date"),
            NlError::OutOfRange => write!(f, "date outside 0000-01-01..=9999-12-31"),
        }
    }
}

impl std::error::Error for NlError {}

impl From<AdvanceError> for NlError {
    fn from(_: AdvanceError) -> Self {
        NlError::OutOfRange
    }
}

pub fn parse_nl_date(
    input: &str,
    today: Date,
    existing_sched: Option<Date>,
) -> Result<NlOutcome, NlError> {
    let sched_in_range = existing_sched.is_none_or(in_canonical_range);
    if !in_canonical_range(today) || !sched_in_range {
        return Err(NlError::OutOfRange);
    }
    let lowered = input.to_ascii_lowercase();
    let words: Vec<&str> = lowered.split_whitespace().collect();
    let (&first, rest) = words.split_first().ok_or(NlError::Empty)?;
    let (outcome, used) = match first {
        "today" => (NlOutcome::Date(today), 0),
        "tomorrow" => (NlOutcome::Date(add_days(today, 1)?), 0),
        "next" => {
            let word = argument(first, rest)?;
            let weekday = weekday(word).ok_or_else(|| NlError::ExpectedWeekday(word.to_owned()))?;
            (NlOutcome::Date(next_weekday(today, weekday)?), 1)
        }
        "every" => {
            let word = argument(first, rest)?;
            let outcome = match weekday(word) {
                Some(weekday) => NlOutcome::Repeat {
                    rule: RepeatRule::Every(one_week()),
                    sched: Some(next_weekday(today, weekday)?),
                    on_weekday: true,
                },
                None => NlOutcome::Repeat {
                    rule: RepeatRule::Every(parse_interval(word).map_err(NlError::Interval)?),
                    sched: Some(existing_sched.unwrap_or(today)),
                    on_weekday: false,
                },
            };
            (outcome, 1)
        }
        "after" => {
            let word = argument(first, rest)?;
            let interval = parse_interval(word).map_err(NlError::Interval)?;
            (
                NlOutcome::Repeat {
                    rule: RepeatRule::After(interval),
                    sched: None,
                    on_weekday: false,
                },
                1,
            )
        }
        word if word.starts_with('+') => {
            let interval = parse_interval(&word[1..]).map_err(NlError::Interval)?;
            (NlOutcome::Date(jump(today, interval, 1)?), 0)
        }
        word if word.starts_with(|c: char| c.is_ascii_digit()) => {
            (NlOutcome::Date(parse_date(word).map_err(NlError::Date)?), 0)
        }
        word => {
            if let Some(weekday) = weekday(word) {
                (NlOutcome::Date(next_weekday(today, weekday)?), 0)
            } else if let Some(month) = month(word) {
                let day = day_of_month(argument(first, rest)?)?;
                (NlOutcome::Date(next_month_day(today, month, day)?), 1)
            } else {
                return Err(NlError::UnknownWord(word.to_owned()));
            }
        }
    };
    if rest.len() > used {
        return Err(NlError::TrailingInput(rest[used..].join(" ")));
    }
    Ok(outcome)
}

fn argument<'a>(word: &str, rest: &[&'a str]) -> Result<&'a str, NlError> {
    rest.first()
        .copied()
        .ok_or_else(|| NlError::MissingArgument(word.to_owned()))
}

fn one_week() -> Interval {
    Interval {
        count: NonZeroU32::MIN,
        unit: Unit::Week,
    }
}

fn weekday(word: &str) -> Option<Weekday> {
    Some(match word {
        "mon" | "monday" => Weekday::Monday,
        "tue" | "tuesday" => Weekday::Tuesday,
        "wed" | "wednesday" => Weekday::Wednesday,
        "thu" | "thursday" => Weekday::Thursday,
        "fri" | "friday" => Weekday::Friday,
        "sat" | "saturday" => Weekday::Saturday,
        "sun" | "sunday" => Weekday::Sunday,
        _ => return None,
    })
}

fn month(word: &str) -> Option<i8> {
    Some(match word {
        "jan" | "january" => 1,
        "feb" | "february" => 2,
        "mar" | "march" => 3,
        "apr" | "april" => 4,
        "may" => 5,
        "jun" | "june" => 6,
        "jul" | "july" => 7,
        "aug" | "august" => 8,
        "sep" | "sept" | "september" => 9,
        "oct" | "october" => 10,
        "nov" | "november" => 11,
        "dec" | "december" => 12,
        _ => return None,
    })
}

fn day_of_month(word: &str) -> Result<i8, NlError> {
    let bad = || NlError::BadDayOfMonth(word.to_owned());
    let well_formed = matches!(word.len(), 1 | 2) && word.bytes().all(|b| b.is_ascii_digit());
    if !well_formed {
        return Err(bad());
    }
    let day: i8 = word.parse().map_err(|_| bad())?;
    if !(1..=31).contains(&day) {
        return Err(bad());
    }
    Ok(day)
}

fn next_weekday(today: Date, target: Weekday) -> Result<Date, NlError> {
    let ahead =
        (target.to_monday_zero_offset() - today.weekday().to_monday_zero_offset()).rem_euclid(7);
    let ahead = if ahead == 0 { 7 } else { ahead };
    Ok(add_days(today, i64::from(ahead))?)
}

fn next_month_day(today: Date, month: i8, day: i8) -> Result<Date, NlError> {
    if Date::new(2000, month, day).is_err() {
        return Err(NlError::NoSuchDate { month, day });
    }
    (today.year()..=Date::MAX.year())
        .filter_map(|year| Date::new(year, month, day).ok())
        .find(|&date| date >= today)
        .ok_or(NlError::OutOfRange)
}
