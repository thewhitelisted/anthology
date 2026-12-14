use std::fmt;
use std::num::NonZeroU32;

use jiff::civil::Date;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DateError {
    Malformed,
    InvalidDate { year: i16, month: i8, day: i8 },
}

pub const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];

impl fmt::Display for DateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DateError::Malformed => write!(f, "Not an ISO date: use YYYY-MM-DD"),
            DateError::InvalidDate { year, month, day } => {
                let name = usize::try_from(month - 1).ok().and_then(|m| MONTHS.get(m));
                match name {
                    Some(name) => write!(f, "No such date: {name} {day}, {year:04}"),
                    None => write!(f, "No such date: {year:04}-{month:02}-{day:02}"),
                }
            }
        }
    }
}

impl std::error::Error for DateError {}

pub fn parse_date(input: &str) -> Result<Date, DateError> {
    let bytes = input.as_bytes();
    let shape_ok = bytes.len() == 10
        && bytes[4] == b'-'
        && bytes[7] == b'-'
        && bytes
            .iter()
            .enumerate()
            .all(|(i, b)| i == 4 || i == 7 || b.is_ascii_digit());
    if !shape_ok {
        return Err(DateError::Malformed);
    }
    let number = |range: std::ops::Range<usize>| {
        bytes[range]
            .iter()
            .fold(0i16, |acc, b| acc * 10 + i16::from(b - b'0'))
    };
    let year = number(0..4);
    let month = number(5..7) as i8;
    let day = number(8..10) as i8;
    Date::new(year, month, day).map_err(|_| DateError::InvalidDate { year, month, day })
}

pub fn format_date(date: Date) -> String {
    format!("{:04}-{:02}-{:02}", date.year(), date.month(), date.day())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Unit {
    Day,
    Week,
    Month,
    Year,
}

impl Unit {
    fn letter(self) -> char {
        match self {
            Unit::Day => 'd',
            Unit::Week => 'w',
            Unit::Month => 'm',
            Unit::Year => 'y',
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Interval {
    pub count: NonZeroU32,
    pub unit: Unit,
}

impl fmt::Display for Interval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", self.count, self.unit.letter())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntervalError {
    Empty,
    Negative,
    MissingCount,
    LeadingZero,
    Zero,
    Overflow,
    MissingUnit,
    UnknownUnit(char),
    TrailingInput,
}

impl fmt::Display for IntervalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            IntervalError::Empty => write!(f, "Missing interval, e.g. 1w"),
            IntervalError::Negative => write!(f, "Repeat count must be positive"),
            IntervalError::MissingCount => write!(f, "Interval must start with a number"),
            IntervalError::LeadingZero => write!(f, "Remove the leading zero"),
            IntervalError::Zero => write!(f, "Repeat count must be at least 1"),
            IntervalError::Overflow => write!(f, "Repeat count is too large"),
            IntervalError::MissingUnit => write!(f, "Add a unit: d, w, m or y"),
            IntervalError::UnknownUnit(c) => {
                write!(f, "Unknown unit '{c}': use d, w, m or y")
            }
            IntervalError::TrailingInput => write!(f, "Unexpected text after the unit"),
        }
    }
}

impl std::error::Error for IntervalError {}

pub fn parse_interval(input: &str) -> Result<Interval, IntervalError> {
    if input.is_empty() {
        return Err(IntervalError::Empty);
    }
    let digits_end = input
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(input.len());
    let (digits, rest) = input.split_at(digits_end);
    if digits.is_empty() {
        return Err(if input.starts_with('-') {
            IntervalError::Negative
        } else {
            IntervalError::MissingCount
        });
    }
    if digits.len() > 1 && digits.starts_with('0') {
        return Err(IntervalError::LeadingZero);
    }
    let count: u32 = digits.parse().map_err(|_| IntervalError::Overflow)?;
    let count = NonZeroU32::new(count).ok_or(IntervalError::Zero)?;
    let mut chars = rest.chars();
    let unit = match chars.next() {
        None => return Err(IntervalError::MissingUnit),
        Some('d') => Unit::Day,
        Some('w') => Unit::Week,
        Some('m') => Unit::Month,
        Some('y') => Unit::Year,
        Some(other) => return Err(IntervalError::UnknownUnit(other)),
    };
    if chars.next().is_some() {
        return Err(IntervalError::TrailingInput);
    }
    Ok(Interval { count, unit })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RepeatRule {
    Every(Interval),
    After(Interval),
}

impl fmt::Display for RepeatRule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RepeatRule::Every(interval) => write!(f, "@every({interval})"),
            RepeatRule::After(interval) => write!(f, "@after({interval})"),
        }
    }
}
