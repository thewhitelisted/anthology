use std::fmt;

use jiff::Span;
use jiff::civil::Date;

use crate::dates::{Interval, RepeatRule, Unit};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct TaskDates {
    pub sched: Option<Date>,
    pub due: Option<Date>,
}

impl TaskDates {
    pub fn placement(&self) -> Option<Date> {
        self.sched.or(self.due)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AdvanceError {
    OutOfRange,
}

impl fmt::Display for AdvanceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "advanced date would be outside 0000-01-01..=9999-12-31")
    }
}

impl std::error::Error for AdvanceError {}

const CLAMP_PERIOD_MONTHS: i64 = 4800;

pub fn advance(dates: TaskDates, rule: RepeatRule, today: Date) -> Result<TaskDates, AdvanceError> {
    match (rule, dates.placement()) {
        (RepeatRule::Every(interval), Some(placement)) => {
            let steps = steps_to_reach(placement, interval, today)?;
            let shift = |date: Option<Date>| date.map(|d| jump(d, interval, steps)).transpose();
            Ok(TaskDates {
                sched: shift(dates.sched)?,
                due: shift(dates.due)?,
            })
        }
        (RepeatRule::Every(interval) | RepeatRule::After(interval), _) => {
            from_completion(dates, interval, today)
        }
    }
}

fn from_completion(
    dates: TaskDates,
    interval: Interval,
    completed: Date,
) -> Result<TaskDates, AdvanceError> {
    let placement = jump(completed, interval, 1)?;
    match (dates.sched, dates.due) {
        (Some(sched), Some(due)) => Ok(TaskDates {
            sched: Some(placement),
            due: Some(add_days(placement, days_between(sched, due))?),
        }),
        (None, Some(_)) => Ok(TaskDates {
            sched: None,
            due: Some(placement),
        }),
        (_, None) => Ok(TaskDates {
            sched: Some(placement),
            due: None,
        }),
    }
}

fn steps_to_reach(placement: Date, interval: Interval, today: Date) -> Result<i64, AdvanceError> {
    let count = i64::from(interval.count.get());
    match interval.unit {
        Unit::Day | Unit::Week => {
            let step = count * days_per_unit(interval.unit);
            let behind = days_between(placement, today);
            Ok(at_least_one_ceil(behind, step))
        }
        Unit::Month | Unit::Year => {
            let step = count * months_per_unit(interval.unit);
            let behind = month_index(today) - month_index(placement);
            let steps = at_least_one_ceil(behind, step);
            if jump(placement, interval, steps)? < today {
                Ok(steps + 1)
            } else {
                Ok(steps)
            }
        }
    }
}

fn at_least_one_ceil(behind: i64, step: i64) -> i64 {
    if behind <= 0 {
        1
    } else {
        (behind + step - 1) / step
    }
}

pub(crate) fn jump(date: Date, interval: Interval, steps: i64) -> Result<Date, AdvanceError> {
    let count = i64::from(interval.count.get());
    match interval.unit {
        Unit::Day | Unit::Week => add_days(date, steps * count * days_per_unit(interval.unit)),
        Unit::Month | Unit::Year => {
            let step = count * months_per_unit(interval.unit);
            let target = month_index(date) + steps * step;
            let (year, month) = year_month(target)?;
            let cap = clamp_cap(date, step, steps);
            Date::new(year, month, date.day().min(cap)).map_err(|_| AdvanceError::OutOfRange)
        }
    }
}

fn clamp_cap(date: Date, step: i64, steps: i64) -> i8 {
    let mut cap = date.day();
    let start = month_index(date);
    let mut j = 1;
    while cap > 28 && j <= steps.min(CLAMP_PERIOD_MONTHS) {
        cap = cap.min(days_in_month(start + j * step));
        j += 1;
    }
    cap
}

fn days_in_month(index: i64) -> i8 {
    let year = index.div_euclid(12);
    let month = index.rem_euclid(12) + 1;
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    match month {
        2 if leap => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

fn year_month(index: i64) -> Result<(i16, i8), AdvanceError> {
    let year = i16::try_from(index.div_euclid(12)).map_err(|_| AdvanceError::OutOfRange)?;
    let month = (index.rem_euclid(12) + 1) as i8;
    Ok((year, month))
}

fn month_index(date: Date) -> i64 {
    i64::from(date.year()) * 12 + i64::from(date.month()) - 1
}

fn days_per_unit(unit: Unit) -> i64 {
    if unit == Unit::Week { 7 } else { 1 }
}

fn months_per_unit(unit: Unit) -> i64 {
    if unit == Unit::Year { 12 } else { 1 }
}

pub(crate) fn add_days(date: Date, days: i64) -> Result<Date, AdvanceError> {
    let span = Span::new()
        .try_days(days)
        .map_err(|_| AdvanceError::OutOfRange)?;
    date.checked_add(span)
        .ok()
        .filter(|result| result.year() >= 0)
        .ok_or(AdvanceError::OutOfRange)
}

pub(crate) fn days_between(from: Date, to: Date) -> i64 {
    i64::from(
        from.until(to)
            .expect("the day difference of two civil dates always fits a jiff Span")
            .get_days(),
    )
}
