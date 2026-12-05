use std::collections::BTreeMap;
use std::num::NonZeroU32;
use std::path::PathBuf;

use jiff::civil::Date;

use crate::dates::RepeatRule;
use crate::registry::overlap::path_key;
use crate::repeat::{TaskDates, days_between};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskState {
    Open,
    Done,
    Cancelled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Priority {
    High,
    Med,
    Low,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Task {
    pub state: TaskState,
    pub dates: TaskDates,
    pub repeat: Option<RepeatRule>,
    pub priority: Option<Priority>,
    pub tags: Vec<String>,
    pub path: PathBuf,
    pub byte_offset: usize,
}

pub(crate) fn priority_rank(priority: Option<Priority>) -> u8 {
    match priority {
        Some(Priority::High) => 0,
        Some(Priority::Med) => 1,
        None => 2,
        Some(Priority::Low) => 3,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PathOrder {
    folded: String,
    raw: Vec<u8>,
}

impl PathOrder {
    pub fn of(path: &std::path::Path) -> PathOrder {
        PathOrder {
            folded: path_key(&path.to_string_lossy(), false),
            raw: path.as_os_str().as_encoded_bytes().to_vec(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SectionKind {
    Overdue,
    Today,
    Upcoming,
    Inbox,
}

pub fn section_kind(state: TaskState, dates: &TaskDates, today: Date) -> Option<SectionKind> {
    if state != TaskState::Open {
        return None;
    }
    match dates.due {
        Some(due) if due < today => return Some(SectionKind::Overdue),
        Some(due) if due == today => return Some(SectionKind::Today),
        _ => {}
    }
    Some(match dates.placement() {
        None => SectionKind::Inbox,
        Some(placement) if placement > today => SectionKind::Upcoming,
        Some(_) => SectionKind::Today,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Section {
    Overdue,
    Today {
        scheduled_days_ago: Option<NonZeroU32>,
    },
    Upcoming(Date),
    Inbox,
}

pub fn classify(task: &Task, today: Date) -> Option<Section> {
    let placement = task.dates.placement();
    Some(match section_kind(task.state, &task.dates, today)? {
        SectionKind::Overdue => Section::Overdue,
        SectionKind::Inbox => Section::Inbox,
        SectionKind::Upcoming => Section::Upcoming(
            placement.expect("an Upcoming task is placed by its sched or due date"),
        ),
        SectionKind::Today => Section::Today {
            scheduled_days_ago: placement.filter(|&p| p <= today).and_then(|p| {
                NonZeroU32::new(
                    u32::try_from(days_between(p, today))
                        .expect("placement is on or before today and within the civil date range"),
                )
            }),
        },
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TodayEntry {
    pub task: usize,
    pub scheduled_days_ago: Option<NonZeroU32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpcomingDay {
    pub date: Date,
    pub tasks: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Agenda {
    pub overdue: Vec<usize>,
    pub today: Vec<TodayEntry>,
    pub upcoming: Vec<UpcomingDay>,
    pub inbox: Vec<usize>,
}

pub fn agenda(tasks: &[Task], today: Date) -> Agenda {
    let mut overdue = Vec::new();
    let mut today_entries = Vec::new();
    let mut upcoming: BTreeMap<Date, Vec<usize>> = BTreeMap::new();
    let mut inbox = Vec::new();
    for (index, task) in tasks.iter().enumerate() {
        match classify(task, today) {
            None => {}
            Some(Section::Overdue) => overdue.push(index),
            Some(Section::Today { scheduled_days_ago }) => today_entries.push(TodayEntry {
                task: index,
                scheduled_days_ago,
            }),
            Some(Section::Upcoming(date)) => upcoming.entry(date).or_default().push(index),
            Some(Section::Inbox) => inbox.push(index),
        }
    }
    let order: Vec<PathOrder> = tasks.iter().map(|t| PathOrder::of(&t.path)).collect();
    let tail = |index: usize| (order[index].clone(), tasks[index].byte_offset);
    let rank = |index: usize| priority_rank(tasks[index].priority);
    overdue.sort_by_cached_key(|&index| (tasks[index].dates.due, rank(index), tail(index)));
    today_entries.sort_by_cached_key(|entry| {
        (
            rank(entry.task),
            tasks[entry.task].dates.placement(),
            tail(entry.task),
        )
    });
    inbox.sort_by_cached_key(|&index| (rank(index), tail(index)));
    Agenda {
        overdue,
        today: today_entries,
        upcoming: upcoming
            .into_iter()
            .map(|(date, mut day)| {
                day.sort_by_cached_key(|&index| (rank(index), tail(index)));
                UpcomingDay { date, tasks: day }
            })
            .collect(),
        inbox,
    }
}
