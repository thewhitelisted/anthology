use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::num::NonZeroU32;
use std::path::PathBuf;

use jiff::civil::Date;

use crate::dates::RepeatRule;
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

fn priority_rank(priority: Option<Priority>) -> u8 {
    match priority {
        Some(Priority::High) => 0,
        Some(Priority::Med) => 1,
        None => 2,
        Some(Priority::Low) => 3,
    }
}

fn rank_then_location(task: &Task) -> (u8, &[u8], usize) {
    (
        priority_rank(task.priority),
        task.path.as_os_str().as_encoded_bytes(),
        task.byte_offset,
    )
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
    if task.state != TaskState::Open {
        return None;
    }
    if task.dates.due.is_some_and(|due| due < today) {
        return Some(Section::Overdue);
    }
    Some(match task.dates.placement() {
        None => Section::Inbox,
        Some(placement) if placement > today => Section::Upcoming(placement),
        Some(placement) => Section::Today {
            scheduled_days_ago: NonZeroU32::new(
                u32::try_from(days_between(placement, today))
                    .expect("placement is on or before today and within the civil date range"),
            ),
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
    overdue.sort_by_key(|&index| (tasks[index].dates.due, rank_then_location(&tasks[index])));
    today_entries.sort_by_key(|entry| {
        let (rank, path, offset) = rank_then_location(&tasks[entry.task]);
        (rank, Reverse(entry.scheduled_days_ago), path, offset)
    });
    inbox.sort_by_key(|&index| rank_then_location(&tasks[index]));
    Agenda {
        overdue,
        today: today_entries,
        upcoming: upcoming
            .into_iter()
            .map(|(date, mut day)| {
                day.sort_by_key(|&index| rank_then_location(&tasks[index]));
                UpcomingDay { date, tasks: day }
            })
            .collect(),
        inbox,
    }
}
