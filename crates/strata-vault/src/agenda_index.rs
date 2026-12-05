use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use jiff::civil::Date;
use thiserror::Error;

use crate::agenda::{PathOrder, Priority, SectionKind, TaskState, priority_rank, section_kind};
use crate::dates::RepeatRule;
use crate::repeat::{TaskDates, advance};

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct PathEntry {
    order: PathOrder,
    path: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VaultPath(Arc<PathEntry>);

impl VaultPath {
    pub fn new(path: impl Into<PathBuf>) -> VaultPath {
        let path = path.into();
        VaultPath(Arc::new(PathEntry {
            order: PathOrder::of(&path),
            path,
        }))
    }

    pub fn path(&self) -> &Path {
        &self.0.path
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Loc {
    pub path: VaultPath,
    pub byte_offset: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Row {
    pub loc: Loc,
    pub state: TaskState,
    pub priority: Option<Priority>,
    pub dates: TaskDates,
    pub repeat: Option<RepeatRule>,
    pub invalid_tokens: u32,
    pub repeat_past_max: bool,
}

impl Row {
    pub fn flagged(&self) -> bool {
        self.invalid_tokens != 0 || self.repeat_past_max
    }

    fn rank(&self) -> u8 {
        priority_rank(self.priority)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Action {
    Done,
    Defer(Date),
    DeferOneDay,
    Cancel,
    RemoveInvalidToken,
    RemoveRepeatToken,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum Refusal {
    #[error("the task is not an open task on the Agenda")]
    NotOnAgenda,
    #[error("Can't advance: next date would be past 9999-12-31")]
    RepeatPastMax,
    #[error("Can't defer: the next day would be past 9999-12-31")]
    DeferPastMax,
    #[error("the task has no such token to remove")]
    NoSuchToken,
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum IndexError {
    #[error("{offset} in {path} appears twice", path = .0.path.path().display(), offset = .0.byte_offset)]
    DuplicateLoc(Loc),
    #[error("a task at {task} was given for the file {file}", task = .task.path().display(), file = .file.path().display())]
    WrongPath { file: VaultPath, task: VaultPath },
}

pub fn apply_action(row: &Row, action: Action, today: Date) -> Result<Row, Refusal> {
    let mut next = row.clone();
    match action {
        Action::Done => match row.repeat {
            None => next.state = TaskState::Done,
            Some(rule) => {
                next.dates = advance(row.dates, rule, today).map_err(|_| Refusal::RepeatPastMax)?;
            }
        },
        Action::Defer(date) => next.dates.sched = Some(date),
        Action::DeferOneDay => {
            let base = row.dates.sched.map_or(today, |sched| sched.max(today));
            next.dates.sched = Some(base.tomorrow().map_err(|_| Refusal::DeferPastMax)?);
        }
        Action::Cancel => next.state = TaskState::Cancelled,
        Action::RemoveInvalidToken => {
            next.invalid_tokens = row
                .invalid_tokens
                .checked_sub(1)
                .ok_or(Refusal::NoSuchToken)?;
        }
        Action::RemoveRepeatToken => {
            if !row.repeat_past_max {
                return Err(Refusal::NoSuchToken);
            }
            next.repeat = None;
            next.repeat_past_max = false;
        }
    }
    Ok(next)
}

#[derive(Debug)]
#[must_use = "a write ticket must be resolved with succeed or fail"]
pub struct WriteTicket {
    id: u64,
}

impl WriteTicket {
    pub fn id(&self) -> u64 {
        self.id
    }
}

#[derive(Debug, Clone)]
struct Pending {
    id: u64,
    prior: Row,
    row: Row,
}

fn slot(kind: SectionKind) -> usize {
    match kind {
        SectionKind::Overdue => 0,
        SectionKind::Today => 1,
        SectionKind::Upcoming => 2,
        SectionKind::Inbox => 3,
    }
}

fn insert_at<K: Ord, V: Ord>(map: &mut BTreeMap<K, BTreeSet<V>>, key: K, value: V) {
    map.entry(key).or_default().insert(value);
}

fn remove_at<K: Ord, V: Ord>(map: &mut BTreeMap<K, BTreeSet<V>>, key: &K, value: &V) {
    let set = map
        .get_mut(key)
        .expect("a placed row is present under its key");
    assert!(set.remove(value), "a placed row is present under its key");
    if set.is_empty() {
        map.remove(key);
    }
}

#[derive(Debug, Clone)]
pub struct AgendaIndex {
    today: Date,
    rows: BTreeMap<Loc, Row>,
    overdue: BTreeMap<Date, BTreeSet<(u8, Loc)>>,
    today_sets: [BTreeMap<Date, BTreeSet<Loc>>; 4],
    upcoming: BTreeMap<Date, BTreeSet<(u8, Loc)>>,
    inbox: BTreeSet<(u8, Loc)>,
    counts: [usize; 4],
    flagged: [usize; 4],
    due_aux: BTreeMap<Date, BTreeSet<Loc>>,
    pending: Vec<Pending>,
    next_id: u64,
}

impl AgendaIndex {
    pub fn new(today: Date) -> AgendaIndex {
        AgendaIndex {
            today,
            rows: BTreeMap::new(),
            overdue: BTreeMap::new(),
            today_sets: Default::default(),
            upcoming: BTreeMap::new(),
            inbox: BTreeSet::new(),
            counts: [0; 4],
            flagged: [0; 4],
            due_aux: BTreeMap::new(),
            pending: Vec::new(),
            next_id: 0,
        }
    }

    pub fn build(
        rows: impl IntoIterator<Item = Row>,
        today: Date,
    ) -> Result<AgendaIndex, IndexError> {
        let mut index = AgendaIndex::new(today);
        for row in rows {
            if index.rows.contains_key(&row.loc) {
                return Err(IndexError::DuplicateLoc(row.loc));
            }
            index.add(row);
        }
        Ok(index)
    }

    pub fn today(&self) -> Date {
        self.today
    }

    pub fn row(&self, loc: &Loc) -> Option<&Row> {
        self.rows.get(loc)
    }

    pub fn rows(&self) -> impl Iterator<Item = &Row> {
        self.rows.values()
    }

    pub fn flagged(&self, kind: SectionKind) -> usize {
        self.flagged[slot(kind)]
    }

    pub fn count(&self, kind: SectionKind) -> usize {
        self.counts[slot(kind)]
    }

    pub fn overdue(&self) -> impl Iterator<Item = &Row> {
        self.overdue
            .values()
            .flatten()
            .map(|(_, loc)| self.indexed(loc))
    }

    pub fn today_rows(&self) -> impl Iterator<Item = &Row> {
        self.today_sets
            .iter()
            .flat_map(|set| set.values().flatten())
            .map(|loc| self.indexed(loc))
    }

    pub fn upcoming(&self) -> impl Iterator<Item = &Row> {
        self.upcoming
            .values()
            .flatten()
            .map(|(_, loc)| self.indexed(loc))
    }

    pub fn inbox(&self) -> impl Iterator<Item = &Row> {
        self.inbox.iter().map(|(_, loc)| self.indexed(loc))
    }

    fn indexed(&self, loc: &Loc) -> &Row {
        self.rows
            .get(loc)
            .expect("every location in a section set has a stored row")
    }

    fn place(&mut self, row: &Row) {
        let Some(kind) = section_kind(row.state, &row.dates, self.today) else {
            return;
        };
        let loc = row.loc.clone();
        match kind {
            SectionKind::Overdue => insert_at(
                &mut self.overdue,
                row.dates.due.expect("an Overdue row has a due date"),
                (row.rank(), loc),
            ),
            SectionKind::Today => insert_at(
                &mut self.today_sets[usize::from(row.rank())],
                row.dates
                    .placement()
                    .expect("a Today row is placed by sched or due"),
                loc,
            ),
            SectionKind::Upcoming => insert_at(
                &mut self.upcoming,
                row.dates
                    .placement()
                    .expect("an Upcoming row is placed by sched or due"),
                (row.rank(), loc),
            ),
            SectionKind::Inbox => {
                self.inbox.insert((row.rank(), loc));
            }
        }
        self.counts[slot(kind)] += 1;
        if row.flagged() {
            self.flagged[slot(kind)] += 1;
        }
    }

    fn unplace(&mut self, row: &Row) {
        let Some(kind) = section_kind(row.state, &row.dates, self.today) else {
            return;
        };
        match kind {
            SectionKind::Overdue => remove_at(
                &mut self.overdue,
                &row.dates.due.expect("an Overdue row has a due date"),
                &(row.rank(), row.loc.clone()),
            ),
            SectionKind::Today => remove_at(
                &mut self.today_sets[usize::from(row.rank())],
                &row.dates
                    .placement()
                    .expect("a Today row is placed by sched or due"),
                &row.loc,
            ),
            SectionKind::Upcoming => remove_at(
                &mut self.upcoming,
                &row.dates
                    .placement()
                    .expect("an Upcoming row is placed by sched or due"),
                &(row.rank(), row.loc.clone()),
            ),
            SectionKind::Inbox => {
                assert!(
                    self.inbox.remove(&(row.rank(), row.loc.clone())),
                    "a placed Inbox row is present"
                );
            }
        }
        self.counts[slot(kind)] = self.counts[slot(kind)]
            .checked_sub(1)
            .expect("a placed row was counted");
        if row.flagged() {
            self.flagged[slot(kind)] = self.flagged[slot(kind)]
                .checked_sub(1)
                .expect("a placed flagged row was counted");
        }
    }

    fn add(&mut self, row: Row) {
        self.place(&row);
        if let (TaskState::Open, Some(due)) = (row.state, row.dates.due) {
            insert_at(&mut self.due_aux, due, row.loc.clone());
        }
        self.rows.insert(row.loc.clone(), row);
    }

    fn remove(&mut self, loc: &Loc) -> Row {
        let row = self.rows.remove(loc).expect("only stored rows are removed");
        self.unplace(&row);
        if let (TaskState::Open, Some(due)) = (row.state, row.dates.due) {
            remove_at(&mut self.due_aux, &due, loc);
        }
        row
    }

    fn file_range(path: &VaultPath) -> (Bound<Loc>, Bound<Loc>) {
        (
            Bound::Included(Loc {
                path: path.clone(),
                byte_offset: 0,
            }),
            Bound::Included(Loc {
                path: path.clone(),
                byte_offset: usize::MAX,
            }),
        )
    }

    fn validate_file(path: &VaultPath, rows: &[Row]) -> Result<(), IndexError> {
        let mut seen = BTreeSet::new();
        for row in rows {
            if row.loc.path != *path {
                return Err(IndexError::WrongPath {
                    file: path.clone(),
                    task: row.loc.path.clone(),
                });
            }
            if !seen.insert(row.loc.byte_offset) {
                return Err(IndexError::DuplicateLoc(row.loc.clone()));
            }
        }
        Ok(())
    }

    pub fn apply_file(&mut self, path: &VaultPath, rows: Vec<Row>) -> Result<(), IndexError> {
        AgendaIndex::validate_file(path, &rows)?;
        let new: BTreeMap<Loc, Row> = rows.into_iter().map(|r| (r.loc.clone(), r)).collect();
        let gone: Vec<Loc> = self
            .rows
            .range(AgendaIndex::file_range(path))
            .filter(|(loc, row)| new.get(*loc) != Some(*row))
            .map(|(loc, _)| loc.clone())
            .collect();
        for loc in &gone {
            self.remove(loc);
        }
        for (loc, row) in new {
            if !self.rows.contains_key(&loc) {
                self.add(row);
            }
        }
        self.pending.retain(|p| p.row.loc.path != *path);
        Ok(())
    }

    pub fn set_today(&mut self, new: Date) {
        let (lo, hi) = if new < self.today {
            (new, self.today)
        } else {
            (self.today, new)
        };
        let due_hit = |row: &Row| row.dates.due.is_some_and(|due| lo <= due && due <= hi);
        let placed = (Bound::Excluded(lo), Bound::Included(hi));
        let mut movers: Vec<Loc> = self
            .due_aux
            .range(lo..=hi)
            .flat_map(|(_, locs)| locs.iter().cloned())
            .collect();
        let by_placement = self
            .today_sets
            .iter()
            .flat_map(|set| set.range(placed).flat_map(|(_, locs)| locs.iter()))
            .chain(
                self.upcoming
                    .range(placed)
                    .flat_map(|(_, locs)| locs.iter().map(|(_, loc)| loc)),
            )
            .filter(|loc| !due_hit(self.indexed(loc)))
            .cloned();
        movers.extend(by_placement.collect::<Vec<_>>());
        let rows: Vec<Row> = movers.iter().map(|loc| self.indexed(loc).clone()).collect();
        for row in &rows {
            self.unplace(row);
        }
        self.today = new;
        for row in &rows {
            self.place(row);
        }
    }

    fn replace_row(&mut self, loc: &Loc, new: Row) {
        self.remove(loc);
        self.add(new);
    }

    pub fn act(&mut self, loc: &Loc, action: Action) -> Result<WriteTicket, Refusal> {
        let row = self.rows.get(loc).ok_or(Refusal::NotOnAgenda)?;
        if row.state != TaskState::Open {
            return Err(Refusal::NotOnAgenda);
        }
        let next = apply_action(row, action, self.today)?;
        let prior = self
            .pending
            .iter()
            .find(|p| p.row.loc == *loc)
            .map_or_else(|| row.clone(), |p| p.prior.clone());
        self.replace_row(loc, next.clone());
        let id = self.next_id;
        self.next_id += 1;
        self.pending.push(Pending {
            id,
            prior,
            row: next,
        });
        Ok(WriteTicket { id })
    }

    pub fn fail(&mut self, ticket: WriteTicket) {
        let Some(position) = self.pending.iter().position(|p| p.id == ticket.id) else {
            return;
        };
        let failed = self.pending.remove(position);
        let loc = failed.row.loc.clone();
        let target = self
            .pending
            .iter()
            .rev()
            .find(|p| p.row.loc == loc)
            .map_or(failed.prior, |p| p.row.clone());
        self.replace_row(&loc, target);
    }

    pub fn succeed(
        &mut self,
        ticket: WriteTicket,
        path: &VaultPath,
        rows: Vec<Row>,
    ) -> Result<(), IndexError> {
        self.fail(ticket);
        self.apply_file(path, rows)
    }
}
