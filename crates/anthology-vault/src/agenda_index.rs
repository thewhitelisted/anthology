use std::collections::{BTreeMap, BTreeSet};
use std::ops::Bound;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use jiff::civil::Date;
use thiserror::Error;

use crate::agenda::{PathOrder, Priority, SectionKind, TaskState, priority_rank, section_kind};
use crate::dates::RepeatRule;
use crate::repeat::{AdvanceError, TaskDates, advance, in_canonical_range};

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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TaskDate(Date);

impl TaskDate {
    pub fn new(date: Date) -> Result<TaskDate, IndexError> {
        if in_canonical_range(date) {
            Ok(TaskDate(date))
        } else {
            Err(IndexError::DateOutOfRange(date))
        }
    }

    pub fn get(self) -> Date {
        self.0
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
    pub text: String,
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
    Defer(TaskDate),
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
    #[error("{0} is before 0000-01-01")]
    DateOutOfRange(Date),
    #[error("the task at {offset} in {path} has a date before 0000-01-01", path = .0.path.path().display(), offset = .0.byte_offset)]
    RowDateOutOfRange(Loc),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edit {
    pub start: usize,
    pub old_len: usize,
    pub new_len: usize,
}

impl Edit {
    pub fn remap(&self, offset: usize) -> Option<usize> {
        if offset < self.start || (offset == self.start && (self.old_len == 0 || self.new_len > 0))
        {
            Some(offset)
        } else if offset - self.start < self.old_len {
            None
        } else {
            (offset - self.old_len).checked_add(self.new_len)
        }
    }
}

pub(crate) fn apply_action(row: &Row, action: Action, today: TaskDate) -> Result<Row, Refusal> {
    let mut next = row.clone();
    match action {
        Action::Done => match row.repeat {
            None => next.state = TaskState::Done,
            Some(rule) => match advance(row.dates, rule, today.get()) {
                Ok(dates) => next.dates = dates,
                Err(AdvanceError::OutOfRange) => return Err(Refusal::RepeatPastMax),
            },
        },
        Action::Defer(date) => next.dates.sched = Some(date.get()),
        Action::DeferOneDay => {
            let base = row
                .dates
                .sched
                .map_or(today.get(), |sched| sched.max(today.get()));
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
    path: VaultPath,
}

impl WriteTicket {
    pub fn id(&self) -> u64 {
        self.id
    }

    pub fn path(&self) -> &VaultPath {
        &self.path
    }
}

#[derive(Debug, Error)]
#[error("the reparse was rejected: {error}")]
pub struct Rejected {
    pub ticket: WriteTicket,
    pub error: IndexError,
}

#[derive(Debug, Clone)]
struct PendingAction {
    id: u64,
    loc: Loc,
    action: Action,
    today: TaskDate,
    text: String,
}

fn replay_one(pending: &PendingAction, row: Row) -> Row {
    if row.state != TaskState::Open {
        return row;
    }
    apply_action(&row, pending.action, pending.today).unwrap_or(row)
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
    today: TaskDate,
    rows: BTreeMap<Loc, Row>,
    overdue: BTreeMap<Date, BTreeSet<(u8, Loc)>>,
    today_sets: [BTreeMap<Date, BTreeSet<Loc>>; 4],
    upcoming: BTreeMap<Date, BTreeSet<(u8, Loc)>>,
    inbox: BTreeSet<(u8, Loc)>,
    counts: [usize; 4],
    flagged: [usize; 4],
    due_aux: BTreeMap<Date, BTreeSet<Loc>>,
    pending: Vec<PendingAction>,
    base: BTreeMap<Loc, Row>,
    next_id: u64,
}

impl AgendaIndex {
    pub fn new(today: TaskDate) -> AgendaIndex {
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
            base: BTreeMap::new(),
            next_id: 0,
        }
    }

    pub fn build(
        rows: impl IntoIterator<Item = Row>,
        today: TaskDate,
    ) -> Result<AgendaIndex, IndexError> {
        let mut index = AgendaIndex::new(today);
        for row in rows {
            AgendaIndex::validate_dates(&row)?;
            if index.rows.contains_key(&row.loc) {
                return Err(IndexError::DuplicateLoc(row.loc));
            }
            index.add(row);
        }
        Ok(index)
    }

    pub fn today(&self) -> Date {
        self.today.get()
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
        let Some(kind) = section_kind(row.state, &row.dates, self.today.get()) else {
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
        let Some(kind) = section_kind(row.state, &row.dates, self.today.get()) else {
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

    fn validate_dates(row: &Row) -> Result<(), IndexError> {
        if [row.dates.sched, row.dates.due]
            .into_iter()
            .flatten()
            .all(in_canonical_range)
        {
            Ok(())
        } else {
            Err(IndexError::RowDateOutOfRange(row.loc.clone()))
        }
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
            AgendaIndex::validate_dates(row)?;
        }
        Ok(())
    }

    fn apply_rows(&mut self, path: &VaultPath, rows: Vec<Row>) {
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
    }

    fn drop_base(&mut self, path: &VaultPath) {
        let stale: Vec<Loc> = self
            .base
            .range(AgendaIndex::file_range(path))
            .map(|(loc, _)| loc.clone())
            .collect();
        for loc in stale {
            self.base.remove(&loc);
        }
    }

    pub fn apply_file(&mut self, path: &VaultPath, rows: Vec<Row>) -> Result<(), IndexError> {
        AgendaIndex::validate_file(path, &rows)?;
        self.pending.retain(|p| p.loc.path != *path);
        self.drop_base(path);
        self.apply_rows(path, rows);
        Ok(())
    }

    pub fn set_today(&mut self, new: TaskDate) {
        let old = self.today.get();
        let new_date = new.get();
        let (lo, hi) = if new_date < old {
            (new_date, old)
        } else {
            (old, new_date)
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

    fn replay(&self, loc: &Loc, base: Row) -> Row {
        self.pending
            .iter()
            .filter(|p| p.loc == *loc)
            .fold(base, |row, p| replay_one(p, row))
    }

    fn reshow(&mut self, loc: &Loc) {
        let base = self
            .base
            .get(loc)
            .expect("a location with pending writes keeps its file row")
            .clone();
        if !self.pending.iter().any(|p| p.loc == *loc) {
            self.base.remove(loc);
        }
        let shown = self.replay(loc, base);
        self.replace_row(loc, shown);
    }

    pub fn act(&mut self, loc: &Loc, action: Action) -> Result<WriteTicket, Refusal> {
        let row = self.rows.get(loc).ok_or(Refusal::NotOnAgenda)?;
        if row.state != TaskState::Open {
            return Err(Refusal::NotOnAgenda);
        }
        let next = apply_action(row, action, self.today)?;
        if !self.base.contains_key(loc) {
            self.base.insert(loc.clone(), row.clone());
        }
        let text = next.text.clone();
        self.replace_row(loc, next);
        let id = self.next_id;
        self.next_id += 1;
        self.pending.push(PendingAction {
            id,
            loc: loc.clone(),
            action,
            today: self.today,
            text,
        });
        Ok(WriteTicket {
            id,
            path: loc.path.clone(),
        })
    }

    pub fn fail(&mut self, ticket: WriteTicket) {
        let Some(failed) = self.pending.iter().find(|p| p.id == ticket.id) else {
            return;
        };
        let loc = failed.loc.clone();
        self.pending
            .retain(|q| !(q.loc == loc && q.id >= ticket.id));
        self.reshow(&loc);
    }

    pub fn succeed(
        &mut self,
        ticket: WriteTicket,
        path: &VaultPath,
        rows: Vec<Row>,
        edit: Edit,
    ) -> Result<(), Rejected> {
        if ticket.path != *path {
            let error = IndexError::WrongPath {
                file: path.clone(),
                task: ticket.path.clone(),
            };
            return Err(Rejected { ticket, error });
        }
        if let Err(error) = AgendaIndex::validate_file(path, &rows) {
            return Err(Rejected { ticket, error });
        }
        if let Some(done) = self.pending.iter().find(|p| p.id == ticket.id) {
            let loc = done.loc.clone();
            self.pending.retain(|q| q.id != ticket.id);
            self.reshow(&loc);
        }
        self.apply_own(path, rows, edit);
        Ok(())
    }

    fn apply_own(&mut self, path: &VaultPath, rows: Vec<Row>, edit: Edit) {
        let texts: BTreeMap<usize, &str> = rows
            .iter()
            .map(|r| (r.loc.byte_offset, r.text.as_str()))
            .collect();
        self.pending.retain_mut(|p| {
            if p.loc.path != *path {
                return true;
            }
            match edit.remap(p.loc.byte_offset) {
                Some(offset) if texts.get(&offset).copied() == Some(p.text.as_str()) => {
                    p.loc.byte_offset = offset;
                    true
                }
                _ => false,
            }
        });
        self.drop_base(path);
        let mut shown = Vec::with_capacity(rows.len());
        for row in rows {
            let loc = row.loc.clone();
            if self.pending.iter().any(|p| p.loc == loc) {
                self.base.insert(loc.clone(), row.clone());
                shown.push(self.replay(&loc, row));
            } else {
                shown.push(row);
            }
        }
        self.apply_rows(path, shown);
    }
}
