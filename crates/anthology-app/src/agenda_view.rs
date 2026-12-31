use std::collections::{HashMap, HashSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use anthology_parse::{Inline, parse};
use anthology_vault::agenda::{Priority, SectionKind, TaskState};
use anthology_vault::agenda_index::{AgendaIndex, Loc, Row, TaskDate, VaultPath};
use anthology_vault::dates::RepeatRule;
use anthology_vault::db::IndexedTask;
use anthology_vault::disk_guard::DiskHash;
use anthology_vault::repeat::TaskDates;
use anthology_vault::vault_index::VaultIndex;
use jiff::civil::Date;

use crate::pill::date_label;
use crate::vault::VaultSource;

pub const SECTION_ORDER: [SectionKind; 4] = [
    SectionKind::Overdue,
    SectionKind::Today,
    SectionKind::Upcoming,
    SectionKind::Inbox,
];

pub fn section_title(kind: SectionKind) -> &'static str {
    match kind {
        SectionKind::Overdue => "Overdue",
        SectionKind::Today => "Today",
        SectionKind::Upcoming => "Upcoming",
        SectionKind::Inbox => "Inbox",
    }
}

fn section_slot(kind: SectionKind) -> usize {
    match kind {
        SectionKind::Overdue => 0,
        SectionKind::Today => 1,
        SectionKind::Upcoming => 2,
        SectionKind::Inbox => 3,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AgendaTaskItem {
    pub section: SectionKind,
    pub rel_path: PathBuf,
    pub note_name: String,
    pub byte_offset: usize,
    pub state: TaskState,
    pub priority: Option<Priority>,
    pub title: String,
    pub inline_tags: Vec<String>,
    pub dates: TaskDates,
    pub repeat: Option<RepeatRule>,
    pub scheduled_days_ago: Option<u32>,
    pub when_label: Option<String>,
    pub due_badge: Option<String>,
    pub flagged: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgendaNavItem {
    Section {
        kind: SectionKind,
        count: usize,
        flagged: usize,
        collapsed: bool,
    },
    Task(AgendaTaskItem),
}

pub fn split_title_and_inline_tags(raw: &str) -> (String, Vec<String>) {
    let document = parse(raw);
    let mut tag_spans = Vec::new();
    let mut tags = Vec::new();
    for block in document.blocks() {
        for node in block.nodes() {
            for inline in &node.inlines {
                if let Inline::Tag { span, .. } = inline
                    && let Some(slice) = span.slice(raw)
                {
                    tag_spans.push(*span);
                    tags.push(slice.to_owned());
                }
            }
        }
    }
    if tag_spans.is_empty() {
        return (raw.to_owned(), Vec::new());
    }
    tag_spans.sort_by_key(|span| (span.start, span.end));
    let mut title = String::new();
    let mut cursor = 0usize;
    for span in tag_spans {
        if span.start >= cursor && span.end <= raw.len() {
            title.push_str(&raw[cursor..span.start]);
            title.push(' ');
            cursor = span.end;
        }
    }
    if cursor < raw.len() {
        title.push_str(&raw[cursor..]);
    }
    let clean = title.split_whitespace().collect::<Vec<_>>().join(" ");
    (clean, tags)
}

fn days_between(from: Date, to: Date) -> i64 {
    i64::from(
        from.until(to)
            .expect("the day difference of two civil dates always fits a jiff Span")
            .get_days(),
    )
}

fn note_display_name(path: &Path) -> String {
    match path.file_name() {
        Some(name) => {
            let name = name.to_string_lossy();
            name.strip_suffix(".md").unwrap_or(&name).to_owned()
        }
        None => path.to_string_lossy().into_owned(),
    }
}

fn format_task_item(
    row: &Row,
    section: SectionKind,
    today: Date,
    parsed_tasks: &HashMap<PathBuf, HashMap<usize, (String, Vec<String>)>>,
) -> AgendaTaskItem {
    let rel_path = row.loc.path.path().to_path_buf();
    let (title, inline_tags) = parsed_tasks
        .get(&rel_path)
        .and_then(|file_map| file_map.get(&row.loc.byte_offset))
        .cloned()
        .unwrap_or_else(|| split_title_and_inline_tags(&row.text));
    let note_name = note_display_name(&rel_path);
    let placement = row.dates.placement();

    let scheduled_days_ago = match section {
        SectionKind::Today => placement.filter(|&p| p < today).and_then(|p| {
            let days = days_between(p, today);
            u32::try_from(days).ok().filter(|&d| d > 0)
        }),
        _ => None,
    };

    let (when_label, due_badge) = match section {
        SectionKind::Overdue => {
            let label = row.dates.due.map(|due| {
                let days = days_between(due, today);
                format!("Due {} \u{00B7} {}d", date_label(due, today), days)
            });
            (label, None)
        }
        SectionKind::Today => {
            let roll = scheduled_days_ago.map(|days| format!("Scheduled {days}d ago"));
            let due = row.dates.due.and_then(|due| {
                if due > today {
                    Some(format!("Due {}", date_label(due, today)))
                } else if roll.is_none() && due == today {
                    Some("Due Today".to_owned())
                } else {
                    None
                }
            });
            (roll, due)
        }
        SectionKind::Upcoming => {
            let placed = placement.map(|p| date_label(p, today));
            let due = match (row.dates.sched, row.dates.due) {
                (Some(sched), Some(due)) if due > sched => {
                    Some(format!("Due {}", date_label(due, today)))
                }
                _ => None,
            };
            (placed, due)
        }
        SectionKind::Inbox => (None, None),
    };

    AgendaTaskItem {
        section,
        rel_path,
        note_name,
        byte_offset: row.loc.byte_offset,
        state: row.state,
        priority: row.priority,
        title,
        inline_tags,
        dates: row.dates,
        repeat: row.repeat,
        scheduled_days_ago,
        when_label,
        due_badge,
        flagged: row.flagged(),
    }
}

fn row_from_indexed(task: IndexedTask) -> Row {
    Row {
        loc: Loc {
            path: VaultPath::new(PathBuf::from(task.path)),
            byte_offset: task.byte_offset,
        },
        state: task.status,
        priority: task.priority,
        dates: task.dates,
        repeat: task.repeat,
        invalid_tokens: u32::from(task.flagged),
        repeat_past_max: false,
        text: task.text,
    }
}

#[derive(Clone)]
pub struct AgendaState {
    vault_index: Arc<Mutex<VaultIndex>>,
    index: AgendaIndex,
    parsed_tasks: HashMap<PathBuf, HashMap<usize, (String, Vec<String>)>>,
    open_task_files: HashSet<PathBuf>,
    collapsed: [bool; 4],
    selected: usize,
}

impl fmt::Debug for AgendaState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AgendaState")
            .field("selected", &self.selected)
            .field("collapsed", &self.collapsed)
            .finish()
    }
}

impl AgendaState {
    pub fn from_shared(vault_index: Arc<Mutex<VaultIndex>>, today: Date) -> Self {
        let task_date = TaskDate::new(today).expect("today is within canonical civil date range");
        let mut state = Self {
            vault_index,
            index: AgendaIndex::new(task_date),
            parsed_tasks: HashMap::new(),
            open_task_files: HashSet::new(),
            collapsed: [false, false, false, true],
            selected: 0,
        };
        state.reload_from_shared();
        state.select_first_task_or_header();
        state
    }

    pub fn empty(today: Date) -> Self {
        let vault_index = VaultIndex::open_in_memory().expect("in-memory vault index");
        let task_date = TaskDate::new(today).expect("today is within canonical civil date range");
        Self {
            vault_index: Arc::new(Mutex::new(vault_index)),
            index: AgendaIndex::new(task_date),
            parsed_tasks: HashMap::new(),
            open_task_files: HashSet::new(),
            collapsed: [false, false, false, true],
            selected: 0,
        }
    }

    pub fn build_for_vault(vault: &dyn VaultSource, today: Date) -> Self {
        let Ok(mut vault_index) = VaultIndex::open_in_memory() else {
            return Self::empty(today);
        };
        if vault_index.sync_vault_root(vault.root()).is_err() {
            return Self::empty(today);
        }
        Self::from_shared(Arc::new(Mutex::new(vault_index)), today)
    }

    pub fn reload_from_shared(&mut self) {
        let today = self.index.today();
        let task_date = TaskDate::new(today).expect("today is within canonical civil date range");
        self.index = AgendaIndex::new(task_date);
        self.parsed_tasks.clear();
        self.open_task_files.clear();
        let tasks = self
            .vault_index
            .lock()
            .ok()
            .and_then(|guard| guard.load_open_tasks().ok())
            .unwrap_or_default();
        let mut by_file: HashMap<PathBuf, Vec<Row>> = HashMap::new();
        for task in tasks {
            let rel = PathBuf::from(&task.path);
            by_file.entry(rel).or_default().push(row_from_indexed(task));
        }
        for (rel, rows) in by_file {
            self.ingest_rows(&rel, rows);
        }
        self.clamp_selection();
    }

    pub fn sync_file_from_shared(&mut self, rel_path: &Path) {
        let rows = self
            .vault_index
            .lock()
            .ok()
            .and_then(|guard| guard.tasks_for_path(rel_path).ok())
            .unwrap_or_default()
            .into_iter()
            .map(row_from_indexed)
            .collect();
        self.ingest_rows(rel_path, rows);
        self.clamp_selection();
    }

    fn ingest_rows(&mut self, rel_path: &Path, rows: Vec<Row>) {
        let path_buf = rel_path.to_path_buf();
        let has_open = rows.iter().any(|row| row.state == TaskState::Open);
        if has_open {
            self.open_task_files.insert(path_buf.clone());
        } else {
            self.open_task_files.remove(&path_buf);
        }
        if rows.is_empty() {
            self.parsed_tasks.remove(&path_buf);
        } else {
            let mut file_parsed = HashMap::with_capacity(rows.len());
            for row in &rows {
                file_parsed.insert(row.loc.byte_offset, split_title_and_inline_tags(&row.text));
            }
            self.parsed_tasks.insert(path_buf, file_parsed);
        }
        let vault_path = VaultPath::new(rel_path);
        let _ = self.index.apply_file(&vault_path, rows);
    }

    pub fn indexed_bytes(&self, rel_path: &Path) -> Option<Vec<u8>> {
        self.vault_index
            .lock()
            .ok()?
            .file_bytes(rel_path)
            .ok()
            .flatten()
    }

    pub fn today(&self) -> Date {
        self.index.today()
    }

    pub fn set_today(&mut self, today: Date) {
        if let Ok(task_date) = TaskDate::new(today) {
            self.index.set_today(task_date);
            self.clamp_selection();
        }
    }

    pub fn refresh_file_from_bytes(&mut self, rel_path: &Path, bytes: Vec<u8>, _body: &str) {
        let disk_hash = DiskHash::of_bytes(&bytes);
        if let Ok(mut guard) = self.vault_index.lock() {
            let _ = guard.upsert_file_from_bytes(rel_path, &bytes, disk_hash);
        }
        self.sync_file_from_shared(rel_path);
    }

    pub fn refresh_file_from_text(&mut self, rel_path: &Path, body: &str) {
        if let Ok(mut guard) = self.vault_index.lock() {
            let _ = guard.upsert_file_text(rel_path, body);
        }
        self.sync_file_from_shared(rel_path);
    }

    pub fn remove_file(&mut self, rel_path: &Path) {
        if let Ok(mut guard) = self.vault_index.lock() {
            let _ = guard.remove_file(rel_path);
        }
        self.ingest_rows(rel_path, Vec::new());
        self.clamp_selection();
    }

    pub fn refresh_file_from_disk(&mut self, vault_root: &Path, rel_path: &Path) {
        let full_path = vault_root.join(rel_path);
        if let Ok(mut guard) = self.vault_index.lock() {
            let _ = guard.upsert_file_from_disk(rel_path, &full_path);
        }
        self.sync_file_from_shared(rel_path);
    }

    pub fn count(&self, kind: SectionKind) -> usize {
        self.index.count(kind)
    }

    pub fn flagged(&self, kind: SectionKind) -> usize {
        self.index.flagged(kind)
    }

    pub fn total_open_tasks(&self) -> usize {
        SECTION_ORDER
            .iter()
            .map(|&kind| self.index.count(kind))
            .sum()
    }

    pub fn open_task_note_count(&self) -> usize {
        self.open_task_files.len()
    }

    pub fn is_section_collapsed(&self, kind: SectionKind) -> bool {
        self.collapsed[section_slot(kind)]
    }

    pub fn set_section_collapsed(&mut self, kind: SectionKind, collapsed: bool) {
        self.collapsed[section_slot(kind)] = collapsed;
        self.clamp_selection();
    }

    pub fn toggle_section(&mut self, kind: SectionKind) {
        let slot = section_slot(kind);
        self.collapsed[slot] = !self.collapsed[slot];
        self.clamp_selection();
    }

    pub fn section_items(&self, kind: SectionKind) -> Vec<AgendaTaskItem> {
        let today = self.index.today();
        match kind {
            SectionKind::Overdue => self
                .index
                .overdue()
                .map(|row| format_task_item(row, kind, today, &self.parsed_tasks))
                .collect(),
            SectionKind::Today => self
                .index
                .today_rows()
                .map(|row| format_task_item(row, kind, today, &self.parsed_tasks))
                .collect(),
            SectionKind::Upcoming => self
                .index
                .upcoming()
                .map(|row| format_task_item(row, kind, today, &self.parsed_tasks))
                .collect(),
            SectionKind::Inbox => self
                .index
                .inbox()
                .map(|row| format_task_item(row, kind, today, &self.parsed_tasks))
                .collect(),
        }
    }

    pub fn visible_count(&self) -> usize {
        let mut total = 0usize;
        for kind in SECTION_ORDER {
            let count = self.index.count(kind);
            if count == 0 {
                continue;
            }
            total += 1;
            if !self.is_section_collapsed(kind) {
                total += count;
            }
        }
        total
    }

    pub fn visible_items(&self) -> Vec<AgendaNavItem> {
        let mut items = Vec::with_capacity(self.visible_count());
        for kind in SECTION_ORDER {
            let count = self.index.count(kind);
            if count == 0 {
                continue;
            }
            let collapsed = self.is_section_collapsed(kind);
            items.push(AgendaNavItem::Section {
                kind,
                count,
                flagged: self.index.flagged(kind),
                collapsed,
            });
            if !collapsed {
                for task in self.section_items(kind) {
                    items.push(AgendaNavItem::Task(task));
                }
            }
        }
        items
    }

    pub fn selected_index(&self) -> usize {
        self.selected
    }

    pub fn selected_item(&self) -> Option<AgendaNavItem> {
        let mut remaining = self.selected;
        let today = self.index.today();
        for kind in SECTION_ORDER {
            let count = self.index.count(kind);
            if count == 0 {
                continue;
            }
            let collapsed = self.is_section_collapsed(kind);
            if remaining == 0 {
                return Some(AgendaNavItem::Section {
                    kind,
                    count,
                    flagged: self.index.flagged(kind),
                    collapsed,
                });
            }
            remaining -= 1;
            if !collapsed {
                if remaining < count {
                    let row = match kind {
                        SectionKind::Overdue => self.index.overdue().nth(remaining),
                        SectionKind::Today => self.index.today_rows().nth(remaining),
                        SectionKind::Upcoming => self.index.upcoming().nth(remaining),
                        SectionKind::Inbox => self.index.inbox().nth(remaining),
                    }?;
                    return Some(AgendaNavItem::Task(format_task_item(
                        row,
                        kind,
                        today,
                        &self.parsed_tasks,
                    )));
                }
                remaining -= count;
            }
        }
        None
    }

    pub fn selected_task(&self) -> Option<AgendaTaskItem> {
        match self.selected_item()? {
            AgendaNavItem::Task(task) => Some(task),
            AgendaNavItem::Section { .. } => None,
        }
    }

    pub fn select(&mut self, index: usize) -> bool {
        let len = self.visible_count();
        if index < len {
            self.selected = index;
            true
        } else {
            false
        }
    }

    pub fn select_first_task_or_header(&mut self) {
        let mut idx = 0usize;
        for kind in SECTION_ORDER {
            let count = self.index.count(kind);
            if count == 0 {
                continue;
            }
            let collapsed = self.is_section_collapsed(kind);
            idx += 1;
            if !collapsed {
                self.selected = idx;
                return;
            }
        }
        self.selected = 0;
    }

    pub fn move_up(&mut self) {
        let len = self.visible_count();
        if len == 0 {
            self.selected = 0;
            return;
        }
        self.selected = self.selected.saturating_sub(1);
    }

    pub fn move_down(&mut self) {
        let len = self.visible_count();
        if len == 0 {
            self.selected = 0;
            return;
        }
        if self.selected + 1 < len {
            self.selected += 1;
        }
    }

    pub fn select_first(&mut self) {
        self.selected = 0;
    }

    pub fn select_last(&mut self) {
        let len = self.visible_count();
        self.selected = len.saturating_sub(1);
    }

    pub fn collapse_selected(&mut self) -> bool {
        if let Some(AgendaNavItem::Section {
            kind,
            collapsed: false,
            ..
        }) = self.selected_item()
        {
            self.set_section_collapsed(kind, true);
            return true;
        }
        false
    }

    pub fn expand_selected(&mut self) -> bool {
        if let Some(AgendaNavItem::Section {
            kind,
            collapsed: true,
            ..
        }) = self.selected_item()
        {
            self.set_section_collapsed(kind, false);
            return true;
        }
        false
    }

    fn clamp_selection(&mut self) {
        let len = self.visible_count();
        if len == 0 {
            self.selected = 0;
        } else if self.selected >= len {
            self.selected = len - 1;
        }
    }
}
