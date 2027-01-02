use std::ops::Range;

use anthology_parse::{BlockKind, Document, Inline};
use anthology_text::Content;
use anthology_vault::dates::{MONTHS, RepeatRule, format_date, parse_date};
use anthology_vault::nldate::{NlError, NlOutcome, parse_nl_date};
use anthology_vault::tasks::task_line_tokens;
use jiff::civil::{Date, Weekday};

const FULL_MONTHS: [&str; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];

fn short_weekday(weekday: Weekday) -> &'static str {
    match weekday {
        Weekday::Monday => "Mon",
        Weekday::Tuesday => "Tue",
        Weekday::Wednesday => "Wed",
        Weekday::Thursday => "Thu",
        Weekday::Friday => "Fri",
        Weekday::Saturday => "Sat",
        Weekday::Sunday => "Sun",
    }
}

fn format_suggestion_label(date: Date) -> String {
    let month = MONTHS[usize::from(date.month().unsigned_abs()) - 1];
    format!("{} {month} {}", short_weekday(date.weekday()), date.day())
}

fn parse_year_month_hint(input: &str) -> Option<(i16, i8)> {
    let mut parts = input.trim().split('-');
    let year: i16 = parts.next()?.parse().ok()?;
    let month: i8 = parts.next()?.parse().ok()?;
    if (1900..=2999).contains(&year) && (1..=12).contains(&month) {
        Some((year, month))
    } else {
        None
    }
}

use crate::line_input::LineInput;
use crate::pill::PillFace;

pub const DATE_POPOVER_W: f32 = 296.0;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DatePopoverKind {
    Scheduled,
    Due,
    Repeat,
}

impl DatePopoverKind {
    pub fn cycle(self) -> Self {
        match self {
            Self::Scheduled => Self::Due,
            Self::Due => Self::Repeat,
            Self::Repeat => Self::Scheduled,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Scheduled => "Scheduled",
            Self::Due => "Due",
            Self::Repeat => "Repeat",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatePopoverTrigger {
    InlineAt { trigger_start: usize },
    ReplaceToken { range: Range<usize> },
    InsertAt { offset: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatePopoverPreview {
    Empty,
    Valid {
        header: String,
        canonical_token: String,
    },
    Invalid {
        message: String,
    },
    Refused {
        message: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatePopoverState {
    trigger: DatePopoverTrigger,
    kind: DatePopoverKind,
    input: LineInput,
    today: Date,
    existing_sched: Option<Date>,
    original_rule: Option<RepeatRule>,
    replaces_sched: bool,
    keeps_due: bool,
    picked_day: Option<PickedDay>,
    view_year: i16,
    view_month: i8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DateWrite {
    pub token: String,
    pub moved_sched: Option<Date>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PickedDay {
    query: String,
    date: Date,
}

struct Reading {
    kind: DatePopoverKind,
    outcome: Result<NlOutcome, NlError>,
}

impl DatePopoverState {
    pub fn for_inline_at(trigger_start: usize, today: Date, existing_sched: Option<Date>) -> Self {
        Self {
            trigger: DatePopoverTrigger::InlineAt { trigger_start },
            kind: DatePopoverKind::Scheduled,
            input: LineInput::default(),
            today,
            existing_sched,
            original_rule: None,
            replaces_sched: false,
            keeps_due: false,
            picked_day: None,
            view_year: today.year(),
            view_month: today.month(),
        }
    }

    pub fn for_token(
        range: Range<usize>,
        raw_token: &str,
        today: Date,
        existing_sched: Option<Date>,
    ) -> Self {
        let (kind, initial) = split_existing_token(raw_token);
        let (view_year, view_month) = parse_date(&initial)
            .ok()
            .map(|d| (d.year(), d.month()))
            .or_else(|| parse_year_month_hint(&initial))
            .unwrap_or((today.year(), today.month()));
        Self {
            trigger: DatePopoverTrigger::ReplaceToken { range },
            kind,
            original_rule: repeat_rule_of(&initial, today),
            replaces_sched: kind == DatePopoverKind::Scheduled
                && existing_sched.is_some()
                && parse_date(&initial).ok() == existing_sched,
            keeps_due: false,
            picked_day: None,
            input: LineInput::new(initial),
            today,
            existing_sched,
            view_year,
            view_month,
        }
    }

    pub fn for_insert(offset: usize, today: Date, existing_sched: Option<Date>) -> Self {
        Self {
            trigger: DatePopoverTrigger::InsertAt { offset },
            kind: DatePopoverKind::Scheduled,
            input: LineInput::default(),
            today,
            existing_sched,
            original_rule: None,
            replaces_sched: false,
            keeps_due: false,
            picked_day: None,
            view_year: today.year(),
            view_month: today.month(),
        }
    }

    pub fn keeping_due(mut self) -> Self {
        self.keeps_due = true;
        self
    }

    pub fn trigger(&self) -> &DatePopoverTrigger {
        &self.trigger
    }

    pub(crate) fn removes_token(&self) -> bool {
        matches!(self.trigger, DatePopoverTrigger::ReplaceToken { .. })
            && self.input.text().is_empty()
    }

    pub fn is_inline(&self) -> bool {
        matches!(self.trigger, DatePopoverTrigger::InlineAt { .. })
    }

    pub fn kind(&self) -> DatePopoverKind {
        self.kind
    }

    pub fn set_kind(&mut self, kind: DatePopoverKind) {
        self.kind = kind;
    }

    pub fn query(&self) -> &str {
        self.input.text()
    }

    pub fn input(&self) -> &LineInput {
        &self.input
    }

    pub fn input_mut(&mut self) -> &mut LineInput {
        &mut self.input
    }

    pub fn today(&self) -> Date {
        self.today
    }

    pub fn set_query(&mut self, query: impl Into<String>) {
        self.input.set_text(query);
        self.sync_calendar_to_query();
    }

    pub fn push_str(&mut self, text: &str) {
        let _ = self.input.insert_str(text);
        self.sync_calendar_to_query();
    }

    pub fn pop_char(&mut self) -> bool {
        if self.input.backspace() {
            self.sync_calendar_to_query();
            true
        } else {
            false
        }
    }

    pub fn cycle_kind(&mut self) {
        self.kind = self.kind.cycle();
    }

    pub fn prev_month(&mut self) {
        if self.view_month <= 1 {
            self.view_year = self.view_year.saturating_sub(1);
            self.view_month = 12;
        } else {
            self.view_month -= 1;
        }
    }

    pub fn next_month(&mut self) {
        if self.view_month >= 12 {
            self.view_year = self.view_year.saturating_add(1);
            self.view_month = 1;
        } else {
            self.view_month += 1;
        }
    }

    pub fn calendar_month(&self) -> (i16, i8) {
        (self.view_year, self.view_month)
    }

    pub fn calendar_month_label(&self) -> String {
        let month_idx = usize::from(self.view_month.unsigned_abs()).saturating_sub(1);
        let month_name = FULL_MONTHS.get(month_idx).copied().unwrap_or("January");
        format!("{month_name} {}", self.view_year)
    }

    pub fn calendar_cells(&self) -> Vec<Option<Date>> {
        let Ok(first) = Date::new(self.view_year, self.view_month, 1) else {
            return Vec::new();
        };
        let leading = usize::from(first.weekday().to_monday_zero_offset().unsigned_abs());
        let days = first.days_in_month();
        let mut cells = vec![None; leading];
        for day in 1..=days {
            if let Ok(date) = Date::new(self.view_year, self.view_month, day) {
                cells.push(Some(date));
            }
        }
        while !cells.len().is_multiple_of(7) {
            cells.push(None);
        }
        cells
    }

    pub fn selected_date(&self) -> Option<Date> {
        let reading = self.reading()?;
        match reading.outcome.ok()? {
            NlOutcome::Date(date) => Some(date),
            NlOutcome::Repeat {
                rule,
                sched,
                on_weekday,
            } => self
                .sched_to_write(rule, sched, on_weekday)
                .or(self.existing_sched),
        }
    }

    pub fn select_date(&mut self, date: Date) {
        self.view_year = date.year();
        self.view_month = date.month();
        if matches!(
            self.reading().map(|reading| reading.outcome),
            Some(Ok(NlOutcome::Repeat { .. }))
        ) {
            self.picked_day = Some(PickedDay {
                query: self.input.text().to_owned(),
                date,
            });
            return;
        }
        if self.effective_kind() == DatePopoverKind::Repeat {
            self.kind = DatePopoverKind::Scheduled;
        }
        self.input.set_text(format_date(date));
    }

    pub fn suggestions(&self) -> Vec<(String, Date)> {
        if self.effective_kind() == DatePopoverKind::Repeat
            || !matches!(self.preview(), DatePopoverPreview::Invalid { .. })
        {
            return Vec::new();
        }
        let mut candidates = Vec::new();
        let (_, rest) = strip_kind_prefix(self.input.text());
        if let Some((year, month)) = parse_year_month_hint(rest)
            && let Ok(first) = Date::new(year, month, 1)
        {
            let max_day = first.days_in_month();
            if let Ok(last) = Date::new(year, month, max_day) {
                candidates.push(last);
            }
            let (next_year, next_month) = if month == 12 {
                (year.saturating_add(1), 1)
            } else {
                (year, month + 1)
            };
            if let Ok(mut next_first) = Date::new(next_year, next_month, 1) {
                if matches!(next_first.weekday(), Weekday::Saturday | Weekday::Sunday)
                    && let Ok(mon) = next_first.tomorrow()
                {
                    next_first = if mon.weekday() == Weekday::Sunday {
                        mon.tomorrow().unwrap_or(mon)
                    } else {
                        mon
                    };
                }
                candidates.push(next_first);
            }
        }
        candidates.push(self.today);
        if let Ok(tomorrow) = self.today.tomorrow() {
            candidates.push(tomorrow);
        }
        let mut out = Vec::new();
        for date in candidates {
            if !out.iter().any(|(_, existing)| *existing == date) {
                out.push((format_suggestion_label(date), date));
                if out.len() >= 3 {
                    break;
                }
            }
        }
        out
    }

    pub fn sync_calendar_to_query(&mut self) {
        if let Some(date) = self.selected_date() {
            self.view_year = date.year();
            self.view_month = date.month();
        } else if let Some((year, month)) =
            parse_year_month_hint(strip_kind_prefix(self.input.text()).1)
        {
            self.view_year = year;
            self.view_month = month;
        }
    }

    pub fn effective_kind(&self) -> DatePopoverKind {
        let (override_kind, rest) = strip_kind_prefix(self.input.text());
        if let Some(kind) = override_kind {
            return kind;
        }
        if names_repeat(rest) {
            return DatePopoverKind::Repeat;
        }
        self.kind
    }

    fn sched_to_write(
        &self,
        rule: RepeatRule,
        proposed: Option<Date>,
        on_weekday: bool,
    ) -> Option<Date> {
        if let Some(picked) = &self.picked_day
            && picked.query == self.input.text()
        {
            return Some(picked.date);
        }
        if on_weekday {
            return proposed;
        }
        if self.replaces_sched {
            return self.existing_sched;
        }
        if self.existing_sched.is_some() || self.original_rule == Some(rule) {
            return None;
        }
        proposed
    }

    fn reading(&self) -> Option<Reading> {
        let trimmed = self.input.text().trim();
        if trimmed.is_empty() {
            return None;
        }
        let (_, rest) = strip_kind_prefix(trimmed);
        let kind = self.effective_kind();
        let phrase = if kind == DatePopoverKind::Repeat && !names_repeat(rest) {
            format!("every {rest}")
        } else {
            rest.to_owned()
        };
        let outcome = parse_nl_date(&phrase, self.today, self.existing_sched);
        Some(Reading { kind, outcome })
    }

    pub fn preview(&self) -> DatePopoverPreview {
        let Some(reading) = self.reading() else {
            return DatePopoverPreview::Empty;
        };
        match reading.outcome {
            Ok(NlOutcome::Date(_)) if self.keeps_due && reading.kind == DatePopoverKind::Due => {
                DatePopoverPreview::Refused {
                    message: "Defer can't change a due date".to_owned(),
                }
            }
            Ok(NlOutcome::Date(date)) => {
                let iso = format_date(date);
                DatePopoverPreview::Valid {
                    header: format_human_date(date, self.today),
                    canonical_token: match reading.kind {
                        DatePopoverKind::Due => format!("@due({iso})"),
                        DatePopoverKind::Scheduled | DatePopoverKind::Repeat => {
                            format!("@sched({iso})")
                        }
                    },
                }
            }
            Ok(NlOutcome::Repeat {
                rule,
                sched,
                on_weekday,
            }) => {
                let written = self.sched_to_write(rule, sched, on_weekday);
                DatePopoverPreview::Valid {
                    header: match written.or(self.existing_sched) {
                        Some(date) => {
                            format!("{rule} \u{00B7} {}", format_human_date(date, self.today))
                        }
                        None => rule.to_string(),
                    },
                    canonical_token: match written {
                        Some(date) => format!("{rule} @sched({})", format_date(date)),
                        None => rule.to_string(),
                    },
                }
            }
            Err(err) => DatePopoverPreview::Invalid {
                message: err.to_string(),
            },
        }
    }

    pub fn write(&self) -> Option<DateWrite> {
        let reading = self.reading()?;
        if let Ok(NlOutcome::Repeat {
            rule,
            sched,
            on_weekday,
        }) = reading.outcome
            && self.existing_sched.is_some()
            && !self.replaces_sched
        {
            return Some(DateWrite {
                token: rule.to_string(),
                moved_sched: self.sched_to_write(rule, sched, on_weekday),
            });
        }
        self.canonical_token().map(|token| DateWrite {
            token,
            moved_sched: None,
        })
    }

    pub(crate) fn sched_written(&self) -> Option<Date> {
        let reading = self.reading()?;
        match reading.outcome {
            Ok(NlOutcome::Date(date)) if reading.kind != DatePopoverKind::Due => Some(date),
            _ => None,
        }
    }

    pub fn canonical_token(&self) -> Option<String> {
        match self.preview() {
            DatePopoverPreview::Valid {
                canonical_token, ..
            } => Some(canonical_token),
            _ => None,
        }
    }
}

fn split_existing_token(raw: &str) -> (DatePopoverKind, String) {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed
        .strip_prefix("@due(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return (DatePopoverKind::Due, inner.to_owned());
    }
    if let Some(inner) = trimmed
        .strip_prefix("@sched(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return (DatePopoverKind::Scheduled, inner.to_owned());
    }
    if let Some(inner) = trimmed
        .strip_prefix("@every(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return (DatePopoverKind::Repeat, format!("every {inner}"));
    }
    if let Some(inner) = trimmed
        .strip_prefix("@after(")
        .and_then(|s| s.strip_suffix(')'))
    {
        return (DatePopoverKind::Repeat, format!("after {inner}"));
    }
    (DatePopoverKind::Scheduled, String::new())
}

fn repeat_rule_of(phrase: &str, today: Date) -> Option<RepeatRule> {
    match parse_nl_date(phrase, today, None) {
        Ok(NlOutcome::Repeat { rule, .. }) => Some(rule),
        _ => None,
    }
}

fn names_repeat(input: &str) -> bool {
    input.split_whitespace().next().is_some_and(|word| {
        ["every", "after"]
            .iter()
            .any(|w| word.eq_ignore_ascii_case(w))
    })
}

fn strip_kind_prefix(input: &str) -> (Option<DatePopoverKind>, &str) {
    let trimmed = input.trim();
    let lower = trimmed.to_ascii_lowercase();
    if lower.starts_with("due ") {
        return (Some(DatePopoverKind::Due), trimmed[4..].trim_start());
    }
    if lower.starts_with("sched ") {
        return (Some(DatePopoverKind::Scheduled), trimmed[6..].trim_start());
    }
    if lower.starts_with("scheduled ") {
        return (Some(DatePopoverKind::Scheduled), trimmed[10..].trim_start());
    }
    (None, trimmed)
}

pub(crate) fn sched_token(date: Date) -> String {
    format!("@sched({})", format_date(date))
}

fn format_human_date(date: Date, today: Date) -> String {
    let month = MONTHS[usize::from(date.month().unsigned_abs()) - 1];
    if date.year() == today.year() {
        format!("{month} {}", date.day())
    } else {
        format!("{month} {}, {}", date.day(), date.year())
    }
}

pub fn is_task_line_at(content: &Content, doc: &Document, offset: usize) -> bool {
    let Ok((line_idx, _)) = content.line_column(offset) else {
        return false;
    };
    let Ok(line_range) = content.line_content_range(line_idx) else {
        return false;
    };
    for block in doc.blocks() {
        let span = block.span();
        if line_range.start < span.start || line_range.start >= span.end {
            continue;
        }
        if matches!(
            block.kind(),
            BlockKind::FencedCode { .. }
                | BlockKind::DisplayMath { .. }
                | BlockKind::Frontmatter(_)
                | BlockKind::Html
        ) {
            return false;
        }
        for node in block.nodes() {
            if let BlockKind::ListItem(item) = &node.kind
                && item.task.is_some()
                && line_range.start >= node.span.start
                && line_range.start < node.span.end
            {
                let item_line = content.line_column(node.span.start).map(|(l, _)| l).ok();
                if item_line == Some(line_idx) {
                    return true;
                }
            }
        }
    }
    false
}

pub fn existing_sched_on_line(content: &Content, doc: &Document, offset: usize) -> Option<Date> {
    sched_token_on_line(content, doc, offset).map(|(_, date)| date)
}

pub fn sched_token_on_line(
    content: &Content,
    doc: &Document,
    offset: usize,
) -> Option<(Range<usize>, Date)> {
    let (line_idx, _) = content.line_column(offset).ok()?;
    let line_range = content.line_content_range(line_idx).ok()?;
    let full = content.text();
    let block = doc.blocks().into_iter().find(|block| {
        let span = block.span();
        line_range.start >= span.start && line_range.start < span.end
    })?;
    let tokens = task_line_tokens(&block, &full, line_range.start..line_range.end);
    let (span, raw) = tokens.sched?;
    Some((span.start..span.end, parse_date(&raw).ok()?))
}

pub(crate) fn task_token_at(doc: &Document, offset: usize) -> Option<Range<usize>> {
    doc.blocks().into_iter().find_map(|block| {
        let span = block.span();
        if offset < span.start || offset >= span.end {
            return None;
        }
        block
            .preorder()
            .flat_map(|idx| block[idx].inlines.iter())
            .find_map(|inline| match inline {
                Inline::TaskToken { span, .. } if span.start <= offset && offset < span.end => {
                    Some(span.start..span.end)
                }
                _ => None,
            })
    })
}

pub fn is_editable_date_pill(token: &str) -> bool {
    matches!(
        PillFace::of(token),
        PillFace::Scheduled(_) | PillFace::Due(_) | PillFace::Repeat(_)
    ) || token.starts_with("@due(")
        || token.starts_with("@sched(")
        || token.starts_with("@every(")
        || token.starts_with("@after(")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_iso_date_opens_hinted_month_and_offers_suggestions() {
        let today = Date::new(2026, 12, 4).expect("valid today");
        let mut pop = DatePopoverState::for_token(0..16, "@due(2026-02-30)", today, None);
        assert_eq!(pop.calendar_month(), (2026, 2));
        assert_eq!(pop.calendar_month_label(), "February 2026");

        let cells = pop.calendar_cells();
        assert_eq!(cells.len() % 7, 0);
        let non_empty: Vec<Date> = cells.into_iter().flatten().collect();
        assert_eq!(non_empty.len(), 28);
        assert_eq!(non_empty[0], Date::new(2026, 2, 1).expect("valid"));

        let suggestions = pop.suggestions();
        assert!(!suggestions.is_empty());
        assert_eq!(suggestions[0].1, Date::new(2026, 2, 28).expect("valid"));

        pop.prev_month();
        assert_eq!(pop.calendar_month(), (2026, 1));
        pop.prev_month();
        assert_eq!(pop.calendar_month(), (2025, 12));
        pop.next_month();
        assert_eq!(pop.calendar_month(), (2026, 1));
    }
}
