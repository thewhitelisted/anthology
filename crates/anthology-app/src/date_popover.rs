use std::ops::Range;

use anthology_parse::{BlockKind, Document};
use anthology_text::Content;
use anthology_vault::dates::{MONTHS, format_date, parse_date};
use anthology_vault::nldate::{NlOutcome, parse_nl_date};
use anthology_vault::tasks::task_line_tokens;
use jiff::civil::Date;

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
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatePopoverState {
    trigger: DatePopoverTrigger,
    kind: DatePopoverKind,
    input: LineInput,
    today: Date,
    existing_sched: Option<Date>,
}

impl DatePopoverState {
    pub fn for_inline_at(trigger_start: usize, today: Date, existing_sched: Option<Date>) -> Self {
        Self {
            trigger: DatePopoverTrigger::InlineAt { trigger_start },
            kind: DatePopoverKind::Scheduled,
            input: LineInput::default(),
            today,
            existing_sched,
        }
    }

    pub fn for_token(
        range: Range<usize>,
        raw_token: &str,
        today: Date,
        existing_sched: Option<Date>,
    ) -> Self {
        let (kind, initial) = split_existing_token(raw_token);
        Self {
            trigger: DatePopoverTrigger::ReplaceToken { range },
            kind,
            input: LineInput::new(initial),
            today,
            existing_sched,
        }
    }

    pub fn for_insert(offset: usize, today: Date, existing_sched: Option<Date>) -> Self {
        Self {
            trigger: DatePopoverTrigger::InsertAt { offset },
            kind: DatePopoverKind::Scheduled,
            input: LineInput::default(),
            today,
            existing_sched,
        }
    }

    pub fn trigger(&self) -> &DatePopoverTrigger {
        &self.trigger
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
    }

    pub fn push_str(&mut self, text: &str) {
        let _ = self.input.insert_str(text);
    }

    pub fn pop_char(&mut self) -> bool {
        self.input.backspace()
    }

    pub fn cycle_kind(&mut self) {
        self.kind = self.kind.cycle();
    }

    pub fn effective_kind(&self) -> DatePopoverKind {
        let (override_kind, rest) = strip_kind_prefix(self.input.text());
        if let Some(kind) = override_kind {
            return kind;
        }
        let lower = rest.trim().to_ascii_lowercase();
        if lower.starts_with("every ") || lower.starts_with("after ") {
            return DatePopoverKind::Repeat;
        }
        self.kind
    }

    pub fn preview(&self) -> DatePopoverPreview {
        let trimmed = self.input.text().trim();
        if trimmed.is_empty() {
            return DatePopoverPreview::Empty;
        }
        let (override_kind, rest) = strip_kind_prefix(trimmed);
        let effective = override_kind.unwrap_or(self.kind);
        match parse_nl_date(rest, self.today, self.existing_sched) {
            Ok(outcome) => {
                let canonical =
                    format_canonical_outcome(outcome, effective, self.existing_sched, rest);
                let header = format_outcome_header(outcome, self.today);
                DatePopoverPreview::Valid {
                    header,
                    canonical_token: canonical,
                }
            }
            Err(err) => DatePopoverPreview::Invalid {
                message: err.to_string(),
            },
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

fn format_canonical_outcome(
    outcome: NlOutcome,
    kind: DatePopoverKind,
    existing_sched: Option<Date>,
    rest: &str,
) -> String {
    match outcome {
        NlOutcome::Date(date) => {
            let iso = format_date(date);
            match kind {
                DatePopoverKind::Due => format!("@due({iso})"),
                DatePopoverKind::Scheduled | DatePopoverKind::Repeat => format!("@sched({iso})"),
            }
        }
        NlOutcome::Repeat { rule, sched } => {
            let is_every_weekday = rest
                .trim()
                .to_ascii_lowercase()
                .strip_prefix("every ")
                .is_some_and(|arg| {
                    matches!(
                        arg.trim(),
                        "mon"
                            | "monday"
                            | "tue"
                            | "tuesday"
                            | "wed"
                            | "wednesday"
                            | "thu"
                            | "thursday"
                            | "fri"
                            | "friday"
                            | "sat"
                            | "saturday"
                            | "sun"
                            | "sunday"
                    )
                });
            match sched {
                Some(sched_date) if is_every_weekday || existing_sched.is_none() => {
                    format!("{rule} @sched({})", format_date(sched_date))
                }
                _ => rule.to_string(),
            }
        }
    }
}

fn format_outcome_header(outcome: NlOutcome, today: Date) -> String {
    match outcome {
        NlOutcome::Date(date) => format_human_date(date, today),
        NlOutcome::Repeat { rule, sched } => match sched {
            Some(date) => format!("{rule} \u{00B7} {}", format_human_date(date, today)),
            None => rule.to_string(),
        },
    }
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
    let (line_idx, _) = content.line_column(offset).ok()?;
    let line_range = content.line_content_range(line_idx).ok()?;
    let full = content.text();
    let block = doc.blocks().into_iter().find(|block| {
        let span = block.span();
        line_range.start >= span.start && line_range.start < span.end
    })?;
    let tokens = task_line_tokens(&block, &full, line_range.start..line_range.end);
    tokens.sched.and_then(|(_, raw)| parse_date(&raw).ok())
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
