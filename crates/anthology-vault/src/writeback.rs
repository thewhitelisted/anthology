use std::path::Path;

use anthology_parse::{BlockKind, Inline, Span, parse};
use jiff::civil::Date;
use thiserror::Error;

use crate::agenda::{Priority, TaskState};
use crate::agenda_index::{Action, Edit, Loc, Refusal, Row, TaskDate, VaultPath, apply_action};
use crate::dates::{RepeatRule, format_date, parse_date, parse_interval};
use crate::disk_guard::{
    ReadError, SaveError, SaveOutcome, read_guarded, save_guarded, save_guarded_in_vault,
};
use crate::index::{Content, Wrote};
use crate::repeat::{TaskDates, jump};
use crate::watcher::Watcher;

pub const BOM: &[u8] = b"\xef\xbb\xbf";

pub fn bom_of(file: &[u8]) -> &[u8] {
    if file.starts_with(BOM) { BOM } else { &[] }
}

pub fn body_of(file: &[u8]) -> &[u8] {
    &file[bom_of(file).len()..]
}

pub fn is_utf8(file: &[u8]) -> bool {
    std::str::from_utf8(file).is_ok()
}

pub fn is_eol(b: u8) -> bool {
    b == b'\n' || b == b'\r'
}

pub fn is_blank(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

fn slice(text: &[u8], s: Span) -> &[u8] {
    let start = s.start.min(text.len());
    let end = s.end.min(text.len());
    if start <= end { &text[start..end] } else { &[] }
}

pub fn line_start(text: &[u8], pos: usize) -> usize {
    let p = pos.min(text.len());
    p - text[..p].iter().rev().take_while(|&&b| !is_eol(b)).count()
}

pub fn line_stop(text: &[u8], pos: usize) -> usize {
    let p = pos.min(text.len());
    p + text[p..].iter().take_while(|&&b| !is_eol(b)).count()
}

pub fn line_at(text: &[u8], pos: usize) -> &[u8] {
    &text[line_start(text, pos)..line_stop(text, pos)]
}

pub fn lines_of(text: &[u8]) -> Vec<Vec<u8>> {
    text.split(|&b| is_eol(b)).map(<[u8]>::to_vec).collect()
}

pub fn copies(text: &[u8], line: &[u8]) -> usize {
    text.split(|&b| is_eol(b)).filter(|&l| l == line).count()
}

pub fn line_number(file: &[u8], offset: usize) -> usize {
    let body = body_of(file);
    body[..offset.min(body.len())]
        .iter()
        .filter(|&&b| is_eol(b))
        .count()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {
    pub span: Span,
    pub name: Span,
    pub arg: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskSyntax {
    pub checkbox: Span,
    pub status: TaskState,
    pub tokens: Vec<Token>,
    pub priorities: Vec<(Span, Priority)>,
}

impl TaskSyntax {
    pub fn line_start(&self, text: &[u8]) -> usize {
        line_start(text, self.checkbox.start)
    }

    pub fn line_stop(&self, text: &[u8]) -> usize {
        line_stop(text, self.checkbox.start)
    }

    pub fn line<'a>(&self, text: &'a [u8]) -> &'a [u8] {
        line_at(text, self.checkbox.start)
    }

    pub fn holds(&self, text: &[u8], s: Span) -> bool {
        self.checkbox.end <= s.start && s.end <= self.line_stop(text)
    }

    pub fn line_tokens(&self, text: &[u8]) -> Vec<Token> {
        self.tokens
            .iter()
            .copied()
            .filter(|t| self.holds(text, t.span))
            .collect()
    }

    pub fn line_priorities(&self, text: &[u8]) -> Vec<(Span, Priority)> {
        self.priorities
            .iter()
            .copied()
            .filter(|(s, _)| self.holds(text, *s))
            .collect()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MarkKind {
    Link,
    Image,
    Autolink,
    Tag,
    Code,
    Math,
    Html,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mark {
    pub kind: MarkKind,
    pub spans: Vec<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Parsed {
    pub tasks: Vec<TaskSyntax>,
    pub marks: Vec<Mark>,
}

fn map_task_state(s: anthology_parse::TaskState) -> TaskState {
    match s {
        anthology_parse::TaskState::Open => TaskState::Open,
        anthology_parse::TaskState::Done => TaskState::Done,
        anthology_parse::TaskState::Cancelled => TaskState::Cancelled,
    }
}

fn map_priority(p: anthology_parse::Priority) -> Priority {
    match p {
        anthology_parse::Priority::High => Priority::High,
        anthology_parse::Priority::Med => Priority::Med,
        anthology_parse::Priority::Low => Priority::Low,
    }
}

pub fn parse_document(body: &[u8]) -> Parsed {
    let Ok(text) = std::str::from_utf8(body) else {
        return Parsed::default();
    };
    let doc = parse(text);
    let mut tasks = Vec::new();
    let mut marks = Vec::new();
    for block in doc.blocks() {
        let mut block_tokens = Vec::new();
        let mut block_priorities = Vec::new();
        for idx in block.preorder() {
            for inline in &block[idx].inlines {
                match inline {
                    Inline::TaskToken { span, name, arg } => {
                        block_tokens.push(Token {
                            span: *span,
                            name: *name,
                            arg: *arg,
                        });
                    }
                    Inline::Priority { span, level } => {
                        block_priorities.push((*span, map_priority(*level)));
                    }
                    Inline::Link {
                        span,
                        image,
                        label,
                        target,
                        title,
                        ..
                    } => {
                        let mut spans = vec![*span, *label, *target];
                        if let Some(t) = title {
                            spans.push(*t);
                        }
                        marks.push(Mark {
                            kind: if *image {
                                MarkKind::Image
                            } else {
                                MarkKind::Link
                            },
                            spans,
                        });
                    }
                    Inline::Autolink { span, target } => {
                        marks.push(Mark {
                            kind: MarkKind::Autolink,
                            spans: vec![*span, *target],
                        });
                    }
                    Inline::EmailAutolink { span, address } => {
                        marks.push(Mark {
                            kind: MarkKind::Autolink,
                            spans: vec![*span, *address],
                        });
                    }
                    Inline::Tag { span, name, .. } => {
                        marks.push(Mark {
                            kind: MarkKind::Tag,
                            spans: vec![*span, *name],
                        });
                    }
                    Inline::Code { span, content } => {
                        marks.push(Mark {
                            kind: MarkKind::Code,
                            spans: vec![*span, content.span],
                        });
                    }
                    Inline::Math { span, content, .. } => {
                        marks.push(Mark {
                            kind: MarkKind::Math,
                            spans: vec![*span, content.span],
                        });
                    }
                    Inline::Html { span } => {
                        marks.push(Mark {
                            kind: MarkKind::Html,
                            spans: vec![*span],
                        });
                    }
                    Inline::Emphasis { .. } | Inline::Strong { .. } => {}
                }
            }
        }
        for idx in block.preorder() {
            let BlockKind::ListItem(item) = &block[idx].kind else {
                continue;
            };
            let Some(task) = item.task else {
                continue;
            };
            let stop = line_stop(body, task.checkbox.start);
            let tokens = block_tokens
                .iter()
                .copied()
                .filter(|t| task.checkbox.end <= t.span.start && t.span.end <= stop)
                .collect();
            let priorities = block_priorities
                .iter()
                .copied()
                .filter(|(s, _)| task.checkbox.end <= s.start && s.end <= stop)
                .collect();
            tasks.push(TaskSyntax {
                checkbox: task.checkbox,
                status: map_task_state(task.state),
                tokens,
                priorities,
            });
        }
    }
    Parsed { tasks, marks }
}

type Marks = Vec<(MarkKind, Vec<Vec<u8>>)>;

fn marks_in(text: &[u8], parsed: &Parsed) -> Marks {
    parsed
        .marks
        .iter()
        .map(|m| {
            (
                m.kind,
                m.spans.iter().map(|s| slice(text, *s).to_vec()).collect(),
            )
        })
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Meaning {
    Sched(Date),
    Due(Date),
    Repeats(RepeatRule),
    Invalid,
}

fn meaning(text: &[u8], t: &Token) -> Option<Meaning> {
    let name = slice(text, t.name);
    let arg = slice(text, t.arg);
    match name {
        b"sched" => Some(
            std::str::from_utf8(arg)
                .ok()
                .and_then(|s| parse_date(s).ok())
                .map_or(Meaning::Invalid, Meaning::Sched),
        ),
        b"due" => Some(
            std::str::from_utf8(arg)
                .ok()
                .and_then(|s| parse_date(s).ok())
                .map_or(Meaning::Invalid, Meaning::Due),
        ),
        b"every" => Some(
            std::str::from_utf8(arg)
                .ok()
                .and_then(|s| parse_interval(s).ok())
                .map_or(Meaning::Invalid, |i| Meaning::Repeats(RepeatRule::Every(i))),
        ),
        b"after" => Some(
            std::str::from_utf8(arg)
                .ok()
                .and_then(|s| parse_interval(s).ok())
                .map_or(Meaning::Invalid, |i| Meaning::Repeats(RepeatRule::After(i))),
        ),
        _ => None,
    }
}

fn sched_tokens(text: &[u8], r: &TaskSyntax) -> Vec<(Token, Date)> {
    r.line_tokens(text)
        .into_iter()
        .filter_map(|t| match meaning(text, &t) {
            Some(Meaning::Sched(d)) => Some((t, d)),
            _ => None,
        })
        .collect()
}

fn due_tokens(text: &[u8], r: &TaskSyntax) -> Vec<(Token, Date)> {
    r.line_tokens(text)
        .into_iter()
        .filter_map(|t| match meaning(text, &t) {
            Some(Meaning::Due(d)) => Some((t, d)),
            _ => None,
        })
        .collect()
}

fn repeat_tokens(text: &[u8], r: &TaskSyntax) -> Vec<(Token, RepeatRule)> {
    r.line_tokens(text)
        .into_iter()
        .filter_map(|t| match meaning(text, &t) {
            Some(Meaning::Repeats(rule)) => Some((t, rule)),
            _ => None,
        })
        .collect()
}

fn invalid_tokens(text: &[u8], r: &TaskSyntax) -> Vec<Token> {
    r.line_tokens(text)
        .into_iter()
        .filter(|t| meaning(text, t) == Some(Meaning::Invalid))
        .collect()
}

fn tidy(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    let mut started = false;
    let mut gap = false;
    for &c in bytes {
        if is_blank(c) {
            gap = true;
        } else {
            if started && gap {
                out.push(b' ');
            }
            out.push(c);
            started = true;
            gap = false;
        }
    }
    out
}

fn title_bytes(text: &[u8], r: &TaskSyntax) -> Vec<u8> {
    let mut hidden: Vec<Span> = r
        .line_tokens(text)
        .into_iter()
        .filter(|t| meaning(text, t).is_some())
        .map(|t| t.span)
        .collect();
    hidden.extend(r.line_priorities(text).into_iter().map(|(s, _)| s));
    let span = Span::new(r.checkbox.end, r.line_stop(text));
    let raw = slice(text, span);
    let shown: Vec<u8> = raw
        .iter()
        .enumerate()
        .filter(|&(i, _)| {
            let pos = r.checkbox.end + i;
            !hidden.iter().any(|s| s.start <= pos && pos < s.end)
        })
        .map(|(_, &b)| b)
        .collect();
    tidy(&shown)
}

fn step_past_max(row: &Row) -> bool {
    match (row.repeat, row.dates.placement()) {
        (Some(RepeatRule::Every(iv) | RepeatRule::After(iv)), Some(p)) => jump(p, iv, 1).is_err(),
        _ => false,
    }
}

fn reflag(mut row: Row) -> Row {
    row.repeat_past_max = step_past_max(&row);
    row
}

fn task_of(path: &VaultPath, text: &[u8], r: &TaskSyntax) -> Row {
    let sched = sched_tokens(text, r).first().map(|&(_, d)| d);
    let due = due_tokens(text, r).first().map(|&(_, d)| d);
    let repeat = repeat_tokens(text, r).first().map(|&(_, rule)| rule);
    let priority = r.line_priorities(text).first().map(|&(_, p)| p);
    let invalid_tokens = invalid_tokens(text, r).len() as u32;
    let raw_title = title_bytes(text, r);
    let text_str = String::from_utf8(raw_title)
        .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned());
    reflag(Row {
        loc: Loc {
            path: path.clone(),
            byte_offset: r.line_start(text),
        },
        state: r.status,
        priority,
        dates: TaskDates { sched, due },
        repeat,
        invalid_tokens,
        repeat_past_max: false,
        text: text_str,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Facts {
    pub task: Row,
    pub line: Vec<u8>,
}

impl Facts {
    pub fn offset(&self) -> usize {
        self.task.loc.byte_offset
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub task: Row,
    pub line: Vec<u8>,
    pub source: TaskSyntax,
}

impl Entry {
    pub fn offset(&self) -> usize {
        self.task.loc.byte_offset
    }

    pub fn to_facts(&self) -> Facts {
        Facts {
            task: self.task.clone(),
            line: self.line.clone(),
        }
    }
}

pub fn entries_of_with_parser<P>(parse_fn: &P, path: &VaultPath, text: &[u8]) -> Vec<Entry>
where
    P: Fn(&[u8]) -> Parsed,
{
    parse_fn(text)
        .tasks
        .into_iter()
        .map(|r| Entry {
            task: task_of(path, text, &r),
            line: r.line(text).to_vec(),
            source: r,
        })
        .collect()
}

pub fn entries_of(path: &VaultPath, text: &[u8]) -> Vec<Entry> {
    entries_of_with_parser(&parse_document, path, text)
}

pub fn tasks_of_with_parser<P>(parse_fn: &P, path: &VaultPath, file: &[u8]) -> Vec<Row>
where
    P: Fn(&[u8]) -> Parsed,
{
    if is_utf8(file) {
        entries_of_with_parser(parse_fn, path, body_of(file))
            .into_iter()
            .map(|e| e.task)
            .collect()
    } else {
        Vec::new()
    }
}

pub fn tasks_of(path: &VaultPath, file: &[u8]) -> Vec<Row> {
    tasks_of_with_parser(&parse_document, path, file)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Snapshot {
    pub file: Vec<u8>,
    pub lines: Vec<Vec<u8>>,
}

impl Snapshot {
    pub fn of(file: &[u8]) -> Snapshot {
        Snapshot {
            file: file.to_vec(),
            lines: lines_of(body_of(file)),
        }
    }

    pub fn count_line(&self, line: &[u8]) -> usize {
        self.lines.iter().filter(|l| l.as_slice() == line).count()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stored {
    pub seen: Snapshot,
    pub offset: usize,
    pub line: Vec<u8>,
}

pub fn stored_at(file: &[u8], offset: usize) -> Stored {
    Stored {
        seen: Snapshot::of(file),
        offset,
        line: line_at(body_of(file), offset).to_vec(),
    }
}

pub fn line_now(held: &[u8], s: &Stored) -> Option<usize> {
    if held == s.seen.file {
        Some(line_number(held, s.offset))
    } else if s.seen.count_line(&s.line) == 1 && copies(body_of(held), &s.line) == 1 {
        lines_of(body_of(held))
            .iter()
            .position(|l| l.as_slice() == s.line.as_slice())
    } else {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Located {
    Found(Entry),
    NotFound,
    Ambiguous,
}

fn to_located(mut list: Vec<Entry>) -> Located {
    match list.len() {
        0 => Located::NotFound,
        1 => Located::Found(list.remove(0)),
        _ => Located::Ambiguous,
    }
}

pub fn locate(file: &[u8], entries: &[Entry], stored: &Stored) -> Located {
    let same: Vec<Entry> = entries
        .iter()
        .filter(|e| e.line == stored.line)
        .cloned()
        .collect();
    if file == stored.seen.file {
        let at_offset: Vec<Entry> = same
            .into_iter()
            .filter(|e| e.offset() == stored.offset)
            .collect();
        to_located(at_offset)
    } else if same.is_empty()
        || (stored.seen.count_line(&stored.line) == 1 && copies(body_of(file), &stored.line) == 1)
    {
        to_located(same)
    } else {
        Located::Ambiguous
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Splice {
    pub span: Span,
    pub put: Vec<u8>,
}

pub fn splice(text: &[u8], edits: &[Splice]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut pos = 0usize;
    for s in edits {
        out.extend_from_slice(slice(text, Span::new(pos, s.span.start)));
        out.extend_from_slice(&s.put);
        pos = s.span.end;
    }
    if pos < text.len() {
        out.extend_from_slice(&text[pos..]);
    }
    out
}

pub fn hull(edits: &[Splice]) -> Edit {
    let Some(first) = edits.first() else {
        return Edit {
            start: 0,
            old_len: 0,
            new_len: 0,
        };
    };
    let last = edits.last().unwrap_or(first);
    let stop = last.span.end;
    let removed: usize = edits
        .iter()
        .map(|x| x.span.end.saturating_sub(x.span.start))
        .sum();
    let added: usize = edits.iter().map(|x| x.put.len()).sum();
    let old_len = stop.saturating_sub(first.span.start);
    let new_len = old_len.saturating_sub(removed) + added;
    Edit {
        start: first.span.start,
        old_len,
        new_len,
    }
}

pub fn invert(text: &[u8], edits: &[Splice]) -> Vec<Splice> {
    let mut out = Vec::with_capacity(edits.len());
    let mut added = 0usize;
    let mut removed = 0usize;
    for s in edits {
        let start = (s.span.start + added).saturating_sub(removed);
        out.push(Splice {
            span: Span::new(start, start + s.put.len()),
            put: slice(text, s.span).to_vec(),
        });
        added += s.put.len();
        removed += s.span.end.saturating_sub(s.span.start);
    }
    out
}

fn token_ok(text: &[u8], t: &Token) -> bool {
    t.name.start == t.span.start + 1
        && t.arg.start == t.name.end + 1
        && t.span.end == t.arg.end + 1
        && t.name.start < t.name.end
        && t.arg.start <= t.arg.end
        && text.get(t.span.start) == Some(&b'@')
        && text.get(t.name.end) == Some(&b'(')
        && text.get(t.arg.end) == Some(&b')')
        && slice(text, t.name).iter().all(u8::is_ascii_lowercase)
        && slice(text, t.arg).iter().all(|&b| !is_eol(b) && b != b')')
}

fn line_ok(text: &[u8], r: &TaskSyntax) -> bool {
    if r.checkbox.end != r.checkbox.start + 3 || slice(text, r.checkbox) != b"[ ]" {
        return false;
    }
    let tokens = r.line_tokens(text);
    tokens.iter().all(|t| token_ok(text, t))
        && tokens
            .windows(2)
            .all(|pair| pair[0].span.end <= pair[1].span.start)
}

fn mark_as(r: &TaskSyntax, mark: u8) -> Splice {
    Splice {
        span: Span::new(r.checkbox.start + 1, r.checkbox.start + 2),
        put: vec![mark],
    }
}

fn line_end(text: &[u8], r: &TaskSyntax) -> usize {
    let rest = slice(text, Span::new(r.checkbox.end, r.line_stop(text)));
    let trailing = rest.iter().rev().take_while(|&&b| is_blank(b)).count();
    r.checkbox.end + (rest.len() - trailing)
}

fn sched_text(d: Date) -> Vec<u8> {
    format!(" @sched({})", format_date(d)).into_bytes()
}

fn set_sched(text: &[u8], r: &TaskSyntax, to: Option<Date>) -> Vec<Vec<Splice>> {
    match to {
        None => vec![Vec::new()],
        Some(d) => match sched_tokens(text, r).first() {
            Some((t, _)) => vec![vec![Splice {
                span: t.arg,
                put: format_date(d).into_bytes(),
            }]],
            None => vec![line_end(text, r), r.checkbox.end]
                .into_iter()
                .map(|p| {
                    vec![Splice {
                        span: Span::new(p, p),
                        put: sched_text(d),
                    }]
                })
                .collect(),
        },
    }
}

fn set_due(text: &[u8], r: &TaskSyntax, to: Option<Date>) -> Vec<Splice> {
    match (to, due_tokens(text, r).first()) {
        (Some(d), Some((t, _))) => vec![Splice {
            span: t.arg,
            put: format_date(d).into_bytes(),
        }],
        _ => Vec::new(),
    }
}

fn in_order(mut a: Vec<Splice>, mut b: Vec<Splice>) -> Vec<Splice> {
    if a.len() == 1 && b.len() == 1 {
        let x = a.remove(0);
        let y = b.remove(0);
        if x.span.start <= y.span.start {
            vec![x, y]
        } else {
            vec![y, x]
        }
    } else {
        a.extend(b);
        a
    }
}

fn cut_token(text: &[u8], t: &Token) -> Splice {
    let loose = text
        .get(t.span.end)
        .is_none_or(|&b| is_blank(b) || is_eol(b));
    let blank_before = text
        .get(t.span.start.saturating_sub(1))
        .is_some_and(|&b| is_blank(b));
    let start = if loose && blank_before {
        t.span.start.saturating_sub(1)
    } else {
        t.span.start
    };
    Splice {
        span: Span::new(start, t.span.end),
        put: Vec::new(),
    }
}

fn plans(text: &[u8], r: &TaskSyntax, old: &Row, new: &Row, action: Action) -> Vec<Vec<Splice>> {
    match action {
        Action::Done => {
            if old.repeat.is_none() {
                vec![vec![mark_as(r, b'x')]]
            } else {
                let due = set_due(text, r, new.dates.due);
                set_sched(text, r, new.dates.sched)
                    .into_iter()
                    .map(|x| in_order(x, due.clone()))
                    .collect()
            }
        }
        Action::Cancel => vec![vec![mark_as(r, b'-')]],
        Action::Defer(_) | Action::DeferOneDay => set_sched(text, r, new.dates.sched),
        Action::RemoveInvalidToken => vec![
            invalid_tokens(text, r)
                .into_iter()
                .take(1)
                .map(|t| cut_token(text, &t))
                .collect(),
        ],
        Action::RemoveRepeatToken => vec![
            repeat_tokens(text, r)
                .into_iter()
                .map(|(t, _)| cut_token(text, &t))
                .collect(),
        ],
    }
}

fn inside_line(text: &[u8], offset: usize, edits: &[Splice]) -> bool {
    let stop = line_stop(text, offset);
    !edits.is_empty()
        && edits.iter().all(|e| {
            offset < e.span.start
                && e.span.start <= e.span.end
                && e.span.end <= stop
                && e.put.iter().all(|&b| !is_eol(b))
        })
        && edits.windows(2).all(|w| w[0].span.end <= w[1].span.start)
}

fn moved_by(edit: Edit, offset: usize) -> usize {
    edit.remap(offset).unwrap_or(offset)
}

fn expected(entries: &[Entry], offset: usize, new: &Row, line: &[u8], edit: Edit) -> Vec<Facts> {
    entries
        .iter()
        .map(|e| {
            if e.offset() == offset {
                Facts {
                    task: new.clone(),
                    line: line.to_vec(),
                }
            } else {
                let mut task = e.task.clone();
                task.loc.byte_offset = moved_by(edit, e.offset());
                Facts {
                    task,
                    line: e.line.clone(),
                }
            }
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Receipt {
    pub text: Vec<u8>,
    pub offset: usize,
    pub task: Row,
    pub back: Vec<Splice>,
}

impl Receipt {
    pub fn place(&self, text: &[u8]) -> Option<usize> {
        let line = line_at(&self.text, self.offset);
        let above = &self.text[..self.offset.min(self.text.len())];
        let below_start = (self.offset + line.len()).min(self.text.len());
        let below = &self.text[below_start..];
        let fits = |at: usize| line_start(text, at) == at && line_at(text, at) == line;
        let from_bottom = text
            .len()
            .saturating_sub(below.len())
            .saturating_sub(line.len());
        if copies(text, line) != copies(&self.text, line) {
            None
        } else if fits(above.len()) && text.get(..above.len()) == Some(above) {
            Some(above.len())
        } else if fits(from_bottom) && &text[(from_bottom + line.len()).min(text.len())..] == below
        {
            Some(from_bottom)
        } else {
            None
        }
    }
}

fn slide(from: usize, to: usize, s: &Splice) -> Splice {
    Splice {
        span: Span::new(
            (s.span.start + to).saturating_sub(from),
            (s.span.end + to).saturating_sub(from),
        ),
        put: s.put.clone(),
    }
}

fn same_encoding(text: &[u8], next: &[u8]) -> bool {
    is_utf8(next) && bom_of(next) == bom_of(text)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Written {
    pub edit: Edit,
    pub after: Vec<Entry>,
    pub receipt: Receipt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum Abort {
    #[error("the note is not valid UTF-8")]
    NotUtf8,
    #[error("the task was not found in the note")]
    NotFound,
    #[error("the task could not be uniquely located after outside edits")]
    Ambiguous,
    #[error("the write-back edit did not reparse safely")]
    UnsafeEdit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Aborted(Abort),
    Refused(Refusal),
    Written(Written),
}

impl Verdict {
    pub fn is_written(&self) -> bool {
        matches!(self, Verdict::Written(_))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    pub base: Vec<u8>,
    pub file: Vec<u8>,
    pub verdict: Verdict,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
    Act {
        stored: Stored,
        today: TaskDate,
        action: Action,
    },
    Undo(Receipt),
}

struct DocContext<'a, P> {
    parse_fn: &'a P,
    path: &'a VaultPath,
    parsed: &'a Parsed,
    entries: &'a [Entry],
}

fn safe_edit<P>(
    ctx: &DocContext<'_, P>,
    text: &[u8],
    e: &Entry,
    new: &Row,
    edits: &[Splice],
) -> bool
where
    P: Fn(&[u8]) -> Parsed,
{
    if !inside_line(text, e.offset(), edits) {
        return false;
    }
    let next = splice(text, edits);
    if !same_encoding(text, &next) || e.task.text != new.text {
        return false;
    }
    let parsed_after = (ctx.parse_fn)(&next);
    let entries_after: Vec<Facts> = parsed_after
        .tasks
        .iter()
        .map(|r| Facts {
            task: task_of(ctx.path, &next, r),
            line: r.line(&next).to_vec(),
        })
        .collect();
    let wanted = expected(
        ctx.entries,
        e.offset(),
        new,
        line_at(&next, e.offset()),
        hull(edits),
    );
    entries_after == wanted && marks_in(&next, &parsed_after) == marks_in(text, ctx.parsed)
}

fn commit<P>(
    ctx: &DocContext<'_, P>,
    file: &[u8],
    e: &Entry,
    new: &Row,
    candidates: Vec<Vec<Splice>>,
) -> Outcome
where
    P: Fn(&[u8]) -> Parsed,
{
    let text = body_of(file);
    let chosen = candidates
        .into_iter()
        .find(|edits| safe_edit(ctx, text, e, new, edits));
    match chosen {
        Some(edits) => {
            let next = splice(text, &edits);
            let mut out_file = Vec::with_capacity(bom_of(file).len() + next.len());
            out_file.extend_from_slice(bom_of(file));
            out_file.extend_from_slice(&next);
            let after = entries_of_with_parser(ctx.parse_fn, ctx.path, &next);
            let receipt = Receipt {
                text: next,
                offset: e.offset(),
                task: e.task.clone(),
                back: invert(text, &edits),
            };
            Outcome {
                base: file.to_vec(),
                file: out_file,
                verdict: Verdict::Written(Written {
                    edit: hull(&edits),
                    after,
                    receipt,
                }),
            }
        }
        None => stopped(file, Abort::UnsafeEdit),
    }
}

pub fn stopped(file: &[u8], why: Abort) -> Outcome {
    Outcome {
        base: file.to_vec(),
        file: file.to_vec(),
        verdict: Verdict::Aborted(why),
    }
}

fn act_on_entry(row: &Row, today: TaskDate, action: Action) -> Result<Row, Refusal> {
    if row.state != TaskState::Open {
        return Err(Refusal::NotOnAgenda);
    }
    apply_action(row, action, today)
}

fn act_with_parser<P>(
    parse_fn: &P,
    path: &VaultPath,
    file: &[u8],
    stored: &Stored,
    today: TaskDate,
    action: Action,
) -> Outcome
where
    P: Fn(&[u8]) -> Parsed,
{
    let text = body_of(file);
    let parsed = parse_fn(text);
    let entries: Vec<Entry> = parsed
        .tasks
        .iter()
        .cloned()
        .map(|r| Entry {
            task: task_of(path, text, &r),
            line: r.line(text).to_vec(),
            source: r,
        })
        .collect();
    match locate(file, &entries, stored) {
        Located::NotFound => stopped(file, Abort::NotFound),
        Located::Ambiguous => stopped(file, Abort::Ambiguous),
        Located::Found(e) => match act_on_entry(&e.task, today, action) {
            Err(why) => Outcome {
                base: file.to_vec(),
                file: file.to_vec(),
                verdict: Verdict::Refused(why),
            },
            Ok(new) => {
                let settled = reflag(new);
                let candidates = if line_ok(text, &e.source) {
                    plans(text, &e.source, &e.task, &settled, action)
                } else {
                    Vec::new()
                };
                let ctx = DocContext {
                    parse_fn,
                    path,
                    parsed: &parsed,
                    entries: &entries,
                };
                commit(&ctx, file, &e, &settled, candidates)
            }
        },
    }
}

fn undo_with_parser<P>(parse_fn: &P, path: &VaultPath, file: &[u8], rc: &Receipt) -> Outcome
where
    P: Fn(&[u8]) -> Parsed,
{
    let text = body_of(file);
    let Some(at) = rc.place(text) else {
        return stopped(file, Abort::NotFound);
    };
    let parsed = parse_fn(text);
    let entries: Vec<Entry> = parsed
        .tasks
        .iter()
        .cloned()
        .map(|r| Entry {
            task: task_of(path, text, &r),
            line: r.line(text).to_vec(),
            source: r,
        })
        .collect();
    let matching: Vec<&Entry> = entries.iter().filter(|e| e.offset() == at).collect();
    if matching.len() != 1 {
        return stopped(file, Abort::NotFound);
    }
    let e = matching[0];
    let mut restored = rc.task.clone();
    restored.loc = e.task.loc.clone();
    let edits: Vec<Splice> = rc.back.iter().map(|s| slide(rc.offset, at, s)).collect();
    let ctx = DocContext {
        parse_fn,
        path,
        parsed: &parsed,
        entries: &entries,
    };
    commit(&ctx, file, e, &restored, vec![edits])
}

pub fn run_with_parser<P>(parse_fn: &P, path: &VaultPath, file: &[u8], request: &Request) -> Outcome
where
    P: Fn(&[u8]) -> Parsed,
{
    if !is_utf8(file) {
        return stopped(file, Abort::NotUtf8);
    }
    match request {
        Request::Act {
            stored,
            today,
            action,
        } => act_with_parser(parse_fn, path, file, stored, *today, *action),
        Request::Undo(rc) => undo_with_parser(parse_fn, path, file, rc),
    }
}

pub fn run(path: &VaultPath, file: &[u8], request: &Request) -> Outcome {
    run_with_parser(&parse_document, path, file, request)
}

pub fn follow_with_parser<P>(
    parse_fn: &P,
    path: &VaultPath,
    stored: &Stored,
    outcome: &Outcome,
) -> Option<Stored>
where
    P: Fn(&[u8]) -> Parsed,
{
    match &outcome.verdict {
        Verdict::Written(w) => {
            let entries = entries_of_with_parser(parse_fn, path, body_of(&outcome.base));
            match locate(&outcome.base, &entries, stored) {
                Located::Found(e) => w
                    .edit
                    .remap(e.offset())
                    .map(|offset| stored_at(&outcome.file, offset)),
                Located::NotFound | Located::Ambiguous => None,
            }
        }
        Verdict::Aborted(_) | Verdict::Refused(_) => Some(stored.clone()),
    }
}

pub fn follow(path: &VaultPath, stored: &Stored, outcome: &Outcome) -> Option<Stored> {
    follow_with_parser(&parse_document, path, stored, outcome)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FeedOp {
    File {
        path: VaultPath,
        tasks: Vec<Row>,
    },
    ResolveOk {
        id: u64,
        path: VaultPath,
        tasks: Vec<Row>,
        edit: Edit,
    },
    ResolveFail {
        id: u64,
    },
}

pub fn feed_with_parser<P>(
    parse_fn: &P,
    path: &VaultPath,
    held: &[u8],
    id: u64,
    outcome: &Outcome,
) -> Vec<FeedOp>
where
    P: Fn(&[u8]) -> Parsed,
{
    let mut ops = Vec::new();
    if held != outcome.base {
        ops.push(FeedOp::File {
            path: path.clone(),
            tasks: tasks_of_with_parser(parse_fn, path, &outcome.base),
        });
    }
    match &outcome.verdict {
        Verdict::Written(w) => ops.push(FeedOp::ResolveOk {
            id,
            path: path.clone(),
            tasks: w.after.iter().map(|e| e.task.clone()).collect(),
            edit: w.edit,
        }),
        Verdict::Aborted(_) | Verdict::Refused(_) => ops.push(FeedOp::ResolveFail { id }),
    }
    ops
}

pub fn feed(path: &VaultPath, held: &[u8], id: u64, outcome: &Outcome) -> Vec<FeedOp> {
    feed_with_parser(&parse_document, path, held, id, outcome)
}

pub fn wrote_of(id: u64, outcome: &Outcome) -> Wrote {
    match &outcome.verdict {
        Verdict::Written(w) => Wrote::Edited {
            id,
            base: Content::from(outcome.base.as_slice()),
            content: Content::from(outcome.file.as_slice()),
            edit: w.edit,
        },
        Verdict::Aborted(_) | Verdict::Refused(_) => Wrote::Stopped {
            id,
            base: Content::from(outcome.base.as_slice()),
        },
    }
}

#[derive(Debug)]
pub struct DiskOutcome {
    pub outcome: Outcome,
    pub saved: Option<SaveOutcome>,
}

#[derive(Debug, Error)]
pub enum WriteBackError {
    #[error(transparent)]
    Read(#[from] ReadError),
    #[error(transparent)]
    Save(#[from] SaveError),
}

pub fn apply_to_disk(
    disk_path: &Path,
    vault_path: &VaultPath,
    request: &Request,
) -> Result<DiskOutcome, WriteBackError> {
    let guarded = read_guarded(disk_path)?;
    let outcome = run(vault_path, &guarded.bytes, request);
    let saved = if outcome.verdict.is_written() {
        Some(save_guarded(disk_path, guarded.disk_hash, &outcome.file)?)
    } else {
        None
    };
    Ok(DiskOutcome { outcome, saved })
}

pub fn apply_to_vault(
    watcher: &Watcher,
    rel: &Path,
    vault_path: &VaultPath,
    request: &Request,
) -> Result<DiskOutcome, WriteBackError> {
    let disk_path = watcher.root().join(rel);
    let guarded = read_guarded(&disk_path)?;
    let outcome = run(vault_path, &guarded.bytes, request);
    let saved = if outcome.verdict.is_written() {
        Some(save_guarded_in_vault(
            watcher,
            rel,
            guarded.disk_hash,
            &outcome.file,
        )?)
    } else {
        None
    };
    Ok(DiskOutcome { outcome, saved })
}
