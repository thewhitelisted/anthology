use std::path::Path;

use anthology_parse::Span;
use anthology_text::Edit;
use anthology_vault::agenda_index::{Action, Row, TaskDate, VaultPath};
use anthology_vault::writeback::{
    MarkKind, Request, Verdict, body_of, cut_span, entries_of, parse_document, run, stored_at,
};
use jiff::civil::Date;

use crate::date_popover::sched_token;

pub(crate) fn act_on_line(
    text: &str,
    line_start: usize,
    today: Date,
    action: Action,
) -> Result<Edit, String> {
    let bytes = text.as_bytes();
    let request = Request::Act {
        stored: stored_at(bytes, line_start),
        today: TaskDate::new(today).map_err(|err| err.to_string())?,
        action,
    };
    let outcome = run(&VaultPath::new(Path::new("")), bytes, &request);
    match outcome.verdict {
        Verdict::Written(written) => {
            let edit = written.edit;
            let put = &body_of(&outcome.file)[edit.start..edit.start + edit.new_len];
            Ok(Edit::new(
                edit.start..edit.start + edit.old_len,
                String::from_utf8_lossy(put).into_owned(),
            ))
        }
        Verdict::Refused(refusal) => Err(refusal.to_string()),
        Verdict::Aborted(abort) => Err(abort.to_string()),
    }
}

pub(crate) fn defer_to(
    text: &str,
    line_start: usize,
    today: Date,
    to: Date,
) -> Result<Edit, String> {
    let to = TaskDate::new(to).map_err(|err| err.to_string())?;
    act_on_line(text, line_start, today, Action::Defer(to))
}

pub(crate) fn without_token(text: &str, token: std::ops::Range<usize>) -> Edit {
    let cut = cut_span(text.as_bytes(), Span::new(token.start, token.end));
    Edit::new(cut.span.start..cut.span.end, "")
}

pub(crate) fn place_scheds(
    text: &str,
    tasks: &[(usize, Date)],
    today: Date,
) -> Result<Vec<usize>, String> {
    if let [(line_start, _)] = tasks {
        return act_on_line(text, *line_start, today, Action::Done)
            .map(|edit| vec![edit.range.start]);
    }
    let line_ends: Vec<usize> = tasks
        .iter()
        .map(|&(line_start, _)| line_end(text, line_start))
        .collect();
    if line_ends_are_safe(text, tasks, &line_ends) {
        return Ok(line_ends);
    }
    let (first, second) = tasks.split_at(tasks.len() / 2);
    let mut placed = place_scheds(text, first, today)?;
    placed.extend(place_scheds(text, second, today)?);
    Ok(placed)
}

fn line_end(text: &str, line_start: usize) -> usize {
    let line = text[line_start..]
        .split(['\n', '\r'])
        .next()
        .unwrap_or_default();
    line_start + line.trim_end_matches([' ', '\t']).len()
}

fn line_ends_are_safe(text: &str, tasks: &[(usize, Date)], line_ends: &[usize]) -> bool {
    let mut next = String::with_capacity(text.len() + tasks.len() * 20);
    let mut copied = 0;
    for (&at, &(_, date)) in line_ends.iter().zip(tasks) {
        next.push_str(&text[copied..at]);
        next.push(' ');
        next.push_str(&sched_token(date));
        copied = at;
    }
    next.push_str(&text[copied..]);

    let mut added = 0;
    let mut pending = tasks.iter().peekable();
    let wanted = rows(text).into_iter().map(|mut row| {
        let line_start = row.loc.byte_offset;
        row.loc.byte_offset += added;
        if let Some((_, date)) = pending.next_if(|(start, _)| *start == line_start) {
            row.dates.sched = Some(*date);
            added += 1 + sched_token(*date).len();
        }
        row
    });
    rows(&next).into_iter().eq(wanted) && marks(&next) == marks(text)
}

fn rows(text: &str) -> Vec<Row> {
    entries_of(&VaultPath::new(Path::new("")), text.as_bytes())
        .into_iter()
        .map(|entry| Row {
            repeat_past_max: false,
            ..entry.task
        })
        .collect()
}

fn marks(text: &str) -> Vec<(MarkKind, Vec<&str>)> {
    parse_document(text.as_bytes())
        .marks
        .iter()
        .map(|mark| {
            let parts = mark.spans.iter();
            (
                mark.kind,
                parts.filter_map(|span| span.slice(text)).collect(),
            )
        })
        .collect()
}
