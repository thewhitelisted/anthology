use std::ops::Range;

use anthology_parse::{Block, BlockKind, Document, Inline, Span, line_content, parse};

use crate::agenda::{Priority, TaskState};
use crate::agenda_index::{Loc, Row, VaultPath};
use crate::dates::{RepeatRule, parse_date, parse_interval};
use crate::repeat::{TaskDates, jump};

pub struct TaskLineTokens {
    pub sched: Option<(Span, String)>,
    pub due: Option<(Span, String)>,
    pub repeat: Option<RepeatRule>,
    pub done_spans: Vec<Span>,
    pub priority: Option<Priority>,
    pub invalid: u32,
    pub known: Vec<Span>,
}

fn repeat_rule(name: &str, arg: &str) -> Option<Option<RepeatRule>> {
    let make = match name {
        "every" => RepeatRule::Every,
        "after" => RepeatRule::After,
        _ => return None,
    };
    Some(parse_interval(arg).ok().map(make))
}

fn priority(level: anthology_parse::Priority) -> Priority {
    match level {
        anthology_parse::Priority::High => Priority::High,
        anthology_parse::Priority::Med => Priority::Med,
        anthology_parse::Priority::Low => Priority::Low,
    }
}

pub fn task_line_tokens(block: &Block, text: &str, line: Range<usize>) -> TaskLineTokens {
    let inlines: Vec<&Inline> = block
        .preorder()
        .flat_map(|idx| block[idx].inlines.iter())
        .collect();
    tokens_in(&inlines, text, line)
}

fn tokens_in(inlines: &[&Inline], text: &str, line: Range<usize>) -> TaskLineTokens {
    let mut tokens = TaskLineTokens {
        sched: None,
        due: None,
        repeat: None,
        done_spans: Vec::new(),
        priority: None,
        invalid: 0,
        known: Vec::new(),
    };
    let on_line = |span: &Span| span.start >= line.start && span.end <= line.end;
    {
        for inline in inlines {
            match inline {
                Inline::Priority { span, level } if on_line(span) => {
                    tokens.known.push(*span);
                    tokens.priority.get_or_insert(priority(*level));
                }
                Inline::TaskToken { span, name, arg } if on_line(span) => {
                    let (Some(name), Some(arg)) = (name.slice(text), arg.slice(text)) else {
                        continue;
                    };
                    let valid = match name {
                        "sched" | "due" => {
                            let ok = parse_date(arg).is_ok();
                            let slot = if name == "sched" {
                                &mut tokens.sched
                            } else {
                                &mut tokens.due
                            };
                            if ok && slot.is_none() {
                                *slot = Some((*span, arg.to_owned()));
                            }
                            ok
                        }
                        "every" | "after" => match repeat_rule(name, arg) {
                            Some(Some(rule)) => {
                                tokens.repeat.get_or_insert(rule);
                                true
                            }
                            _ => false,
                        },
                        "done" => {
                            tokens.done_spans.push(*span);
                            parse_date(arg).is_ok()
                        }
                        _ => continue,
                    };
                    tokens.known.push(*span);
                    if !valid {
                        tokens.invalid += 1;
                    }
                }
                _ => {}
            }
        }
    }
    tokens
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaskLine {
    pub byte_offset: usize,
    pub state: TaskState,
    pub priority: Option<Priority>,
    pub dates: TaskDates,
    pub repeat: Option<RepeatRule>,
    pub invalid_tokens: u32,
    pub repeat_past_max: bool,
    pub text: String,
}

impl TaskLine {
    pub fn at(self, path: VaultPath) -> Row {
        Row {
            loc: Loc {
                path,
                byte_offset: self.byte_offset,
            },
            state: self.state,
            priority: self.priority,
            dates: self.dates,
            repeat: self.repeat,
            invalid_tokens: self.invalid_tokens,
            repeat_past_max: self.repeat_past_max,
            text: self.text,
        }
    }
}

fn state(s: anthology_parse::TaskState) -> TaskState {
    match s {
        anthology_parse::TaskState::Open => TaskState::Open,
        anthology_parse::TaskState::Done => TaskState::Done,
        anthology_parse::TaskState::Cancelled => TaskState::Cancelled,
    }
}

fn title(text: &str, from: usize, to: usize, known: &[Span]) -> String {
    let mut out = String::with_capacity(to.saturating_sub(from));
    let mut at = from;
    let mut need_space = false;
    let mut push_segment = |seg: &str| {
        for word in seg.split_whitespace() {
            if need_space {
                out.push(' ');
            }
            out.push_str(word);
            need_space = true;
        }
    };
    for span in known {
        push_segment(&text[at..span.start]);
        at = span.end;
    }
    push_segment(&text[at..to]);
    out
}

fn past_max(dates: &TaskDates, repeat: Option<RepeatRule>) -> bool {
    match (dates.placement(), repeat) {
        (Some(date), Some(RepeatRule::Every(interval) | RepeatRule::After(interval))) => {
            jump(date, interval, 1).is_err()
        }
        _ => false,
    }
}

pub fn task_lines(text: &str) -> Vec<TaskLine> {
    let doc = parse(text);
    task_lines_from_doc(text, &doc)
}

pub fn task_lines_from_doc(text: &str, document: &Document) -> Vec<TaskLine> {
    let mut out: Vec<TaskLine> = Vec::new();
    document.visit_blocks_in_range(0..document.len, |block_ref| {
        let rel = block_ref.relative();
        let has_task = rel
            .nodes()
            .iter()
            .any(|n| matches!(&n.kind, BlockKind::ListItem(item) if item.task.is_some()));
        if !has_task {
            return;
        }
        let block = block_ref.to_owned_block();
        let inlines: Vec<&Inline> = block
            .preorder()
            .flat_map(|idx| block[idx].inlines.iter())
            .filter(|i| matches!(i, Inline::Priority { .. } | Inline::TaskToken { .. }))
            .collect();
        for idx in block.preorder() {
            let BlockKind::ListItem(item) = &block[idx].kind else {
                continue;
            };
            let Some(task) = item.task else {
                continue;
            };
            let line = line_content(text, task.checkbox.start);
            let from = inlines.partition_point(|i| i.span().start < line.start);
            let to = inlines.partition_point(|i| i.span().start < line.end);
            let tokens = tokens_in(&inlines[from..to], text, line.clone());
            let dates = TaskDates {
                sched: tokens.sched.as_ref().and_then(|(_, s)| parse_date(s).ok()),
                due: tokens.due.as_ref().and_then(|(_, s)| parse_date(s).ok()),
            };
            out.push(TaskLine {
                byte_offset: line.start,
                state: state(task.state),
                priority: tokens.priority,
                repeat_past_max: past_max(&dates, tokens.repeat),
                dates,
                repeat: tokens.repeat,
                invalid_tokens: tokens.invalid,
                text: title(text, task.checkbox.end, line.end, &tokens.known),
            });
        }
    });
    out
}
