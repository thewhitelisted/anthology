use std::collections::{BTreeMap, BTreeSet, VecDeque};

use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

use crate::inline;
use crate::lines::{content_end, is_blank, line_start, lines, next_line_start};
use crate::model::{Block, BlockKind, Content, ListItem, Span, Task, TaskState};

const INITIAL_WINDOW: usize = 16 * 1024;

pub const MAX_NESTING: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RawKind {
    Paragraph,
    Heading(u8),
    BlockQuote,
    FencedCode,
    IndentedCode,
    Html,
    List(bool),
    Item,
    Rule,
    NestingLimit,
}

#[derive(Debug)]
struct Raw {
    kind: RawKind,
    start: usize,
    end: usize,
    children: Vec<Raw>,
    code_end: Option<usize>,
    lines: Vec<Span>,
    open_paragraph: bool,
}

impl Raw {
    fn new(kind: RawKind, start: usize, end: usize) -> Self {
        Self {
            kind,
            start,
            end,
            children: Vec::new(),
            code_end: None,
            lines: Vec::new(),
            open_paragraph: false,
        }
    }
}

fn block_kind(tag: &Tag) -> Option<RawKind> {
    Some(match tag {
        Tag::Paragraph => RawKind::Paragraph,
        Tag::Heading { level, .. } => RawKind::Heading(*level as u8),
        Tag::BlockQuote(_) => RawKind::BlockQuote,
        Tag::CodeBlock(CodeBlockKind::Fenced(_)) => RawKind::FencedCode,
        Tag::CodeBlock(CodeBlockKind::Indented) => RawKind::IndentedCode,
        Tag::HtmlBlock => RawKind::Html,
        Tag::List(first) => RawKind::List(first.is_some()),
        Tag::Item => RawKind::Item,
        _ => return None,
    })
}

fn is_block_end(tag: &TagEnd) -> bool {
    matches!(
        tag,
        TagEnd::Paragraph
            | TagEnd::Heading(_)
            | TagEnd::BlockQuote(_)
            | TagEnd::CodeBlock
            | TagEnd::HtmlBlock
            | TagEnd::List(_)
            | TagEnd::Item
    )
}

fn close_open_paragraph(stack: &mut [Raw]) {
    if let Some(top) = stack.last_mut() {
        top.open_paragraph = false;
    }
}

fn attach(stack: &mut [Raw], roots: &mut Vec<Raw>, node: Raw) {
    match stack.last_mut() {
        Some(parent) => parent.children.push(node),
        None => roots.push(node),
    }
}

fn on_inline(window: &str, base: usize, stack: &mut [Raw], local: usize, end: usize) {
    let Some(top) = stack.last_mut() else {
        return;
    };
    match top.kind {
        RawKind::FencedCode | RawKind::IndentedCode | RawKind::Html => {
            if matches!(top.kind, RawKind::FencedCode | RawKind::IndentedCode) {
                top.code_end = Some(top.code_end.map_or(end, |e| e.max(end)));
            }
            let bytes = window.as_bytes();
            let mut start = base + local;
            while start < end {
                let stop = bytes[start - base..end - base]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(end, |i| start + i + 1);
                match top.lines.last_mut() {
                    Some(line) if bytes[line.end - base - 1] != b'\n' => line.end = stop,
                    _ => top.lines.push(Span::new(start, stop)),
                }
                start = stop;
            }
        }
        RawKind::Item => {
            if top.open_paragraph {
                if let Some(paragraph) = top.children.last_mut() {
                    paragraph.end = paragraph.end.max(end);
                }
            } else {
                let escaped = local > 0 && window.as_bytes()[local - 1] == b'\\';
                let start = base + local - usize::from(escaped);
                top.children.push(Raw::new(RawKind::Paragraph, start, end));
                top.open_paragraph = true;
            }
        }
        _ => {}
    }
}

fn raw_tree(window: &str, base: usize) -> Vec<Raw> {
    let mut roots = Vec::new();
    let mut stack: Vec<Raw> = Vec::new();
    let mut hidden = 0usize;
    for (event, range) in Parser::new_ext(window, Options::empty()).into_offset_iter() {
        let (start, end) = (base + range.start, base + range.end);
        match event {
            Event::Start(tag) => match block_kind(&tag) {
                Some(_) if hidden > 0 => hidden += 1,
                Some(kind) => {
                    close_open_paragraph(&mut stack);
                    let start = if matches!(window.as_bytes().get(range.start), Some(b'\n' | b'\r'))
                    {
                        base + next_line_start(window, range.start)
                    } else {
                        start
                    };
                    let kind = if stack.len() >= MAX_NESTING {
                        hidden = 1;
                        RawKind::NestingLimit
                    } else {
                        kind
                    };
                    stack.push(Raw::new(kind, start, end.max(start)));
                }
                None => on_inline(window, base, &mut stack, range.start, end),
            },
            Event::End(tag) if is_block_end(&tag) && hidden > 1 => hidden -= 1,
            Event::End(tag) if is_block_end(&tag) => {
                hidden = 0;
                if let Some(mut node) = stack.pop() {
                    if let (RawKind::List(_), Some(last)) = (node.kind, node.children.last()) {
                        node.end = last.end;
                    }
                    attach(&mut stack, &mut roots, node);
                }
            }
            Event::Rule => {
                close_open_paragraph(&mut stack);
                attach(&mut stack, &mut roots, Raw::new(RawKind::Rule, start, end));
            }
            _ => on_inline(window, base, &mut stack, range.start, end),
        }
    }
    while let Some(node) = stack.pop() {
        attach(&mut stack, &mut roots, node);
    }
    roots
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Mask {
    close: Option<usize>,
    end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Fix {
    Remove,
    Inert,
    Shrink(usize),
    Reset,
    Add,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Problem {
    at: usize,
    fix: Fix,
}

struct Audit {
    problems: Vec<Problem>,
    boundary: Option<Problem>,
    seen: Vec<usize>,
}

pub(crate) const SPECULATIVE_ROUNDS: usize = 8;

pub(crate) struct BlockParser<'a> {
    src: &'a str,
    pos: usize,
    window: usize,
    speculative_rounds: usize,
    masks: BTreeMap<usize, Mask>,
    inert: BTreeSet<usize>,
    no_closer_from: Option<usize>,
    ready: VecDeque<Block>,
    parsed: usize,
}

fn skip_spaces(src: &str, mut i: usize) -> usize {
    let bytes = src.as_bytes();
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        i += 1;
    }
    i
}

fn skip_prefix(src: &str, mut i: usize) -> usize {
    let bytes = src.as_bytes();
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'>') {
        i += 1;
    }
    i
}

fn last_leaf(mut node: &Raw) -> &Raw {
    while let Some(child) = node.children.last() {
        node = child;
    }
    node
}

fn trim_eol(src: &str, line: Span) -> Span {
    let bytes = src.as_bytes();
    let mut end = line.end;
    while end > line.start && matches!(bytes[end - 1], b'\n' | b'\r') {
        end -= 1;
    }
    Span::new(line.start, end)
}

impl<'a> BlockParser<'a> {
    pub(crate) fn new(src: &'a str, start: usize) -> Self {
        Self::with_settings(src, start, INITIAL_WINDOW, SPECULATIVE_ROUNDS)
    }

    pub(crate) fn with_settings(
        src: &'a str,
        start: usize,
        window: usize,
        speculative_rounds: usize,
    ) -> Self {
        Self {
            src,
            pos: start,
            window: window.max(1),
            speculative_rounds,
            masks: BTreeMap::new(),
            inert: BTreeSet::new(),
            no_closer_from: None,
            ready: VecDeque::new(),
            parsed: 0,
        }
    }

    #[cfg(test)]
    pub(crate) fn parsed_bytes(&self) -> usize {
        self.parsed
    }

    fn shadow(&self, start: usize, end: usize) -> String {
        let src = self.src.as_bytes();
        let mut bytes = src[start..end].to_vec();
        let mut set = |at: usize, byte: u8| {
            if (start..end).contains(&at) {
                bytes[at - start] = byte;
            }
        };
        let overlapping = self.masks.range(..start).next_back().into_iter();
        for (&open, mask) in overlapping.chain(self.masks.range(start..end)) {
            set(open, b'<');
            set(open + 1, b'?');
            let masked_end = mask.close.unwrap_or(mask.end).min(end);
            let from = (open + 2).max(start);
            for (q, &byte) in src.iter().enumerate().take(masked_end).skip(from) {
                if byte == b'?' || (q == open + 2 && byte == b'>') {
                    set(q, b'x');
                }
            }
            if let Some(close) = mask.close {
                set(close, b'?');
                set(close + 1, b'>');
            }
        }
        for at in start..end {
            if src[at] == b'\r' && src.get(at + 1) != Some(&b'\n') {
                set(at, b'\n');
            }
        }
        String::from_utf8(bytes).expect("masks only replace ASCII bytes with ASCII bytes")
    }

    fn find_closer(&mut self, from: usize) -> Option<usize> {
        if self.no_closer_from.is_some_and(|f| from >= f) {
            return None;
        }
        let bytes = self.src.as_bytes();
        let mut i = from;
        while i + 1 < bytes.len() {
            match bytes[i] {
                b'\\' => i += 2,
                b'$' if bytes[i + 1] == b'$' => return Some(i),
                _ => i += 1,
            }
        }
        self.no_closer_from = Some(from);
        None
    }

    fn opening(&mut self, first: usize) -> Option<Mask> {
        if !self.src[first..].starts_with("$$") {
            return None;
        }
        let close = self.find_closer(first + 2);
        let end = close.map_or(self.src.len(), |c| c + 2);
        let line_end = content_end(self.src, first);
        (end > line_end || is_blank(&self.src[end..line_end])).then_some(Mask { close, end })
    }

    fn continues_paragraph(&self, previous: &Raw, first: usize) -> bool {
        let leaf = last_leaf(previous);
        let last = leaf.end.saturating_sub(1).max(leaf.start);
        leaf.kind == RawKind::Paragraph
            && next_line_start(self.src, last) == line_start(self.src, first)
    }

    fn audit_nodes(&mut self, nodes: &[Raw], boundary: Option<usize>, audit: &mut Audit) {
        for (i, node) in nodes.iter().enumerate() {
            let first = skip_spaces(self.src, node.start);
            match node.kind {
                RawKind::Paragraph | RawKind::Heading(_) => {
                    let fix = if self.masks.contains_key(&first) {
                        audit.seen.push(first);
                        Some(Fix::Inert)
                    } else if self.inert.contains(&first) {
                        None
                    } else {
                        self.opening(first).map(|_| Fix::Add)
                    };
                    audit
                        .problems
                        .extend(fix.map(|fix| Problem { at: first, fix }));
                }
                RawKind::Html => {
                    if let Some(mask) = self.masks.get(&first).copied() {
                        audit.seen.push(first);
                        let fix = if i > 0 && self.continues_paragraph(&nodes[i - 1], first) {
                            Some(Fix::Remove)
                        } else if node.end < mask.end {
                            Some(Fix::Shrink(node.end))
                        } else if mask.close.is_none() && node.end > mask.end {
                            Some(Fix::Reset)
                        } else {
                            None
                        };
                        if let Some(fix) = fix {
                            let problem = Problem { at: first, fix };
                            audit.problems.push(problem);
                            if boundary == Some(i) && fix == Fix::Remove {
                                audit.boundary = Some(problem);
                            }
                        }
                    }
                }
                _ => {}
            }
            self.audit_nodes(&node.children, None, audit);
        }
    }

    fn audit(&mut self, roots: &[Raw], complete: usize, end: usize) -> Audit {
        let mut audit = Audit {
            problems: Vec::new(),
            boundary: None,
            seen: Vec::new(),
        };
        self.audit_nodes(roots, Some(complete), &mut audit);
        audit.seen.sort_unstable();
        for &at in self.masks.range(self.pos..end).map(|(at, _)| at) {
            if audit.seen.binary_search(&at).is_err() {
                audit.problems.push(Problem {
                    at,
                    fix: Fix::Remove,
                });
            }
        }
        audit.problems.sort_unstable();
        audit
    }

    fn masked_region_contains(&self, at: usize) -> bool {
        self.masks
            .range(..at)
            .next_back()
            .is_some_and(|(_, mask)| mask.end > at)
    }

    fn insert_mask(&mut self, at: usize, mask: Mask) {
        let inside: Vec<usize> = self
            .masks
            .range(at + 1..mask.end)
            .map(|(&k, _)| k)
            .collect();
        for k in inside {
            self.masks.remove(&k);
        }
        self.masks.insert(at, mask);
    }

    fn apply(&mut self, problem: Problem) -> bool {
        let applied = self.change(problem);
        if applied {
            self.inert.split_off(&(problem.at + 1));
        }
        applied
    }

    fn change(&mut self, problem: Problem) -> bool {
        match problem.fix {
            Fix::Remove => self.masks.remove(&problem.at).is_some(),
            Fix::Inert => {
                self.masks.remove(&problem.at);
                self.inert.insert(problem.at)
            }
            Fix::Shrink(end) => match self.masks.get_mut(&problem.at) {
                Some(mask) => {
                    mask.close = None;
                    mask.end = end;
                    true
                }
                None => false,
            },
            Fix::Reset | Fix::Add => {
                if problem.fix == Fix::Add
                    && (self.masks.contains_key(&problem.at)
                        || self.masked_region_contains(problem.at))
                {
                    return false;
                }
                match self.opening(problem.at) {
                    Some(mask) => {
                        self.insert_mask(problem.at, mask);
                        true
                    }
                    None => false,
                }
            }
        }
    }

    fn speculate_chain(&mut self, mut at: usize) {
        while let Some(close) = self.masks.get(&at).and_then(|mask| mask.close) {
            let line = next_line_start(self.src, close);
            let next = skip_prefix(self.src, line);
            if next >= content_end(self.src, line)
                || self.masks.contains_key(&next)
                || self.masked_region_contains(next)
            {
                return;
            }
            match self.opening(next) {
                Some(mask) => self.insert_mask(next, mask),
                None => return,
            }
            at = next;
        }
    }

    fn settle(&mut self, roots: &[Raw], complete: usize, end: usize, round: usize) -> bool {
        let audit = self.audit(roots, complete, end);
        if round < self.speculative_rounds {
            let mut changed = false;
            for problem in audit.problems.iter().filter(|p| p.fix != Fix::Add) {
                changed |= self.apply(*problem);
            }
            for problem in audit.problems.iter().filter(|p| p.fix == Fix::Add) {
                if self.apply(*problem) {
                    changed = true;
                    self.speculate_chain(problem.at);
                }
            }
            if changed {
                return true;
            }
        }
        let settled_end = roots
            .get(complete)
            .map_or(end, |next| line_start(self.src, next.start));
        let first = audit
            .problems
            .iter()
            .copied()
            .filter(|p| p.at < settled_end)
            .chain(audit.boundary)
            .min();
        first.is_some_and(|problem| self.apply(problem))
    }

    fn window_end(&self) -> usize {
        let target = self.pos.saturating_add(self.window);
        if target >= self.src.len() {
            self.src.len()
        } else {
            next_line_start(self.src, target)
        }
    }

    fn fill(&mut self) {
        let mut round = 0;
        loop {
            let end = self.window_end();
            let shadow = self.shadow(self.pos, end);
            self.parsed += shadow.len();
            let roots = raw_tree(&shadow, self.pos);
            let at_eof = end == self.src.len();
            let complete = if at_eof {
                roots.len()
            } else {
                roots.len().saturating_sub(1)
            };
            if complete == 0 && !at_eof {
                self.window = self.window.saturating_mul(2);
                continue;
            }
            if self.settle(&roots, complete, end, round) {
                round += 1;
                continue;
            }
            let upto = roots
                .get(complete)
                .map_or(self.src.len(), |next| line_start(self.src, next.start));
            self.commit(&roots[..complete], upto);
            return;
        }
    }

    fn commit(&mut self, roots: &[Raw], upto: usize) {
        for root in roots {
            let start = line_start(self.src, root.start).max(self.pos);
            self.holes(self.pos, start);
            let last = root.end.saturating_sub(1).max(root.start);
            let end = next_line_start(self.src, last).max(start);
            let mut block = self.convert(root, 0, 0);
            block.span = Span::new(start, end);
            self.ready.push_back(block);
            self.pos = end;
        }
        let mut upto = upto;
        while upto > self.pos && upto < self.src.len() {
            let previous = line_start(self.src, upto - 1);
            if is_blank(&self.src[previous..upto]) {
                break;
            }
            upto = previous;
        }
        if upto > self.pos {
            self.holes(self.pos, upto);
            self.pos = upto;
        }
    }

    fn holes(&mut self, from: usize, to: usize) {
        let mut run: Option<Span> = None;
        for (line, next) in lines(self.src, from, to) {
            if is_blank(&self.src[line..next]) {
                if let Some(span) = run.take() {
                    self.ready.push_back(leaf(span, BlockKind::LinkDefinitions));
                }
            } else {
                run = Some(Span::new(run.map_or(line, |r| r.start), next));
            }
        }
        if let Some(span) = run {
            self.ready.push_back(leaf(span, BlockKind::LinkDefinitions));
        }
    }

    fn convert(&self, raw: &Raw, items: usize, quotes: usize) -> Block {
        let src = self.src;
        let span = Span::new(raw.start, raw.end);
        let children = |items, quotes| -> Vec<Block> {
            raw.children
                .iter()
                .map(|c| self.convert(c, items, quotes))
                .collect()
        };
        match raw.kind {
            RawKind::Paragraph => paragraph(src, raw.start, raw.start, raw.end, quotes, false),
            RawKind::Heading(level) => heading(src, raw, level, quotes),
            RawKind::BlockQuote => Block {
                children: children(items, quotes + 1),
                ..leaf(span, BlockKind::BlockQuote)
            },
            RawKind::List(ordered) => Block {
                children: children(items, quotes),
                ..leaf(span, BlockKind::List { ordered })
            },
            RawKind::Item => self.item(raw, items, quotes),
            RawKind::FencedCode => fenced(src, raw),
            RawKind::IndentedCode => {
                let start = raw.lines.first().map_or(raw.start, |line| line.start);
                leaf(
                    span,
                    BlockKind::IndentedCode {
                        content: code_content(src, raw, start),
                    },
                )
            }
            RawKind::Html => match self.masks.get(&skip_spaces(src, raw.start)) {
                Some(mask) => {
                    let open = skip_spaces(src, raw.start);
                    let closed = mask.close;
                    let start = open + 2;
                    let end = closed.unwrap_or(raw.end).max(start);
                    let lines = raw
                        .lines
                        .iter()
                        .map(|&line| trim_eol(src, line))
                        .map(|line| {
                            Span::new(line.start.clamp(start, end), line.end.clamp(start, end))
                        })
                        .collect();
                    leaf(
                        span,
                        BlockKind::DisplayMath {
                            content: Content {
                                span: Span::new(start, end),
                                lines,
                            },
                            closed: closed.is_some(),
                        },
                    )
                }
                None => leaf(span, BlockKind::Html),
            },
            RawKind::Rule => leaf(span, BlockKind::ThematicBreak),
            RawKind::NestingLimit => leaf(span, BlockKind::NestingLimit),
        }
    }

    fn item(&self, raw: &Raw, items: usize, quotes: usize) -> Block {
        let src = self.src;
        let marker_start = skip_spaces(src, raw.start);
        let bytes = src.as_bytes();
        let mut digits = marker_start;
        while digits < bytes.len() && bytes[digits].is_ascii_digit() {
            digits += 1;
        }
        let marker_end = (digits + 1).min(bytes.len());
        let task = raw
            .children
            .first()
            .filter(|c| c.kind == RawKind::Paragraph)
            .and_then(|p| checkbox(src, p.start));
        let children = raw
            .children
            .iter()
            .enumerate()
            .map(|(i, child)| match (i, task) {
                (0, Some(task)) => {
                    paragraph(src, child.start, task.checkbox.end, child.end, quotes, true)
                }
                _ => self.convert(child, items + 1, quotes),
            })
            .collect();
        Block {
            children,
            ..leaf(
                Span::new(raw.start, raw.end),
                BlockKind::ListItem(ListItem {
                    depth: items,
                    marker: Span::new(marker_start, marker_end),
                    task,
                }),
            )
        }
    }
}

impl Iterator for BlockParser<'_> {
    type Item = Block;

    fn next(&mut self) -> Option<Block> {
        loop {
            if let Some(block) = self.ready.pop_front() {
                return Some(block);
            }
            if self.pos >= self.src.len() {
                return None;
            }
            self.fill();
        }
    }
}

fn leaf(span: Span, kind: BlockKind) -> Block {
    Block {
        span,
        kind,
        children: Vec::new(),
        inlines: Vec::new(),
    }
}

fn checkbox(src: &str, start: usize) -> Option<Task> {
    let state = match src.get(start..start + 3)? {
        "[ ]" => TaskState::Open,
        "[x]" | "[X]" => TaskState::Done,
        "[-]" => TaskState::Cancelled,
        _ => return None,
    };
    match src.as_bytes().get(start + 3) {
        None | Some(b' ' | b'\t' | b'\r' | b'\n') => Some(Task {
            state,
            checkbox: Span::new(start, start + 3),
        }),
        _ => None,
    }
}

fn segments(src: &str, start: usize, end: usize, quotes: usize) -> Vec<Span> {
    let bytes = src.as_bytes();
    lines(src, start, end)
        .enumerate()
        .map(|(i, (line, _))| {
            let stop = content_end(src, line).min(end);
            let mut j = line;
            if i > 0 {
                let mut remaining = quotes;
                loop {
                    j = skip_spaces(src, j);
                    if remaining > 0 && j < stop && bytes[j] == b'>' {
                        j += 1;
                        remaining -= 1;
                    } else {
                        break;
                    }
                }
            }
            Span::new(j.min(stop), stop)
        })
        .collect()
}

fn paragraph(
    src: &str,
    start: usize,
    text: usize,
    end: usize,
    quotes: usize,
    tokens: bool,
) -> Block {
    let last = end.saturating_sub(1).max(start);
    let span = Span::new(start, next_line_start(src, last).max(start));
    let text_end = content_end(src, last).max(text);
    Block {
        inlines: inline::scan(src, &segments(src, text, text_end, quotes), tokens),
        ..leaf(span, BlockKind::Paragraph)
    }
}

fn heading(src: &str, raw: &Raw, level: u8, quotes: usize) -> Block {
    let span = Span::new(raw.start, raw.end);
    let last = raw.end.saturating_sub(1).max(raw.start);
    let underline = line_start(src, last);
    let bytes = src.as_bytes();
    let (start, mut end) = if underline > raw.start {
        (raw.start, content_end(src, underline - 1))
    } else {
        let mut j = skip_spaces(src, raw.start);
        while j < bytes.len() && bytes[j] == b'#' {
            j += 1;
        }
        let start = skip_spaces(src, j).min(content_end(src, raw.start));
        let mut end = content_end(src, raw.start);
        while end > start && matches!(bytes[end - 1], b' ' | b'\t') {
            end -= 1;
        }
        let mut hashes = end;
        while hashes > start && bytes[hashes - 1] == b'#' {
            hashes -= 1;
        }
        if hashes < end && (hashes == start || matches!(bytes[hashes - 1], b' ' | b'\t')) {
            end = hashes;
        }
        (start, end)
    };
    while end > start && matches!(bytes[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    let lines = segments(src, start, end, quotes);
    Block {
        inlines: inline::scan(src, &lines, false),
        ..leaf(
            span,
            BlockKind::Heading {
                level,
                content: Content {
                    span: Span::new(start, end),
                    lines,
                },
            },
        )
    }
}

fn fenced(src: &str, raw: &Raw) -> Block {
    let bytes = src.as_bytes();
    let open = skip_spaces(src, raw.start);
    let fence = bytes.get(open).copied().unwrap_or(b'`');
    let mut j = open;
    while j < bytes.len() && bytes[j] == fence {
        j += 1;
    }
    let info_start = skip_spaces(src, j);
    let mut info_end = content_end(src, raw.start).max(info_start);
    while info_end > info_start && matches!(bytes[info_end - 1], b' ' | b'\t') {
        info_end -= 1;
    }
    let info = (info_end > info_start).then(|| Span::new(info_start, info_end));
    let content_start = next_line_start(src, raw.start).min(raw.end);
    let end = if content_end(src, raw.end) == raw.end {
        next_line_start(src, raw.end)
    } else {
        raw.end
    };
    leaf(
        Span::new(raw.start, end),
        BlockKind::FencedCode {
            info,
            content: code_content(src, raw, content_start),
        },
    )
}

fn code_content(src: &str, raw: &Raw, start: usize) -> Content {
    let end = raw.code_end.unwrap_or(start).max(start);
    Content {
        span: Span::new(start, end),
        lines: raw.lines.iter().map(|&line| trim_eol(src, line)).collect(),
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::BlockParser;

    const FRAGMENTS: &[&str] = &[
        "$$", "$$", "$", "\\", "`", "```", "~~~", "---", "- ", "- [ ] ", "1. ", "2) ", "> ", ">",
        "<?", "?>", "?", "<div>", "[a]: /u", "\"t\"", "#", "# ", "a", "b c", "    ", "\t", " ",
        "\n", "\n", "\n", "\n\n", "\r\n", "\r", "é", "> $$", "- $$", "  $$", "$$ x $$", "$$\n",
    ];

    fn sequential(text: &str) -> Vec<crate::Block> {
        BlockParser::with_settings(text, 0, usize::MAX, 0).collect()
    }

    fn blocks(text: &str, window: usize) -> Vec<crate::Block> {
        BlockParser::with_settings(text, 0, window, super::SPECULATIVE_ROUNDS).collect()
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 3000, failure_persistence: None, ..ProptestConfig::default() })]

        #[test]
        fn window_size_does_not_change_the_result(
            parts in prop::collection::vec(prop::sample::select(FRAGMENTS), 0..60),
            window in 1usize..48,
        ) {
            let text = parts.concat();
            prop_assert_eq!(blocks(&text, window), blocks(&text, usize::MAX));
        }

        #[test]
        fn speculative_masking_matches_sequential_masking(
            parts in prop::collection::vec(prop::sample::select(FRAGMENTS), 0..60),
            window in 1usize..48,
        ) {
            let text = parts.concat();
            prop_assert_eq!(blocks(&text, window), sequential(&text));
        }

        #[test]
        fn fallback_after_few_speculative_rounds_matches_sequential_masking(
            parts in prop::collection::vec(prop::sample::select(FRAGMENTS), 0..60),
            window in 1usize..48,
            rounds in 1usize..4,
        ) {
            let text = parts.concat();
            let mixed: Vec<crate::Block> = BlockParser::with_settings(&text, 0, window, rounds).collect();
            prop_assert_eq!(mixed, sequential(&text));
        }
    }

    const DENSE_MATH: &[(&str, usize)] = &[
        ("- $$\n  x = 1\n  $$\n", 800),
        ("> $$\n> x = 1\n> $$\n>\n", 800),
        ("> $$\n", 20000),
        ("$$\nx = 1\n$$\n", 8000),
        ("$$\n", 200000),
    ];

    #[test]
    fn dense_display_math_parses_in_linear_work() {
        for &(unit, count) in DENSE_MATH {
            for scale in [1, 3] {
                let text = unit.repeat(count * scale);
                let mut parser = BlockParser::new(&text, 0);
                let blocks = parser.by_ref().count();
                assert!(blocks >= 1);
                assert!(
                    (text.len()..=6 * text.len()).contains(&parser.parsed_bytes()),
                    "{unit:?} x{}: fed {} bytes to pulldown-cmark for {} bytes of input",
                    count * scale,
                    parser.parsed_bytes(),
                    text.len()
                );
            }
        }
    }

    #[test]
    fn speculation_matches_sequential_masking_on_chains() {
        for &(unit, _) in DENSE_MATH {
            let text = unit.repeat(40);
            assert_eq!(blocks(&text, 64), sequential(&text), "{unit:?}");
        }
    }

    #[test]
    fn tiny_windows_handle_restarts_inside_one_root() {
        let text = "- $$\n  a\n  $$\n- $$\n  b ?> c\n- x\n  $$\n\n$$\nz\n";
        for window in 1..text.len() + 2 {
            assert_eq!(
                blocks(text, window),
                blocks(text, usize::MAX),
                "window {window}"
            );
        }
    }

    #[test]
    fn tiny_windows_keep_definitions_with_the_paragraph_they_open() {
        let text = "x\n\n[a]: /u\n[b]: /v\n2) y\n\nz\n";
        let whole = blocks(text, usize::MAX);
        assert_eq!(whole.len(), 4);
        assert_eq!(whole[2].kind, crate::BlockKind::Paragraph);
        for window in 1..text.len() + 2 {
            assert_eq!(
                blocks(text, window),
                blocks(text, usize::MAX),
                "window {window}"
            );
        }
    }
}
