use std::collections::{BTreeMap, VecDeque};

use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};

use crate::inline;
use crate::lines::{content_end, is_blank, line_start, lines, next_line_start};
use crate::model::{Block, BlockKind, ListItem, Span, Task, TaskState};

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
        RawKind::FencedCode | RawKind::IndentedCode => {
            top.code_end = Some(top.code_end.map_or(end, |e| e.max(end)));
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
            Event::Rule if hidden > 0 => {}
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

#[derive(Clone, Copy, Debug)]
struct Mask {
    close: Option<usize>,
    end: usize,
}

pub(crate) struct BlockParser<'a> {
    src: &'a str,
    pos: usize,
    base_window: usize,
    window: usize,
    masks: BTreeMap<usize, Mask>,
    no_closer_from: Option<usize>,
    ready: VecDeque<Block>,
}

fn skip_spaces(src: &str, mut i: usize) -> usize {
    let bytes = src.as_bytes();
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        i += 1;
    }
    i
}

impl<'a> BlockParser<'a> {
    pub(crate) fn new(src: &'a str, start: usize) -> Self {
        Self::with_window(src, start, INITIAL_WINDOW)
    }

    fn with_window(src: &'a str, start: usize, window: usize) -> Self {
        Self {
            src,
            pos: start,
            base_window: window,
            window,
            masks: BTreeMap::new(),
            no_closer_from: None,
            ready: VecDeque::new(),
        }
    }

    fn shadow(&self, start: usize, end: usize) -> String {
        let bytes = self.src.as_bytes();
        let mut edits: Vec<(usize, &'static str)> = Vec::new();
        let overlapping = self.masks.range(..start).next_back().into_iter();
        for (&open, mask) in overlapping.chain(self.masks.range(start..end)) {
            if mask.end <= start {
                continue;
            }
            let masked_end = mask.close.unwrap_or(mask.end).min(end);
            if open >= start {
                edits.push((open, "<"));
                edits.push((open + 1, "?"));
            }
            let from = (open + 2).max(start);
            for (q, &byte) in bytes.iter().enumerate().take(masked_end).skip(from) {
                if byte == b'?' || (q == open + 2 && byte == b'>') {
                    edits.push((q, "x"));
                }
            }
            if let Some(close) = mask.close.filter(|&c| c >= start && c + 2 <= end) {
                edits.push((close, "?"));
                edits.push((close + 1, ">"));
            }
        }
        for at in start..end {
            if bytes[at] == b'\r' && bytes.get(at + 1) != Some(&b'\n') {
                edits.push((at, "\n"));
            }
        }
        edits.sort_unstable_by_key(|&(at, _)| at);
        let mut out = String::with_capacity(end - start);
        let mut cursor = start;
        for (at, replacement) in edits {
            debug_assert!(at >= cursor, "mask edits are disjoint");
            if at < cursor {
                continue;
            }
            out.push_str(&self.src[cursor..at]);
            out.push_str(replacement);
            cursor = at + 1;
        }
        out.push_str(&self.src[cursor..end]);
        out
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

    fn needs_restart(&mut self, node: &Raw) -> bool {
        let first = skip_spaces(self.src, node.start);
        match node.kind {
            RawKind::Paragraph | RawKind::Heading(_)
                if self.src[first..].starts_with("$$") && !self.masks.contains_key(&first) =>
            {
                let close = self.find_closer(first + 2);
                let end = close.map_or(self.src.len(), |c| c + 2);
                let line_end = content_end(self.src, first);
                if end > line_end || is_blank(&self.src[end..line_end]) {
                    self.masks.insert(first, Mask { close, end });
                    return true;
                }
            }
            RawKind::Html => {
                if let Some(mask) = self.masks.get_mut(&first)
                    && node.end < mask.end
                {
                    mask.close = None;
                    mask.end = node.end;
                    return true;
                }
            }
            _ => {}
        }
        node.children.iter().any(|child| self.needs_restart(child))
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
        loop {
            let end = self.window_end();
            let shadow = self.shadow(self.pos, end);
            let roots = raw_tree(&shadow, self.pos);
            let at_eof = end == self.src.len();
            let complete = if at_eof {
                roots.len()
            } else {
                roots.len().saturating_sub(1)
            };
            if let Some(i) = (0..complete).find(|&i| self.needs_restart(&roots[i])) {
                let restart = line_start(self.src, roots[i].start);
                self.commit(&roots[..i], restart);
                self.window = (self.base_window / 16).max(1);
                if self.ready.is_empty() {
                    continue;
                }
                return;
            }
            if complete == 0 && !at_eof {
                self.window = self.window.saturating_mul(2);
                continue;
            }
            let upto = roots
                .get(complete)
                .map_or(self.src.len(), |next| line_start(self.src, next.start));
            self.commit(&roots[..complete], upto);
            self.window = self.window.max(self.base_window);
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
            RawKind::IndentedCode => leaf(span, BlockKind::IndentedCode),
            RawKind::Html => match self.masks.get(&skip_spaces(src, raw.start)) {
                Some(mask) => {
                    let open = skip_spaces(src, raw.start);
                    let closed = mask.close.filter(|&c| c + 2 <= raw.end);
                    let content = Span::new(open + 2, closed.unwrap_or(raw.end).max(open + 2));
                    leaf(
                        span,
                        BlockKind::DisplayMath {
                            content,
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
    let content = Span::new(start, end);
    Block {
        inlines: inline::scan(src, &segments(src, start, end, quotes), false),
        ..leaf(span, BlockKind::Heading { level, content })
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
    let content_end = raw.code_end.unwrap_or(content_start).max(content_start);
    leaf(
        Span::new(raw.start, raw.end),
        BlockKind::FencedCode {
            info,
            content: Span::new(content_start, content_end),
        },
    )
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::BlockParser;

    const FRAGMENTS: &[&str] = &[
        "$$", "$$", "$", "\\", "`", "```", "~~~", "---", "- ", "- [ ] ", "1. ", "2) ", "> ", ">",
        "<?", "?>", "?", "<div>", "[a]: /u", "\"t\"", "#", "# ", "a", "b c", "    ", "\t", " ",
        "\n", "\n", "\n", "\n\n", "\r\n", "\r", "é",
    ];

    fn blocks(text: &str, window: usize) -> Vec<crate::Block> {
        BlockParser::with_window(text, 0, window).collect()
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
