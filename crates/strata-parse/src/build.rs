use crate::block::{Event, State, advance};
use crate::counted::Counted;
use crate::defs::definition_lines;
use crate::inline;
use crate::lines::{content_end, line_start, next_line_start};
use crate::model::{
    Block, BlockKind, BlockNode, Content, Inline, LineSpan, ListItem, Span, Task, TaskState,
};

#[cfg(test)]
thread_local! {
    static LINES_STEPPED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn lines_stepped() -> usize {
    LINES_STEPPED.with(std::cell::Cell::get)
}

pub(crate) struct Top {
    pub(crate) block: Block,
    pub(crate) resume: bool,
}

struct Line {
    text: Span,
    end: usize,
}

enum Kind {
    Quote,
    List(bool),
    Item {
        marker: Span,
        task: Option<Task>,
        last: usize,
    },
    Paragraph(Vec<Line>),
    Fence {
        info: Option<Span>,
        content: usize,
        lines: Vec<LineSpan>,
        last: Option<usize>,
    },
    Indented {
        lines: Vec<LineSpan>,
        blanks: Vec<LineSpan>,
        last: usize,
    },
    Math {
        lines: Vec<LineSpan>,
        close: Option<usize>,
    },
    Html,
}

struct OpenNode {
    kind: Kind,
    index: Option<usize>,
    start: usize,
    end: usize,
    first_child: Option<usize>,
    last_child: Option<usize>,
    resume: bool,
}

struct Builder<'a> {
    src: &'a str,
    stack: Counted<OpenNode>,
    nodes: Counted<BlockNode>,
    out: Vec<Top>,
    line: usize,
    text_end: usize,
    end: usize,
    prev_end: usize,
    resume: bool,
    item_depth: usize,
}

#[cfg(test)]
thread_local! {
    pub(crate) static PARAGRAPH_TEXTS: std::cell::RefCell<Vec<String>> =
        const { std::cell::RefCell::new(Vec::new()) };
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

fn trim_end(src: &str, span: Span) -> Span {
    let b = src.as_bytes();
    let mut end = span.end;
    while end > span.start && matches!(b[end - 1], b' ' | b'\t') {
        end -= 1;
    }
    Span::new(span.start, end)
}

impl Builder<'_> {
    fn link_child(&mut self, child_idx: usize) {
        if let Some(parent) = self.stack.last_mut() {
            if let Some(prev) = parent.last_child {
                self.nodes[prev].next_sibling = Some(child_idx);
            } else {
                parent.first_child = Some(child_idx);
                if let Some(p_idx) = parent.index {
                    self.nodes[p_idx].first_child = Some(child_idx);
                }
            }
            parent.last_child = Some(child_idx);
        }
    }

    fn open_container(&mut self, kind: Kind, placeholder: BlockKind, start: usize) {
        let resume = self.stack.is_empty() && self.resume;
        let parent = self.stack.last().and_then(|n| n.index);
        let idx = self.nodes.len();
        self.nodes.push(BlockNode {
            span: Span::new(start, self.end),
            kind: placeholder,
            parent,
            first_child: None,
            next_sibling: None,
            inlines: Vec::new(),
        });
        self.link_child(idx);
        self.stack.push(OpenNode {
            kind,
            index: Some(idx),
            start,
            end: self.end,
            first_child: None,
            last_child: None,
            resume,
        });
    }

    fn open_leaf(&mut self, kind: Kind, start: usize) {
        let resume = self.stack.is_empty() && self.resume;
        self.stack.push(OpenNode {
            kind,
            index: None,
            start,
            end: self.end,
            first_child: None,
            last_child: None,
            resume,
        });
    }

    fn attach_leaf(&mut self, span: Span, kind: BlockKind, inlines: Vec<Inline>, resume: bool) {
        if self.stack.is_empty() {
            let snapped = Span::new(line_start(self.src, span.start), span.end);
            let block = Block::from_single(BlockNode {
                span: snapped,
                kind,
                parent: None,
                first_child: None,
                next_sibling: None,
                inlines,
            });
            self.out.push(Top { block, resume });
        } else {
            let parent = self.stack.last().and_then(|n| n.index);
            let idx = self.nodes.len();
            self.nodes.push(BlockNode {
                span,
                kind,
                parent,
                first_child: None,
                next_sibling: None,
                inlines,
            });
            self.link_child(idx);
        }
    }

    fn emit_leaf(&mut self, span: Span, kind: BlockKind, inlines: Vec<Inline>) {
        let resume = self.stack.is_empty() && self.resume;
        self.attach_leaf(span, kind, inlines, resume);
    }

    fn top(&mut self) -> Option<&mut OpenNode> {
        self.stack.last_mut()
    }

    fn apply(&mut self, event: Event) {
        let at = |p: usize| self.line + p;
        match event {
            Event::Close => self.close(),
            Event::Quote(p) => self.open_container(Kind::Quote, BlockKind::BlockQuote, at(p)),
            Event::List(p, ordered) => {
                self.open_container(Kind::List(ordered), BlockKind::List { ordered }, at(p));
            }
            Event::Item(p, m, q) => {
                let last = self.end;
                let marker = Span::new(at(m), at(q));
                let depth = self.item_depth;
                self.item_depth += 1;
                self.open_container(
                    Kind::Item {
                        marker,
                        task: None,
                        last,
                    },
                    BlockKind::ListItem(ListItem {
                        depth,
                        marker,
                        task: None,
                    }),
                    at(p),
                );
            }
            Event::Para(p, q) => {
                let line = Line {
                    text: Span::new(at(p), at(q)),
                    end: self.end,
                };
                self.open_leaf(Kind::Paragraph(vec![line]), at(p));
            }
            Event::ParaLine(p, q) => {
                let (text, end) = (Span::new(at(p), at(q)), self.end);
                if let Some(OpenNode {
                    kind: Kind::Paragraph(lines),
                    ..
                }) = self.top()
                {
                    lines.push(Line { text, end });
                }
            }
            Event::Setext(level) => {
                if let Some(node) = self.stack.pop() {
                    self.paragraph(node, Some(level));
                }
            }
            Event::Atx(p, level, s, e) => {
                let content = Span::new(at(s), at(e).max(at(s)));
                let inlines = inline::scan(self.src, &[content], false);
                self.emit_leaf(
                    Span::new(at(p), self.end),
                    BlockKind::Heading {
                        level,
                        content: Content {
                            span: content,
                            lines: if content.start < content.end {
                                vec![LineSpan::from_span(content)]
                            } else {
                                Vec::new()
                            },
                        },
                    },
                    inlines,
                );
            }
            Event::Rule(p) => self.emit_leaf(
                Span::new(at(p), self.end),
                BlockKind::ThematicBreak,
                Vec::new(),
            ),
            Event::Fence(p, info) => {
                let info = info.map(|(s, e)| Span::new(at(s), at(e)));
                let content = self.end;
                self.open_leaf(
                    Kind::Fence {
                        info,
                        content,
                        lines: Vec::new(),
                        last: None,
                    },
                    at(p),
                );
            }
            Event::Code(p, q, leftover, shallow_blank) => {
                let span = self.code_line(LineSpan::new(at(p), at(q).max(at(p)), leftover));
                let end = self.end;
                let bytes = &self.src.as_bytes()[span.start..span.end];
                let blank = bytes.iter().all(|&c| c == b' ' || c == b'\t');
                let dropped = shallow_blank && end == self.text_end;
                match self.top() {
                    Some(OpenNode {
                        kind: Kind::Fence { lines, last, .. },
                        ..
                    }) => {
                        if !dropped {
                            lines.push(span);
                            *last = Some(end);
                        }
                    }
                    Some(OpenNode {
                        kind:
                            Kind::Indented {
                                lines,
                                blanks,
                                last,
                            },
                        ..
                    }) => {
                        if blank {
                            blanks.push(span);
                        } else {
                            lines.append(blanks);
                            lines.push(span);
                            *last = end;
                        }
                    }
                    _ => {}
                }
            }
            Event::Blank => {
                let span = self.code_line(LineSpan::new(self.text_end, self.text_end, 0));
                if let Some(OpenNode {
                    kind: Kind::Indented { blanks, .. },
                    ..
                }) = self.top()
                {
                    blanks.push(span);
                }
            }
            Event::FenceEnd | Event::HtmlEnd => self.close_line(),
            Event::Indented(p, q, leftover) => {
                let span = LineSpan::new(at(p), at(q).max(at(p)), leftover);
                let last = self.end;
                self.open_leaf(
                    Kind::Indented {
                        lines: vec![span],
                        blanks: Vec::new(),
                        last,
                    },
                    at(p),
                );
            }
            Event::Math(p) => self.open_leaf(
                Kind::Math {
                    lines: Vec::new(),
                    close: None,
                },
                at(p),
            ),
            Event::MathLine(p, q, leftover) => {
                let span = LineSpan::new(at(p), at(q).max(at(p)), leftover);
                if let Some(OpenNode {
                    kind: Kind::Math { lines, .. },
                    ..
                }) = self.top()
                {
                    lines.push(span);
                }
            }
            Event::MathEnd(p) => {
                let close = at(p);
                if let Some(OpenNode {
                    kind: Kind::Math { close: c, .. },
                    ..
                }) = self.top()
                {
                    *c = Some(close);
                }
                self.close_line();
            }
            Event::Html(p) => self.open_leaf(Kind::Html, at(p)),
        }
    }

    fn code_line(&self, span: LineSpan) -> LineSpan {
        if span.start == span.end && span.end == self.text_end && self.end == self.text_end + 2 {
            LineSpan::new(span.end + 1, span.end + 1, span.leftover)
        } else {
            span
        }
    }

    fn close_line(&mut self) {
        let end = self.end;
        if let Some(node) = self.top() {
            node.end = end;
        }
        self.close();
    }

    fn close(&mut self) {
        let Some(node) = self.stack.pop() else {
            return;
        };
        let stop = node.end.max(self.prev_end);
        let span = Span::new(node.start, stop);
        match node.kind {
            Kind::Paragraph(_) => self.paragraph(node, None),
            Kind::Quote => {
                if let Some(idx) = node.index {
                    let final_span = if self.stack.is_empty() {
                        Span::new(line_start(self.src, span.start), span.end)
                    } else {
                        span
                    };
                    self.nodes[idx].span = final_span;
                    if self.stack.is_empty() {
                        let nodes = std::mem::take(&mut self.nodes);
                        self.out.push(Top {
                            block: Block::from_nodes(nodes.into_vec()),
                            resume: node.resume,
                        });
                    }
                }
            }
            Kind::List(ordered) => {
                if let Some(idx) = node.index {
                    let end = node.last_child.map_or(span.end, |c| self.nodes[c].span.end);
                    let start = if self.stack.is_empty() {
                        line_start(self.src, span.start)
                    } else {
                        span.start
                    };
                    self.nodes[idx].span = Span::new(start, end);
                    self.nodes[idx].kind = BlockKind::List { ordered };
                    if self.stack.is_empty() {
                        let nodes = std::mem::take(&mut self.nodes);
                        self.out.push(Top {
                            block: Block::from_nodes(nodes.into_vec()),
                            resume: node.resume,
                        });
                    }
                }
            }
            Kind::Item { marker, task, last } => {
                self.item_depth -= 1;
                if let Some(idx) = node.index {
                    let end = node
                        .last_child
                        .map_or(last, |c| self.nodes[c].span.end.max(last));
                    let start = if self.stack.is_empty() {
                        line_start(self.src, span.start)
                    } else {
                        span.start
                    };
                    self.nodes[idx].span = Span::new(start, end);
                    self.nodes[idx].kind = BlockKind::ListItem(ListItem {
                        depth: self.item_depth,
                        marker,
                        task,
                    });
                    if self.stack.is_empty() {
                        let nodes = std::mem::take(&mut self.nodes);
                        self.out.push(Top {
                            block: Block::from_nodes(nodes.into_vec()),
                            resume: node.resume,
                        });
                    }
                }
            }
            Kind::Fence {
                info,
                content,
                lines,
                last,
            } => {
                self.attach_leaf(
                    span,
                    BlockKind::FencedCode {
                        info,
                        content: Content {
                            span: Span::new(content, last.unwrap_or(content).max(content)),
                            lines,
                        },
                    },
                    Vec::new(),
                    node.resume,
                );
            }
            Kind::Indented { lines, last, .. } => {
                let start = lines.first().map_or(span.start, |l| l.start);
                self.attach_leaf(
                    Span::new(span.start, last),
                    BlockKind::IndentedCode {
                        content: Content {
                            span: Span::new(start, last),
                            lines,
                        },
                    },
                    Vec::new(),
                    node.resume,
                );
            }
            Kind::Math { lines, close } => {
                let start = lines.first().map_or(span.start, |l| l.start);
                let end = close.unwrap_or_else(|| lines.last().map_or(start, |l| l.end));
                self.attach_leaf(
                    span,
                    BlockKind::DisplayMath {
                        content: Content {
                            span: Span::new(start, end.max(start)),
                            lines,
                        },
                        closed: close.is_some(),
                    },
                    Vec::new(),
                    node.resume,
                );
            }
            Kind::Html => self.attach_leaf(span, BlockKind::Html, Vec::new(), node.resume),
        }
    }

    fn paragraph(&mut self, node: OpenNode, setext: Option<u8>) {
        let Kind::Paragraph(lines) = node.kind else {
            return;
        };
        let src = self.src;
        let defs = definition_lines(
            lines
                .iter()
                .map(|l| &src.as_bytes()[l.text.start..l.text.end]),
        );
        let mut resume = node.resume;
        if defs > 0 {
            let end = lines[defs - 1].end;
            match self.stack.last_mut() {
                None => {
                    let span = Span::new(node.start, end);
                    self.attach_leaf(span, BlockKind::LinkDefinitions, Vec::new(), resume);
                }
                Some(OpenNode {
                    kind: Kind::Item { last, .. },
                    ..
                }) => *last = (*last).max(end),
                Some(_) => {}
            }
            resume = false;
        }
        let Some(first) = lines.get(defs) else {
            return;
        };
        let start = first.text.start;
        let rest = &lines[defs..];
        let stop = node.end.max(self.prev_end);
        let end = match setext {
            Some(_) => self.end,
            None => rest.last().map_or(stop, |l| l.end),
        };
        let span = Span::new(start, end);
        match setext {
            Some(level) => {
                let mut segments: Vec<Span> = rest.iter().map(|l| l.text).collect();
                if let Some(last) = segments.last_mut() {
                    *last = trim_end(src, *last);
                }
                let content = Span::new(start, segments.last().map_or(start, |l| l.end));
                let inlines = inline::scan(src, &segments, false);
                let line_spans = segments.into_iter().map(LineSpan::from_span).collect();
                self.attach_leaf(
                    span,
                    BlockKind::Heading {
                        level,
                        content: Content {
                            span: content,
                            lines: line_spans,
                        },
                    },
                    inlines,
                    resume,
                );
            }
            None => {
                let mut segments: Vec<Span> = rest.iter().map(|l| l.text).collect();
                let task = match self.stack.last_mut() {
                    Some(OpenNode {
                        kind: Kind::Item { task, .. },
                        first_child: None,
                        ..
                    }) => {
                        *task = checkbox(src, start);
                        *task
                    }
                    _ => None,
                };
                if let (Some(task), Some(first)) = (task, segments.first_mut()) {
                    first.start = task.checkbox.end.min(first.end);
                }
                #[cfg(test)]
                PARAGRAPH_TEXTS.with(|texts| {
                    texts.borrow_mut().push(
                        segments
                            .iter()
                            .map(|s| s.slice(src).unwrap_or_default())
                            .collect::<Vec<_>>()
                            .join("\n"),
                    );
                });
                let inlines = inline::scan(src, &segments, task.is_some());
                self.attach_leaf(span, BlockKind::Paragraph, inlines, resume);
            }
        }
    }

    fn end_line(&mut self) {
        self.prev_end = self.end;
    }
}

pub(crate) struct Run {
    pub(crate) blocks: Vec<Top>,
}

pub(crate) fn run(src: &str, from: usize, mut stop: impl FnMut(usize) -> bool) -> Run {
    let mut builder = Builder {
        src,
        stack: Counted::default(),
        nodes: Counted::default(),
        out: Vec::new(),
        line: from,
        text_end: from,
        end: from,
        prev_end: from,
        resume: true,
        item_depth: 0,
    };
    let mut state = State::default();
    let mut events = Vec::new();
    let mut pos = from;
    while pos < src.len() {
        if state.is_empty() && stop(pos) {
            return Run {
                blocks: builder.out,
            };
        }
        #[cfg(test)]
        LINES_STEPPED.with(|c| c.set(c.get() + 1));
        let text_end = content_end(src, pos);
        let end = next_line_start(src, pos);
        builder.line = pos;
        builder.text_end = text_end;
        builder.end = end;
        builder.resume = state.is_empty();
        events.clear();
        advance(&mut state, &src[pos..text_end], &mut events);
        for &event in &events {
            builder.apply(event);
        }
        builder.end_line();
        pos = end;
    }
    while !builder.stack.is_empty() {
        builder.close();
    }
    Run {
        blocks: builder.out,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn code_line_normalizes_crlf_while_preserving_tab_leftover() {
        let src = " ~~~~<a\n\t\r\n";
        let blocks = run(src, 0, |_| false).blocks;
        assert_eq!(blocks.len(), 1);
        let BlockKind::FencedCode { content, .. } = &blocks[0].block[0].kind else {
            panic!("expected fenced code block");
        };
        assert_eq!(content.lines, vec![LineSpan::new(10, 10, 3)]);
        assert_eq!(content.text(src).as_deref(), Some("   "));
    }
}
