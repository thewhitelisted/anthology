use std::fmt;
use std::ops::{Index, Range};

use crate::seq::Blocks;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn slice(self, text: &str) -> Option<&str> {
        text.get(self.start..self.end)
    }

    pub(crate) fn shifted(self, delta: isize) -> Self {
        Self {
            start: self.start.wrapping_add_signed(delta),
            end: self.end.wrapping_add_signed(delta),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LineSpan {
    pub start: usize,
    pub end: usize,
    pub leftover: u8,
}

impl LineSpan {
    pub const fn new(start: usize, end: usize, leftover: u8) -> Self {
        Self {
            start,
            end,
            leftover,
        }
    }

    pub const fn from_span(span: Span) -> Self {
        Self {
            start: span.start,
            end: span.end,
            leftover: 0,
        }
    }

    pub const fn span(self) -> Span {
        Span::new(self.start, self.end)
    }

    pub fn slice(self, text: &str) -> Option<&str> {
        text.get(self.start..self.end)
    }

    pub fn render(self, text: &str) -> Option<String> {
        let slice = self.slice(text)?;
        let mut out = String::with_capacity(usize::from(self.leftover) + slice.len());
        for _ in 0..self.leftover {
            out.push(' ');
        }
        out.push_str(slice);
        Some(out)
    }

    pub(crate) fn shifted(self, delta: isize) -> Self {
        Self {
            start: self.start.wrapping_add_signed(delta),
            end: self.end.wrapping_add_signed(delta),
            leftover: self.leftover,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Content {
    pub span: Span,
    pub lines: Vec<LineSpan>,
}

impl Content {
    pub fn text(&self, text: &str) -> Option<String> {
        let mut out = String::with_capacity(self.span.end.saturating_sub(self.span.start));
        for (i, line) in self.lines.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            for _ in 0..line.leftover {
                out.push(' ');
            }
            out.push_str(line.slice(text)?);
        }
        Some(out)
    }

    pub(crate) fn shift(&mut self, delta: isize) {
        self.span = self.span.shifted(delta);
        for line in &mut self.lines {
            *line = line.shifted(delta);
        }
    }
}

#[derive(Clone, Copy)]
pub struct BlockRef<'a> {
    offset: usize,
    block: &'a Block,
}

impl<'a> BlockRef<'a> {
    pub fn offset(&self) -> usize {
        self.offset
    }

    pub fn span(&self) -> Span {
        self.block.span().shifted(self.offset as isize)
    }

    pub fn kind(&self) -> &'a BlockKind {
        self.block.kind()
    }

    pub fn relative(&self) -> &'a Block {
        self.block
    }

    pub fn node_span(&self, node: &BlockNode) -> Span {
        node.span.shifted(self.offset as isize)
    }

    pub fn inline_span(&self, inline: &Inline) -> Span {
        inline.span().shifted(self.offset as isize)
    }

    pub fn to_owned_block(&self) -> Block {
        let mut block = self.block.clone();
        block.shift(self.offset as isize);
        block
    }
}

#[derive(Clone)]
pub struct Document {
    pub len: usize,
    pub(crate) blocks: Blocks,
    pub diagnostics: Vec<Diagnostic>,
}

impl Document {
    pub fn blocks(&self) -> Vec<Block> {
        self.blocks.iter().map(|b| b.absolute()).collect()
    }

    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    pub fn block(&self, index: usize) -> Option<Block> {
        self.blocks.get(index).map(|b| b.absolute())
    }

    pub fn block_at(&self, pos: usize) -> Option<Block> {
        self.block_index_at(pos).and_then(|i| self.block(i))
    }

    pub fn block_ref(&self, index: usize) -> Option<BlockRef<'_>> {
        self.blocks.get(index).map(|b| BlockRef {
            offset: b.start,
            block: b.block,
        })
    }

    pub fn block_ref_at(&self, pos: usize) -> Option<BlockRef<'_>> {
        self.block_index_at(pos).and_then(|i| self.block_ref(i))
    }

    pub fn blocks_in_range(&self, range: Range<usize>) -> Vec<Block> {
        let mut out = Vec::new();
        self.visit_blocks_in_range(range, |b| out.push(b.to_owned_block()));
        out
    }

    pub fn visit_blocks_in_range<'a>(
        &'a self,
        range: Range<usize>,
        mut f: impl FnMut(BlockRef<'a>),
    ) {
        self.blocks.visit_range(range, &mut |located| {
            f(BlockRef {
                offset: located.start,
                block: located.block,
            });
        });
    }

    pub fn block_index_at(&self, pos: usize) -> Option<usize> {
        self.blocks
            .starting_at_or_before(pos)
            .checked_sub(1)
            .filter(|&i| self.blocks.get(i).is_some_and(|b| pos < b.end()))
    }

    pub fn gaps(&self) -> Vec<Span> {
        let mut gaps = Vec::new();
        let mut pos = 0;
        for block in self.blocks.iter() {
            if block.start > pos {
                gaps.push(Span::new(pos, block.start));
            }
            pos = block.end();
        }
        if self.len > pos {
            gaps.push(Span::new(pos, self.len));
        }
        gaps
    }
}

impl PartialEq for Document {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len
            && self.diagnostics == other.diagnostics
            && self.blocks.len() == other.blocks.len()
            && self
                .blocks
                .iter()
                .zip(other.blocks.iter())
                .all(|(a, b)| a.start == b.start && a.block == b.block)
    }
}

impl Eq for Document {}

impl fmt::Debug for Document {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Document")
            .field("len", &self.len)
            .field("blocks", &self.blocks())
            .field("diagnostics", &self.diagnostics)
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockNode {
    pub span: Span,
    pub kind: BlockKind,
    pub parent: Option<usize>,
    pub first_child: Option<usize>,
    pub next_sibling: Option<usize>,
    pub inlines: Vec<Inline>,
}

impl BlockNode {
    fn shift(&mut self, delta: isize) {
        self.span = self.span.shifted(delta);
        match &mut self.kind {
            BlockKind::Frontmatter(fm) => fm.yaml = fm.yaml.shifted(delta),
            BlockKind::Heading { content, .. }
            | BlockKind::DisplayMath { content, .. }
            | BlockKind::IndentedCode { content } => {
                content.shift(delta);
            }
            BlockKind::FencedCode { info, content } => {
                content.shift(delta);
                if let Some(info) = info {
                    *info = info.shifted(delta);
                }
            }
            BlockKind::ListItem(item) => {
                item.marker = item.marker.shifted(delta);
                if let Some(task) = &mut item.task {
                    task.checkbox = task.checkbox.shifted(delta);
                }
            }
            BlockKind::Paragraph
            | BlockKind::BlockQuote
            | BlockKind::List { .. }
            | BlockKind::ThematicBreak
            | BlockKind::Html
            | BlockKind::LinkDefinitions => {}
        }
        for inline in &mut self.inlines {
            inline.shift(delta);
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    nodes: Vec<BlockNode>,
}

impl Block {
    pub(crate) fn from_single(node: BlockNode) -> Self {
        Self { nodes: vec![node] }
    }

    pub(crate) fn from_nodes(nodes: Vec<BlockNode>) -> Self {
        Self { nodes }
    }

    pub fn nodes(&self) -> &[BlockNode] {
        &self.nodes
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn root(&self) -> &BlockNode {
        &self.nodes[0]
    }

    pub fn span(&self) -> Span {
        self.nodes[0].span
    }

    pub fn kind(&self) -> &BlockKind {
        &self.nodes[0].kind
    }

    pub fn inlines(&self) -> &[Inline] {
        &self.nodes[0].inlines
    }

    pub fn node(&self, index: usize) -> Option<&BlockNode> {
        self.nodes.get(index)
    }

    pub fn children(&self, parent: usize) -> Children<'_> {
        Children {
            nodes: &self.nodes,
            next: self.nodes.get(parent).and_then(|n| n.first_child),
        }
    }

    pub fn preorder(&self) -> Preorder<'_> {
        Preorder {
            nodes: &self.nodes,
            next: (!self.nodes.is_empty()).then_some(0),
        }
    }

    pub fn ancestors(&self, index: usize) -> Ancestors<'_> {
        Ancestors {
            nodes: &self.nodes,
            next: self.nodes.get(index).and_then(|n| n.parent),
        }
    }

    pub fn shift(&mut self, delta: isize) {
        for node in &mut self.nodes {
            node.shift(delta);
        }
    }
}

impl Index<usize> for Block {
    type Output = BlockNode;

    fn index(&self, index: usize) -> &Self::Output {
        &self.nodes[index]
    }
}

#[derive(Clone, Debug)]
pub struct Children<'a> {
    nodes: &'a [BlockNode],
    next: Option<usize>,
}

impl Iterator for Children<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        let cur = self.next?;
        self.next = self.nodes.get(cur).and_then(|n| n.next_sibling);
        Some(cur)
    }
}

#[derive(Clone, Debug)]
pub struct Ancestors<'a> {
    nodes: &'a [BlockNode],
    next: Option<usize>,
}

impl Iterator for Ancestors<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        let cur = self.next?;
        self.next = self.nodes.get(cur).and_then(|n| n.parent);
        Some(cur)
    }
}

#[derive(Clone, Debug)]
pub struct Preorder<'a> {
    nodes: &'a [BlockNode],
    next: Option<usize>,
}

impl Iterator for Preorder<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        let cur = self.next?;
        let node = self.nodes.get(cur)?;
        self.next = if let Some(child) = node.first_child {
            Some(child)
        } else {
            let mut climb = cur;
            loop {
                let n = self.nodes.get(climb)?;
                if let Some(sib) = n.next_sibling {
                    break Some(sib);
                }
                match n.parent {
                    Some(p) if p < climb => climb = p,
                    _ => break None,
                }
            }
        };
        Some(cur)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockKind {
    Frontmatter(Frontmatter),
    Heading {
        level: u8,
        content: Content,
    },
    Paragraph,
    BlockQuote,
    List {
        ordered: bool,
    },
    ListItem(ListItem),
    FencedCode {
        info: Option<Span>,
        content: Content,
    },
    IndentedCode {
        content: Content,
    },
    DisplayMath {
        content: Content,
        closed: bool,
    },
    ThematicBreak,
    Html,
    LinkDefinitions,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frontmatter {
    pub yaml: Span,
    pub tags: Vec<String>,
    pub aliases: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ListItem {
    pub depth: usize,
    pub marker: Span,
    pub task: Option<Task>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Task {
    pub state: TaskState,
    pub checkbox: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskState {
    Open,
    Done,
    Cancelled,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Priority {
    High,
    Med,
    Low,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EmphasisMarker {
    Star,
    Underscore,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inline {
    Code {
        span: Span,
        content: Content,
    },
    Math {
        span: Span,
        content: Content,
        display: bool,
    },
    Link {
        span: Span,
        image: bool,
        label: Span,
        target: Span,
        angle: bool,
        title: Option<Span>,
    },
    Autolink {
        span: Span,
        target: Span,
    },
    EmailAutolink {
        span: Span,
        address: Span,
    },
    Html {
        span: Span,
    },
    Tag {
        span: Span,
        name: Span,
        normalized: String,
    },
    TaskToken {
        span: Span,
        name: Span,
        arg: Span,
    },
    Priority {
        span: Span,
        level: Priority,
    },
    Emphasis {
        span: Span,
        content: Span,
        marker: EmphasisMarker,
    },
    Strong {
        span: Span,
        content: Span,
        marker: EmphasisMarker,
    },
}

impl Inline {
    pub fn span(&self) -> Span {
        match self {
            Self::Code { span, .. }
            | Self::Math { span, .. }
            | Self::Link { span, .. }
            | Self::Autolink { span, .. }
            | Self::EmailAutolink { span, .. }
            | Self::Html { span }
            | Self::Tag { span, .. }
            | Self::TaskToken { span, .. }
            | Self::Priority { span, .. }
            | Self::Emphasis { span, .. }
            | Self::Strong { span, .. } => *span,
        }
    }

    fn shift(&mut self, delta: isize) {
        match self {
            Self::Code { span, content } | Self::Math { span, content, .. } => {
                *span = span.shifted(delta);
                content.shift(delta);
            }
            Self::Link {
                span,
                label,
                target,
                title,
                ..
            } => {
                *span = span.shifted(delta);
                *label = label.shifted(delta);
                *target = target.shifted(delta);
                if let Some(title) = title {
                    *title = title.shifted(delta);
                }
            }
            Self::Autolink { span, target }
            | Self::EmailAutolink {
                span,
                address: target,
            } => {
                *span = span.shifted(delta);
                *target = target.shifted(delta);
            }
            Self::Html { span } | Self::Priority { span, .. } => *span = span.shifted(delta),
            Self::Tag { span, name, .. } => {
                *span = span.shifted(delta);
                *name = name.shifted(delta);
            }
            Self::TaskToken { span, name, arg } => {
                *span = span.shifted(delta);
                *name = name.shifted(delta);
                *arg = arg.shifted(delta);
            }
            Self::Emphasis { span, content, .. } | Self::Strong { span, content, .. } => {
                *span = span.shifted(delta);
                *content = content.shifted(delta);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Block, BlockKind, BlockNode, Span};

    #[test]
    fn block_node_and_is_empty_reflect_arena() {
        let empty = Block::from_nodes(Vec::new());
        assert!(empty.is_empty());
        assert!(empty.node(0).is_none());

        let single = Block::from_single(BlockNode {
            span: Span::new(0, 1),
            kind: BlockKind::Paragraph,
            parent: None,
            first_child: None,
            next_sibling: None,
            inlines: Vec::new(),
        });
        assert!(!single.is_empty());
        assert_eq!(single.node(0).map(|n| n.span), Some(Span::new(0, 1)));
        assert!(single.node(1).is_none());
    }
}
