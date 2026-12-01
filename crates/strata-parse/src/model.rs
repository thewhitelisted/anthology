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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Document {
    pub len: usize,
    pub blocks: Vec<Block>,
    pub gaps: Vec<Span>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub span: Span,
    pub kind: BlockKind,
    pub children: Vec<Block>,
    pub inlines: Vec<Inline>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockKind {
    Frontmatter(Frontmatter),
    Heading { level: u8, content: Span },
    Paragraph,
    BlockQuote,
    List { ordered: bool },
    ListItem(ListItem),
    FencedCode { info: Option<Span>, content: Span },
    IndentedCode,
    DisplayMath { content: Span, closed: bool },
    ThematicBreak,
    Html,
    LinkDefinitions,
    NestingLimit,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inline {
    Code {
        span: Span,
        content: Span,
    },
    Math {
        span: Span,
        content: Span,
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
    Html {
        span: Span,
    },
    Tag {
        span: Span,
        name: Span,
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
}

impl Inline {
    pub fn span(&self) -> Span {
        match self {
            Self::Code { span, .. }
            | Self::Math { span, .. }
            | Self::Link { span, .. }
            | Self::Autolink { span, .. }
            | Self::Html { span }
            | Self::Tag { span, .. }
            | Self::TaskToken { span, .. }
            | Self::Priority { span, .. } => *span,
        }
    }

    fn shift(&mut self, delta: isize) {
        match self {
            Self::Code { span, content } | Self::Math { span, content, .. } => {
                *span = span.shifted(delta);
                *content = content.shifted(delta);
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
            Self::Autolink { span, target } => {
                *span = span.shifted(delta);
                *target = target.shifted(delta);
            }
            Self::Html { span } | Self::Priority { span, .. } => *span = span.shifted(delta),
            Self::Tag { span, name } => {
                *span = span.shifted(delta);
                *name = name.shifted(delta);
            }
            Self::TaskToken { span, name, arg } => {
                *span = span.shifted(delta);
                *name = name.shifted(delta);
                *arg = arg.shifted(delta);
            }
        }
    }
}

impl Block {
    pub(crate) fn shift(&mut self, delta: isize) {
        self.span = self.span.shifted(delta);
        match &mut self.kind {
            BlockKind::Frontmatter(fm) => fm.yaml = fm.yaml.shifted(delta),
            BlockKind::Heading { content, .. } | BlockKind::DisplayMath { content, .. } => {
                *content = content.shifted(delta);
            }
            BlockKind::FencedCode { info, content } => {
                *content = content.shifted(delta);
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
            | BlockKind::IndentedCode
            | BlockKind::ThematicBreak
            | BlockKind::Html
            | BlockKind::LinkDefinitions
            | BlockKind::NestingLimit => {}
        }
        for child in &mut self.children {
            child.shift(delta);
        }
        for inline in &mut self.inlines {
            inline.shift(delta);
        }
    }
}
