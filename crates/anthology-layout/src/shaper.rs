use std::ops::Range;

use anthology_parse::TaskState;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Emphasis {
    pub bold: bool,
    pub italic: bool,
}

impl Emphasis {
    pub const NONE: Self = Self {
        bold: false,
        italic: false,
    };
    pub const ITALIC: Self = Self {
        bold: false,
        italic: true,
    };
    pub const BOLD: Self = Self {
        bold: true,
        italic: false,
    };
    pub const BOLD_ITALIC: Self = Self {
        bold: true,
        italic: true,
    };

    pub const fn union(self, other: Self) -> Self {
        Self {
            bold: self.bold || other.bold,
            italic: self.italic || other.italic,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RunStyle {
    Body(Emphasis),
    Heading(u8, Emphasis),
    Code,
    CodeBlock,
    SyntaxRevealed,
    LinkLabel(Emphasis),
    MathSource,
    MathError,
    Frontmatter,
    BlockQuote(Emphasis),
    CollapsedSummary,
    ListMarker,
    PillToken,
    InvalidToken,
}

impl RunStyle {
    pub const BODY: Self = Self::Body(Emphasis::NONE);

    pub const fn with_emphasis(self, added: Emphasis) -> Self {
        match self {
            Self::Body(e) => Self::Body(e.union(added)),
            Self::Heading(level, e) => Self::Heading(level, e.union(added)),
            Self::LinkLabel(e) => Self::LinkLabel(e.union(added)),
            Self::BlockQuote(e) => Self::BlockQuote(e.union(added)),
            other => other,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct LineMetrics {
    pub line_height: f32,
    pub ascent: f32,
    pub descent: f32,
}

impl LineMetrics {
    pub const fn new(line_height: f32, ascent: f32, descent: f32) -> Self {
        Self {
            line_height,
            ascent,
            descent,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BoxSize {
    pub width: f32,
    pub height: f32,
    pub ink_inset: f32,
}

impl BoxSize {
    pub const fn new(width: f32, height: f32) -> Self {
        Self {
            width,
            height,
            ink_inset: 0.0,
        }
    }

    pub const fn with_ink_inset(self, ink_inset: f32) -> Self {
        Self { ink_inset, ..self }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlineBoxKind<'a> {
    InlineMath { tex: &'a str },
    DisplayMath { tex: &'a str },
    Frontmatter { tags: usize, aliases: usize },
    Checkbox { state: TaskState },
    TaskPill { text: &'a str },
    Image { alt: &'a str, target: &'a str },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MathErrorInfo {
    pub message: String,
    pub tex_range: Range<usize>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum MathMeasure {
    Box(BoxSize),
    Error(MathErrorInfo),
}

pub trait TextShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32;

    fn line_metrics(&self, style: RunStyle) -> LineMetrics;

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize;

    fn measure_math(&self, tex: &str, display: bool) -> MathMeasure {
        let kind = if display {
            InlineBoxKind::DisplayMath { tex }
        } else {
            InlineBoxKind::InlineMath { tex }
        };
        MathMeasure::Box(self.measure_box(kind))
    }

    fn shape_run(&self, text: &str, style: RunStyle, grapheme_offsets: &[usize]) -> Vec<f32> {
        let mut xs = Vec::with_capacity(grapheme_offsets.len());
        if grapheme_offsets.is_empty() {
            return xs;
        }
        let mut cur = 0.0_f32;
        xs.push(cur);
        for pair in grapheme_offsets.windows(2) {
            let cluster = text.get(pair[0]..pair[1]).unwrap_or("");
            let w = sanitize_non_negative(self.measure_grapheme(cluster, style));
            cur += w;
            xs.push(cur);
        }
        xs
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MonospaceShaper {
    pub char_width: f32,
    pub line_height: f32,
    pub tab_spaces: usize,
}

impl MonospaceShaper {
    pub fn new(char_width: f32, line_height: f32) -> Self {
        Self {
            char_width: sanitize_non_negative(char_width),
            line_height: sanitize_positive(line_height, 1.0),
            tab_spaces: 4,
        }
    }
}

impl Default for MonospaceShaper {
    fn default() -> Self {
        Self {
            char_width: 8.0,
            line_height: 20.0,
            tab_spaces: 4,
        }
    }
}

impl TextShaper for MonospaceShaper {
    fn measure_grapheme(&self, cluster: &str, _style: RunStyle) -> f32 {
        match cluster {
            "" | "\n" | "\r\n" => 0.0,
            "\t" => self.char_width * (self.tab_spaces as f32),
            _ => self.char_width,
        }
    }

    fn line_metrics(&self, style: RunStyle) -> LineMetrics {
        let scale = match style {
            RunStyle::Heading(1, _) => 1.6,
            RunStyle::Heading(2, _) => 1.35,
            RunStyle::Heading(3, _) => 1.15,
            _ => 1.0,
        };
        let height = self.line_height * scale;
        LineMetrics::new(height, height * 0.8, height * 0.2)
    }

    fn measure_box(&self, kind: InlineBoxKind<'_>) -> BoxSize {
        match kind {
            InlineBoxKind::InlineMath { tex } => {
                let cols = tex.chars().count().max(1) as f32;
                BoxSize::new(cols * self.char_width, self.line_height)
            }
            InlineBoxKind::DisplayMath { tex } => {
                let cols = tex.chars().count().max(4) as f32;
                BoxSize::new(cols * self.char_width, self.line_height * 2.0)
            }
            InlineBoxKind::Frontmatter { .. } => {
                BoxSize::new(self.char_width * 24.0, self.line_height)
            }
            InlineBoxKind::Checkbox { .. } => BoxSize::new(self.char_width * 5.0, self.line_height),
            InlineBoxKind::TaskPill { text } => {
                let cols = text.chars().count().max(1) as f32;
                BoxSize::new(cols * self.char_width, self.line_height)
            }
            InlineBoxKind::Image { .. } => {
                BoxSize::new(self.char_width * 24.0, self.line_height * 6.0)
            }
        }
    }

    fn shape_run(&self, text: &str, _style: RunStyle, grapheme_offsets: &[usize]) -> Vec<f32> {
        let mut xs = Vec::with_capacity(grapheme_offsets.len());
        if grapheme_offsets.is_empty() {
            return xs;
        }
        let mut cur = 0.0_f32;
        xs.push(cur);
        let bytes = text.as_bytes();
        let tab_width = self.char_width * (self.tab_spaces as f32);
        let char_width = self.char_width;
        for pair in grapheme_offsets.windows(2) {
            let start = pair[0];
            let end = pair[1];
            let w = if end <= start || end > bytes.len() {
                0.0
            } else {
                let slice = &bytes[start..end];
                match slice {
                    b"\n" | b"\r\n" => 0.0,
                    b"\t" => tab_width,
                    _ => char_width,
                }
            };
            cur += w;
            xs.push(cur);
        }
        xs
    }
}

pub(crate) fn sanitize_non_negative(value: f32) -> f32 {
    if value.is_finite() && value >= 0.0 {
        value
    } else {
        0.0
    }
}

pub(crate) fn sanitize_positive(value: f32, fallback: f32) -> f32 {
    if value.is_finite() && value > 0.0 {
        value
    } else {
        fallback
    }
}
