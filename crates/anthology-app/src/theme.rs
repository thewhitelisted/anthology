use anthology_layout::{LineBlockStyle, RunStyle};

use crate::shaper::{PILL_FONT_SIZE, PillPart};
use gpui::{Font, FontWeight, Hsla, Pixels, font, px, rgb, rgba};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskTone {
    Active,
    Done,
    Cancelled,
}

impl TaskTone {
    pub fn of(style: &LineBlockStyle) -> Self {
        if style.is_cancelled_task {
            Self::Cancelled
        } else if style.is_done_task {
            Self::Done
        } else {
            Self::Active
        }
    }

    pub fn is_struck(self) -> bool {
        self != Self::Active
    }
}

#[derive(Debug, Clone)]
pub struct EditorTheme {
    pub bg: Hsla,
    pub chrome: Hsla,
    pub surface: Hsla,
    pub border: Hsla,
    pub border_strong: Hsla,
    pub text: Hsla,
    pub text_secondary: Hsla,
    pub text_muted: Hsla,
    pub syntax: Hsla,
    pub accent: Hsla,
    pub accent_soft: Hsla,
    pub link: Hsla,
    pub selection: Hsla,
    pub caret: Hsla,
    pub cursor_line: Hsla,
    pub code_bg: Hsla,
    pub danger: Hsla,
    pub danger_soft: Hsla,
    pub warning: Hsla,
    pub pill_border: Hsla,
    pub body_font_family: &'static str,
    pub mono_font_family: &'static str,
    pub ui_font_family: &'static str,
    pub body_font_size: f32,
    pub body_line_height: f32,
    pub max_measure: f32,
}

impl EditorTheme {
    pub fn struck_text_color(&self, tone: TaskTone) -> Option<Hsla> {
        match tone {
            TaskTone::Active => None,
            TaskTone::Done => Some(self.text_secondary),
            TaskTone::Cancelled => Some(self.text_muted),
        }
    }

    pub fn pill_label_color(&self, text: &str, tone: TaskTone) -> Hsla {
        if text.starts_with('#') {
            self.text_secondary
        } else if !tone.is_struck() && text.starts_with("!high") {
            self.warning
        } else {
            self.text_muted
        }
    }

    pub fn pill_part_color(&self, part: PillPart) -> Hsla {
        match part {
            PillPart::Syntax => self.syntax,
            PillPart::Value | PillPart::Tag => self.text_secondary,
            PillPart::HighPriority => self.warning,
        }
    }

    pub fn pill_fill(&self, text: &str) -> (Hsla, Hsla) {
        if text.starts_with('#') {
            (self.chrome, self.border)
        } else {
            (self.surface, self.pill_border)
        }
    }
}

impl Default for EditorTheme {
    fn default() -> Self {
        Self {
            bg: rgb(0xFCFCFB).into(),
            chrome: rgb(0xF1F0ED).into(),
            surface: rgb(0xFFFFFF).into(),
            border: rgb(0xE4E2DD).into(),
            border_strong: rgb(0xCFCCC5).into(),
            text: rgb(0x1D1C1A).into(),
            text_secondary: rgb(0x4C4A45).into(),
            text_muted: rgb(0x68655F).into(),
            syntax: rgb(0x6E6A63).into(),
            accent: rgb(0x2E59B5).into(),
            accent_soft: rgb(0xE7EDF9).into(),
            link: rgb(0x2A56B0).into(),
            selection: rgb(0xD5E0F6).into(),
            caret: rgb(0x2E59B5).into(),
            cursor_line: rgba(0x2E59B50D).into(),
            code_bg: rgb(0xF6F5F2).into(),
            danger: rgb(0xB3322A).into(),
            danger_soft: rgb(0xFBEAE7).into(),
            warning: rgb(0xA8650F).into(),
            pill_border: rgb(0xDBD8D2).into(),
            body_font_family: "Iowan Old Style",
            mono_font_family: "Menlo",
            ui_font_family: ".SystemUIFont",
            body_font_size: 17.0,
            body_line_height: 28.0,
            max_measure: 680.0,
        }
    }
}

impl EditorTheme {
    pub fn font_for_style(&self, style: RunStyle) -> Font {
        match style {
            RunStyle::Heading(_) => Font {
                weight: FontWeight::SEMIBOLD,
                ..font(self.body_font_family)
            },
            RunStyle::Code
            | RunStyle::SyntaxRevealed
            | RunStyle::ListMarker
            | RunStyle::MathSource
            | RunStyle::Frontmatter => font(self.mono_font_family),
            RunStyle::Body | RunStyle::LinkLabel | RunStyle::BlockQuote => {
                font(self.body_font_family)
            }
            RunStyle::CollapsedSummary | RunStyle::PillToken => Font {
                weight: FontWeight::MEDIUM,
                ..font(self.ui_font_family)
            },
        }
    }

    pub fn font_size_for_style(&self, style: RunStyle) -> Pixels {
        let size = match style {
            RunStyle::Heading(1) => 31.0,
            RunStyle::Heading(2) => 22.0,
            RunStyle::Heading(3) => 18.5,
            RunStyle::Heading(_) => 17.0,
            RunStyle::Code => self.body_font_size * 0.84,
            RunStyle::SyntaxRevealed | RunStyle::ListMarker => self.body_font_size * 0.82,
            RunStyle::MathSource | RunStyle::Frontmatter | RunStyle::CollapsedSummary => 13.0,
            RunStyle::PillToken => PILL_FONT_SIZE,
            RunStyle::Body | RunStyle::LinkLabel | RunStyle::BlockQuote => self.body_font_size,
        };
        px(size)
    }

    pub fn line_height_for_style(&self, style: RunStyle) -> f32 {
        match style {
            RunStyle::Heading(1) => 39.0,
            RunStyle::Heading(2) => 29.0,
            RunStyle::Heading(3) => 25.0,
            RunStyle::Heading(_) => 26.0,
            RunStyle::Code
            | RunStyle::SyntaxRevealed
            | RunStyle::ListMarker
            | RunStyle::MathSource
            | RunStyle::Frontmatter => 21.5,
            _ => self.body_line_height,
        }
    }

    pub fn color_for_style(&self, style: RunStyle) -> Hsla {
        match style {
            RunStyle::Body | RunStyle::Heading(_) => self.text,
            RunStyle::Code => self.text_secondary,
            RunStyle::SyntaxRevealed | RunStyle::Frontmatter | RunStyle::PillToken => self.syntax,
            RunStyle::LinkLabel => self.link,
            RunStyle::MathSource => self.accent,
            RunStyle::BlockQuote | RunStyle::CollapsedSummary | RunStyle::ListMarker => {
                self.text_muted
            }
        }
    }
}
