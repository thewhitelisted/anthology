use anthology_layout::RunStyle;
use gpui::{Font, FontWeight, Hsla, Pixels, font, px, rgb, rgba};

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
    pub pill_border: Hsla,
    pub body_font_family: &'static str,
    pub mono_font_family: &'static str,
    pub body_font_size: f32,
    pub body_line_height: f32,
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
            pill_border: rgb(0xDBD8D2).into(),
            body_font_family: ".SystemUIFont",
            mono_font_family: "Menlo",
            body_font_size: 16.0,
            body_line_height: 26.0,
        }
    }
}

impl EditorTheme {
    pub fn font_for_style(&self, style: RunStyle) -> Font {
        match style {
            RunStyle::Heading(1 | 2) => Font {
                weight: FontWeight::BOLD,
                ..font(self.body_font_family)
            },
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
            RunStyle::CollapsedSummary => Font {
                weight: FontWeight::MEDIUM,
                ..font(self.body_font_family)
            },
        }
    }

    pub fn font_size_for_style(&self, style: RunStyle) -> Pixels {
        let size = match style {
            RunStyle::Heading(1) => self.body_font_size * 1.65,
            RunStyle::Heading(2) => self.body_font_size * 1.38,
            RunStyle::Heading(3) => self.body_font_size * 1.18,
            RunStyle::Heading(_) => self.body_font_size * 1.05,
            RunStyle::Code | RunStyle::MathSource | RunStyle::Frontmatter => {
                self.body_font_size * 0.88
            }
            RunStyle::SyntaxRevealed | RunStyle::ListMarker | RunStyle::CollapsedSummary => {
                self.body_font_size * 0.9
            }
            RunStyle::Body | RunStyle::LinkLabel | RunStyle::BlockQuote => self.body_font_size,
        };
        px(size)
    }

    pub fn line_height_for_style(&self, style: RunStyle) -> f32 {
        match style {
            RunStyle::Heading(1) => self.body_line_height * 1.6,
            RunStyle::Heading(2) => self.body_line_height * 1.35,
            RunStyle::Heading(3) => self.body_line_height * 1.15,
            _ => self.body_line_height,
        }
    }

    pub fn color_for_style(&self, style: RunStyle) -> Hsla {
        match style {
            RunStyle::Body | RunStyle::Heading(_) => self.text,
            RunStyle::Code => self.text_secondary,
            RunStyle::SyntaxRevealed | RunStyle::Frontmatter => self.syntax,
            RunStyle::LinkLabel => self.link,
            RunStyle::MathSource => self.accent,
            RunStyle::BlockQuote | RunStyle::CollapsedSummary | RunStyle::ListMarker => {
                self.text_muted
            }
        }
    }
}
