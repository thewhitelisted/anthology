use anthology_layout::{Emphasis, LineBlockStyle, RunStyle};
use anthology_math::MathFontStyle;

use crate::pill::PillState;
use crate::settings::{AppSettings, DEFAULT_BODY_FONT_SIZE};
use crate::shaper::{PILL_FONT_SIZE, PillPart};
use gpui::{
    BoxShadow, Font, FontStyle, FontWeight, Hsla, Pixels, WindowAppearance, font, point, px, rgb,
    rgba,
};

pub const SYSTEM_UI_MEDIUM: FontWeight = FontWeight(510.0);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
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
    pub is_dark: bool,
    pub bg: Hsla,
    pub chrome: Hsla,
    pub surface: Hsla,
    pub surface_2: Hsla,
    pub hover: Hsla,
    pub border: Hsla,
    pub border_strong: Hsla,
    pub text: Hsla,
    pub text_secondary: Hsla,
    pub text_muted: Hsla,
    pub syntax: Hsla,
    pub faint: Hsla,
    pub accent: Hsla,
    pub accent_ink: Hsla,
    pub accent_soft: Hsla,
    pub accent_line: Hsla,
    pub link: Hsla,
    pub link_underline: Hsla,
    pub selection: Hsla,
    pub caret: Hsla,
    pub cursor_line: Hsla,
    pub code_bg: Hsla,
    pub code_kw: Hsla,
    pub code_str: Hsla,
    pub code_num: Hsla,
    pub code_com: Hsla,
    pub code_fn: Hsla,
    pub danger: Hsla,
    pub danger_soft: Hsla,
    pub danger_line: Hsla,
    pub warning: Hsla,
    pub warning_soft: Hsla,
    pub warning_line: Hsla,
    pub success: Hsla,
    pub success_soft: Hsla,
    pub diff_add_bg: Hsla,
    pub diff_add_text: Hsla,
    pub diff_add_mark: Hsla,
    pub diff_del_bg: Hsla,
    pub diff_del_text: Hsla,
    pub diff_del_mark: Hsla,
    pub pill_border: Hsla,
    pub pill_text: Hsla,
    pub tag_bg: Hsla,
    pub scrim: Hsla,
    pub body_font_family: &'static str,
    pub math_font_family: &'static str,
    pub mono_font_family: &'static str,
    pub ui_font_family: &'static str,
    pub body_font_size: f32,
    pub body_line_height: f32,
    pub max_measure: f32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct TextUnderline {
    pub color: Hsla,
    pub wavy: bool,
}

impl EditorTheme {
    pub fn text_color(&self, style: RunStyle, tone: TaskTone) -> Hsla {
        match style {
            RunStyle::InvalidToken | RunStyle::MathError => self.danger,
            _ => self
                .struck_text_color(tone)
                .unwrap_or_else(|| self.color_for_style(style)),
        }
    }

    pub fn text_underline(&self, style: RunStyle, tone: TaskTone) -> Option<TextUnderline> {
        match style {
            RunStyle::LinkLabel(_) => Some(TextUnderline {
                color: if tone == TaskTone::Active {
                    self.link_underline
                } else {
                    self.text_color(style, tone)
                },
                wavy: false,
            }),
            RunStyle::InvalidToken => Some(TextUnderline {
                color: self.danger,
                wavy: true,
            }),
            RunStyle::MathError => Some(TextUnderline {
                color: self.danger_line,
                wavy: true,
            }),
            _ => None,
        }
    }

    pub fn popover_shadows(&self) -> Vec<BoxShadow> {
        if self.is_dark {
            vec![
                BoxShadow {
                    color: rgba(0xFFFFFF1F).into(),
                    offset: point(px(0.0), px(0.0)),
                    blur_radius: px(0.0),
                    spread_radius: px(0.5),
                },
                BoxShadow {
                    color: rgba(0x00000080).into(),
                    offset: point(px(0.0), px(14.0)),
                    blur_radius: px(36.0),
                    spread_radius: px(0.0),
                },
                BoxShadow {
                    color: rgba(0x0000004D).into(),
                    offset: point(px(0.0), px(2.0)),
                    blur_radius: px(6.0),
                    spread_radius: px(0.0),
                },
            ]
        } else {
            vec![
                BoxShadow {
                    color: rgba(0x00000024).into(),
                    offset: point(px(0.0), px(0.0)),
                    blur_radius: px(0.0),
                    spread_radius: px(0.5),
                },
                BoxShadow {
                    color: rgba(0x00000021).into(),
                    offset: point(px(0.0), px(12.0)),
                    blur_radius: px(32.0),
                    spread_radius: px(0.0),
                },
                BoxShadow {
                    color: rgba(0x0000000F).into(),
                    offset: point(px(0.0), px(2.0)),
                    blur_radius: px(6.0),
                    spread_radius: px(0.0),
                },
            ]
        }
    }

    pub fn struck_text_color(&self, tone: TaskTone) -> Option<Hsla> {
        match tone {
            TaskTone::Active => None,
            TaskTone::Done => Some(self.text_secondary),
            TaskTone::Cancelled => Some(self.text_muted),
        }
    }

    pub fn pill_part_color(&self, part: PillPart) -> Hsla {
        match part {
            PillPart::Syntax => self.syntax,
            PillPart::Value | PillPart::Tag => self.text_secondary,
            PillPart::HighPriority => self.warning,
        }
    }

    pub fn pill_look(&self, state: PillState) -> PillLook {
        let none = Hsla::transparent_black();
        let (fill, border, text) = match state {
            PillState::Rest | PillState::Low => (none, self.pill_border, self.pill_text),
            PillState::Overdue => (self.danger_soft, self.danger_line, self.danger),
            PillState::Today => (none, self.accent_line, self.accent),
            PillState::High => (none, self.warning_line, self.warning),
            PillState::Tag => (self.tag_bg, self.tag_bg, self.pill_text),
            PillState::Done => (none, none, self.text_muted),
        };
        PillLook {
            fill,
            border,
            dashed: state == PillState::Low,
            text,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PillLook {
    pub fill: Hsla,
    pub border: Hsla,
    pub dashed: bool,
    pub text: Hsla,
}

impl Default for EditorTheme {
    fn default() -> Self {
        Self::light()
    }
}

impl EditorTheme {
    pub fn light() -> Self {
        Self {
            is_dark: false,
            bg: rgb(0xFCFCFB).into(),
            chrome: rgb(0xF1F0ED).into(),
            surface: rgb(0xFFFFFF).into(),
            surface_2: rgb(0xF6F5F2).into(),
            hover: rgba(0x0000000C).into(),
            border: rgb(0xE4E2DD).into(),
            border_strong: rgb(0xCFCCC5).into(),
            text: rgb(0x1D1C1A).into(),
            text_secondary: rgb(0x4C4A45).into(),
            text_muted: rgb(0x68655F).into(),
            syntax: rgb(0x6E6A63).into(),
            faint: rgb(0xB9B6AF).into(),
            accent: rgb(0x2E59B5).into(),
            accent_ink: rgb(0xFFFFFF).into(),
            accent_soft: rgb(0xE7EDF9).into(),
            accent_line: rgba(0x2E59B552).into(),
            link: rgb(0x2A56B0).into(),
            link_underline: rgba(0x2A56B061).into(),
            selection: rgb(0xD5E0F6).into(),
            caret: rgb(0x2E59B5).into(),
            cursor_line: rgba(0x2E59B50D).into(),
            code_bg: rgb(0xF4F3EF).into(),
            code_kw: rgb(0x2E59B5).into(),
            code_str: rgb(0x2A7548).into(),
            code_num: rgb(0x8F560A).into(),
            code_com: rgb(0x6E6A63).into(),
            code_fn: rgb(0x6A3FA6).into(),
            danger: rgb(0xB3322A).into(),
            danger_soft: rgb(0xFBEAE7).into(),
            danger_line: rgba(0xB3322A61).into(),
            warning: rgb(0x8F560A).into(),
            warning_soft: rgb(0xFBF1E0).into(),
            warning_line: rgba(0x8F560A61).into(),
            success: rgb(0x2A7548).into(),
            success_soft: rgb(0xE4F2E9).into(),
            diff_add_bg: rgb(0xE3F2E7).into(),
            diff_add_text: rgb(0x1D6638).into(),
            diff_add_mark: rgb(0xBFE3CA).into(),
            diff_del_bg: rgb(0xFBE6E2).into(),
            diff_del_text: rgb(0xA0291F).into(),
            diff_del_mark: rgb(0xF3C3BC).into(),
            pill_border: rgb(0xDBD8D2).into(),
            pill_text: rgb(0x5A5752).into(),
            tag_bg: rgb(0xEFEEEA).into(),
            scrim: rgba(0xF0EFEC73).into(),
            body_font_family: crate::fonts::BUNDLED_BODY_FAMILY,
            math_font_family: "STIX Two Math",
            mono_font_family: "Menlo",
            ui_font_family: ".SystemUIFont",
            body_font_size: 17.0,
            body_line_height: 28.0,
            max_measure: 680.0,
        }
    }

    pub fn dark() -> Self {
        Self {
            is_dark: true,
            bg: rgb(0x1B1B1A).into(),
            chrome: rgb(0x232321).into(),
            surface: rgb(0x2A2A28).into(),
            surface_2: rgb(0x20201F).into(),
            hover: rgba(0xFFFFFF0D).into(),
            border: rgb(0x353431).into(),
            border_strong: rgb(0x4A4844).into(),
            text: rgb(0xE8E6E1).into(),
            text_secondary: rgb(0xBDBAB3).into(),
            text_muted: rgb(0x999690).into(),
            syntax: rgb(0x9C9992).into(),
            faint: rgb(0x5C5A56).into(),
            accent: rgb(0x86A8F0).into(),
            accent_ink: rgb(0x14213D).into(),
            accent_soft: rgb(0x212C44).into(),
            accent_line: rgba(0x86A8F066).into(),
            link: rgb(0x8DAEF2).into(),
            link_underline: rgba(0x8DAEF266).into(),
            selection: rgb(0x2E3D60).into(),
            caret: rgb(0x9DB8F4).into(),
            cursor_line: rgba(0x86A8F00F).into(),
            code_bg: rgb(0x232321).into(),
            code_kw: rgb(0x8DAEF2).into(),
            code_str: rgb(0x8FCBA4).into(),
            code_num: rgb(0xE2AA55).into(),
            code_com: rgb(0x9C9992).into(),
            code_fn: rgb(0xC3A6F0).into(),
            danger: rgb(0xF07D72).into(),
            danger_soft: rgb(0x3A2320).into(),
            danger_line: rgba(0xF07D726B).into(),
            warning: rgb(0xE2AA55).into(),
            warning_soft: rgb(0x372B1A).into(),
            warning_line: rgba(0xE2AA556B).into(),
            success: rgb(0x74C493).into(),
            success_soft: rgb(0x1E3226).into(),
            diff_add_bg: rgb(0x1C3024).into(),
            diff_add_text: rgb(0x8FD3A8).into(),
            diff_add_mark: rgb(0x2A4A35).into(),
            diff_del_bg: rgb(0x3A201D).into(),
            diff_del_text: rgb(0xF29A90).into(),
            diff_del_mark: rgb(0x5A2C27).into(),
            pill_border: rgb(0x43423E).into(),
            pill_text: rgb(0xB3B0A9).into(),
            tag_bg: rgb(0x2E2E2B).into(),
            scrim: rgba(0x0A0A0A47).into(),
            body_font_family: crate::fonts::BUNDLED_BODY_FAMILY,
            math_font_family: "STIX Two Math",
            mono_font_family: "Menlo",
            ui_font_family: ".SystemUIFont",
            body_font_size: 17.0,
            body_line_height: 28.0,
            max_measure: 680.0,
        }
    }

    pub fn for_appearance(appearance: WindowAppearance) -> Self {
        match appearance {
            WindowAppearance::Dark | WindowAppearance::VibrantDark => Self::dark(),
            WindowAppearance::Light | WindowAppearance::VibrantLight => Self::light(),
        }
    }

    pub fn with_body_font_size(mut self, size: f32) -> Self {
        self.set_body_font_size(size);
        self
    }

    pub fn set_body_font_size(&mut self, size: f32) {
        let clamped = AppSettings::clamp_font_size(size);
        self.body_font_size = clamped;
        self.body_line_height = (clamped * (28.0 / DEFAULT_BODY_FONT_SIZE)).round();
    }

    pub fn font_scale(&self) -> f32 {
        self.body_font_size / DEFAULT_BODY_FONT_SIZE
    }

    fn body_font(&self, weight: FontWeight, emphasis: Emphasis) -> Font {
        Font {
            weight: if emphasis.bold {
                FontWeight::BOLD
            } else {
                weight
            },
            style: if emphasis.italic {
                FontStyle::Italic
            } else {
                FontStyle::Normal
            },
            ..font(self.body_font_family)
        }
    }

    pub fn math_font(&self, style: MathFontStyle) -> Font {
        match style {
            MathFontStyle::MathItalic => Font {
                style: FontStyle::Italic,
                ..font(self.math_font_family)
            },
            MathFontStyle::MathRoman => font(self.math_font_family),
            MathFontStyle::TextRoman => self.body_font(FontWeight::NORMAL, Emphasis::NONE),
            MathFontStyle::MathBold => Font {
                weight: FontWeight::BOLD,
                ..font(self.math_font_family)
            },
        }
    }

    pub fn font_for_style(&self, style: RunStyle) -> Font {
        match style {
            RunStyle::Heading(_, emphasis) => self.body_font(FontWeight::SEMIBOLD, emphasis),
            RunStyle::Code
            | RunStyle::SyntaxRevealed
            | RunStyle::ListMarker
            | RunStyle::MathSource
            | RunStyle::MathError
            | RunStyle::Frontmatter => font(self.mono_font_family),
            RunStyle::Body(emphasis)
            | RunStyle::LinkLabel(emphasis)
            | RunStyle::BlockQuote(emphasis) => self.body_font(FontWeight::NORMAL, emphasis),
            RunStyle::CollapsedSummary | RunStyle::PillToken | RunStyle::InvalidToken => Font {
                weight: FontWeight::MEDIUM,
                ..font(self.ui_font_family)
            },
        }
    }

    pub fn font_size_for_style(&self, style: RunStyle) -> Pixels {
        let scale = self.font_scale();
        let size = match style {
            RunStyle::Heading(1, _) => 31.0 * scale,
            RunStyle::Heading(2, _) => 22.0 * scale,
            RunStyle::Heading(3, _) => 18.5 * scale,
            RunStyle::Heading(..) => self.body_font_size,
            RunStyle::Code => self.body_font_size * 0.84,
            RunStyle::SyntaxRevealed | RunStyle::ListMarker => self.body_font_size * 0.82,
            RunStyle::MathSource
            | RunStyle::MathError
            | RunStyle::Frontmatter
            | RunStyle::CollapsedSummary => 13.0 * scale,
            RunStyle::PillToken | RunStyle::InvalidToken => PILL_FONT_SIZE * scale,
            RunStyle::Body(_) | RunStyle::LinkLabel(_) | RunStyle::BlockQuote(_) => {
                self.body_font_size
            }
        };
        px(size)
    }

    pub fn line_height_for_style(&self, style: RunStyle) -> f32 {
        let scale = self.font_scale();
        match style {
            RunStyle::Heading(1, _) => 39.0 * scale,
            RunStyle::Heading(2, _) => 29.0 * scale,
            RunStyle::Heading(3, _) => 25.0 * scale,
            RunStyle::Heading(..) => 26.0 * scale,
            RunStyle::Code
            | RunStyle::SyntaxRevealed
            | RunStyle::ListMarker
            | RunStyle::MathSource
            | RunStyle::MathError
            | RunStyle::Frontmatter => 21.5 * scale,
            _ => self.body_line_height,
        }
    }

    pub fn color_for_style(&self, style: RunStyle) -> Hsla {
        match style {
            RunStyle::Body(_) | RunStyle::Heading(..) => self.text,
            RunStyle::Code => self.text_secondary,
            RunStyle::SyntaxRevealed | RunStyle::Frontmatter | RunStyle::PillToken => self.syntax,
            RunStyle::LinkLabel(_) => self.link,
            RunStyle::MathSource => self.accent,
            RunStyle::InvalidToken | RunStyle::MathError => self.danger,
            RunStyle::BlockQuote(_) | RunStyle::CollapsedSummary | RunStyle::ListMarker => {
                self.text_muted
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CORE_TEXT_WEIGHTS: [f32; 9] = [-0.7, -0.5, -0.23, 0.0, 0.2, 0.3, 0.4, 0.6, 0.8];
    const REGULAR: f32 = 0.0;
    const MEDIUM: f32 = 0.23;
    const SEMIBOLD: f32 = 0.3;
    const BOLD: f32 = 0.4;

    fn css_weight(core_text: f32) -> f32 {
        let above = CORE_TEXT_WEIGHTS.partition_point(|weight| *weight <= core_text);
        let below = above - 1;
        let step = CORE_TEXT_WEIGHTS[above] - CORE_TEXT_WEIGHTS[below];
        (below as f32 + (core_text - CORE_TEXT_WEIGHTS[below]) / step) * 100.0 + 100.0
    }

    fn matched_face(faces: &[f32], query: FontWeight) -> f32 {
        let css = |face: &&f32| css_weight(**face);
        let query = query.0;
        if let Some(exact) = faces.iter().find(|face| css(face) == query) {
            return *exact;
        }
        if (450.0..=500.0).contains(&query)
            && let Some(regular) = faces.iter().find(|face| css(face) == 400.0)
        {
            return *regular;
        }
        let heavier = faces
            .iter()
            .filter(|face| css(face) >= query)
            .min_by(|a, b| css(a).total_cmp(&css(b)));
        let lighter = faces
            .iter()
            .filter(|face| css(face) <= query)
            .max_by(|a, b| css(a).total_cmp(&css(b)));
        let preferred = if query > 500.0 {
            heavier.or(lighter)
        } else {
            lighter.or(heavier)
        };
        *preferred.expect("a face")
    }

    #[test]
    fn the_system_ui_medium_weight_selects_the_medium_face() {
        let faces = [REGULAR, MEDIUM, SEMIBOLD, BOLD];
        assert!((css_weight(MEDIUM) - 530.0).abs() < 0.1);
        assert_eq!(matched_face(&faces, FontWeight::MEDIUM), REGULAR);
        assert_eq!(matched_face(&faces, SYSTEM_UI_MEDIUM), MEDIUM);
        assert_eq!(matched_face(&faces, FontWeight::SEMIBOLD), SEMIBOLD);
        assert!(SYSTEM_UI_MEDIUM.0 > 500.0);
        assert!(SYSTEM_UI_MEDIUM.0 < css_weight(MEDIUM) - 1.0);
    }
}
