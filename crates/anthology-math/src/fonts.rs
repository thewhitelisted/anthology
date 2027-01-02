use std::fmt;

use rustybuzz::ttf_parser::{self, GlyphId, math};
use rustybuzz::{Face, UnicodeBuffer};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MathFont {
    Math,
    Text,
    TextBold,
}

#[derive(Clone, Copy)]
pub struct MathFontData {
    pub math: &'static [u8],
    pub text: &'static [u8],
    pub text_bold: &'static [u8],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MathFontError {
    Unreadable(MathFont),
    NoMathTable,
}

impl fmt::Display for MathFontError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unreadable(font) => write!(f, "the {font:?} font cannot be read"),
            Self::NoMathTable => f.write_str("the math font has no MATH table"),
        }
    }
}

impl std::error::Error for MathFontError {}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum OutlineSegment {
    MoveTo([f32; 2]),
    LineTo([f32; 2]),
    CurveTo([f32; 2], [f32; 2], [f32; 2]),
    Close,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Ink {
    pub left: f32,
    pub top: f32,
    pub right: f32,
    pub bottom: f32,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct RunMetrics {
    pub advance: f32,
    pub italic: f32,
    pub accent_x: f32,
    pub ink: Option<Ink>,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Constants {
    pub script_scale: f32,
    pub script_script_scale: f32,
    pub space_after_script: f32,
    pub axis_height: f32,
    pub accent_base_height: f32,
    pub fraction_rule: f32,
    pub radical_rule: f32,
    pub overbar_rule: f32,
    pub underbar_rule: f32,
}

impl Constants {
    fn read(table: math::Constants<'_>, scale: f32) -> Self {
        let length = |value: math::MathValue<'_>| f32::from(value.value) * scale;
        Self {
            script_scale: f32::from(table.script_percent_scale_down()) / 100.0,
            script_script_scale: f32::from(table.script_script_percent_scale_down()) / 100.0,
            space_after_script: length(table.space_after_script()),
            axis_height: length(table.axis_height()),
            accent_base_height: length(table.accent_base_height()),
            fraction_rule: length(table.fraction_rule_thickness()),
            radical_rule: length(table.radical_rule_thickness()),
            overbar_rule: length(table.overbar_rule_thickness()),
            underbar_rule: length(table.underbar_rule_thickness()),
        }
    }
}

pub struct MathFonts {
    pub(crate) constants: Constants,
    math: Face<'static>,
    math_table: math::Table<'static>,
    text: Face<'static>,
    text_bold: Face<'static>,
}

impl MathFonts {
    pub fn new(data: MathFontData) -> Result<Self, MathFontError> {
        let face = |bytes, font| Face::from_slice(bytes, 0).ok_or(MathFontError::Unreadable(font));
        let math = face(data.math, MathFont::Math)?;
        let math_table = math.tables().math.ok_or(MathFontError::NoMathTable)?;
        let constants = math_table.constants.ok_or(MathFontError::NoMathTable)?;
        Ok(Self {
            constants: Constants::read(constants, em_scale(&math)),
            math,
            math_table,
            text: face(data.text, MathFont::Text)?,
            text_bold: face(data.text_bold, MathFont::TextBold)?,
        })
    }

    fn face(&self, font: MathFont) -> &Face<'static> {
        match font {
            MathFont::Math => &self.math,
            MathFont::Text => &self.text,
            MathFont::TextBold => &self.text_bold,
        }
    }

    pub(crate) fn has_glyph(&self, font: MathFont, ch: char) -> bool {
        self.face(font)
            .glyph_index(ch)
            .is_some_and(|glyph| glyph.0 != 0)
    }

    pub fn advance(&self, font: MathFont, text: &str) -> f32 {
        self.run(font, text).advance
    }

    pub(crate) fn run(&self, font: MathFont, text: &str) -> RunMetrics {
        let face = self.face(font);
        let mut chars = text.chars();
        if let (Some(ch), None) = (chars.next(), chars.next()) {
            let glyph = face.glyph_index(ch).unwrap_or_default();
            return match font {
                MathFont::Math => self.math_glyph(glyph),
                MathFont::Text | MathFont::TextBold => plain_glyph(face, glyph),
            };
        }
        let mut buffer = UnicodeBuffer::new();
        buffer.push_str(text);
        let shaped = rustybuzz::shape(face, &[], buffer);
        let scale = em_scale(face);
        let mut advance = 0.0;
        let mut ink: Option<Ink> = None;
        for (info, pos) in shaped.glyph_infos().iter().zip(shaped.glyph_positions()) {
            let glyph = GlyphId(u16::try_from(info.glyph_id).unwrap_or_default());
            if let Some(glyph_ink) = glyph_ink(face, glyph) {
                let dx = advance + pos.x_offset as f32 * scale;
                let dy = -(pos.y_offset as f32) * scale;
                let moved = Ink {
                    left: glyph_ink.left + dx,
                    top: glyph_ink.top + dy,
                    right: glyph_ink.right + dx,
                    bottom: glyph_ink.bottom + dy,
                };
                ink = Some(ink.map_or(moved, |ink| Ink {
                    left: ink.left.min(moved.left),
                    top: ink.top.min(moved.top),
                    right: ink.right.max(moved.right),
                    bottom: ink.bottom.max(moved.bottom),
                }));
            }
            advance += pos.x_advance as f32 * scale;
        }
        RunMetrics {
            advance,
            italic: 0.0,
            accent_x: advance * 0.5,
            ink,
        }
    }

    pub(crate) fn math_glyph(&self, glyph: GlyphId) -> RunMetrics {
        let plain = plain_glyph(&self.math, glyph);
        let scale = em_scale(&self.math);
        let info = self.math_table.glyph_info;
        let value = |values: Option<math::MathValues<'static>>| {
            values
                .and_then(|values| values.get(glyph))
                .map(|value| f32::from(value.value) * scale)
        };
        RunMetrics {
            italic: value(info.and_then(|info| info.italic_corrections)).unwrap_or(0.0),
            accent_x: value(info.and_then(|info| info.top_accent_attachments))
                .unwrap_or(plain.accent_x),
            ..plain
        }
    }

    pub(crate) fn accent_glyph(&self, mark: char, max_width: Option<f32>) -> (GlyphId, bool) {
        let base = self.math.glyph_index(mark).unwrap_or_default();
        let scale = em_scale(&self.math);
        let widest = max_width.and_then(|max_width| {
            self.math_table
                .variants?
                .horizontal_constructions
                .get(base)?
                .variants
                .into_iter()
                .filter(|variant| f32::from(variant.advance_measurement) * scale <= max_width)
                .last()
        });
        let glyph = widest.map_or(base, |variant| variant.variant_glyph);
        (glyph, glyph == base)
    }

    pub(crate) fn math_outline(&self, glyph: GlyphId) -> Vec<OutlineSegment> {
        let mut pen = OutlinePen {
            scale: em_scale(&self.math),
            last: [0.0; 2],
            segments: Vec::new(),
        };
        self.math.outline_glyph(glyph, &mut pen);
        pen.segments
    }
}

fn em_scale(face: &Face<'_>) -> f32 {
    1.0 / face.units_per_em() as f32
}

fn glyph_ink(face: &Face<'_>, glyph: GlyphId) -> Option<Ink> {
    let scale = em_scale(face);
    face.glyph_bounding_box(glyph).map(|ink| Ink {
        left: f32::from(ink.x_min) * scale,
        top: -f32::from(ink.y_max) * scale,
        right: f32::from(ink.x_max) * scale,
        bottom: -f32::from(ink.y_min) * scale,
    })
}

fn plain_glyph(face: &Face<'_>, glyph: GlyphId) -> RunMetrics {
    let advance = f32::from(face.glyph_hor_advance(glyph).unwrap_or(0)) * em_scale(face);
    RunMetrics {
        advance,
        italic: 0.0,
        accent_x: advance * 0.5,
        ink: glyph_ink(face, glyph),
    }
}

struct OutlinePen {
    scale: f32,
    last: [f32; 2],
    segments: Vec<OutlineSegment>,
}

impl OutlinePen {
    fn at(&self, x: f32, y: f32) -> [f32; 2] {
        [x * self.scale, -y * self.scale]
    }
}

impl ttf_parser::OutlineBuilder for OutlinePen {
    fn move_to(&mut self, x: f32, y: f32) {
        self.last = self.at(x, y);
        self.segments.push(OutlineSegment::MoveTo(self.last));
    }

    fn line_to(&mut self, x: f32, y: f32) {
        self.last = self.at(x, y);
        self.segments.push(OutlineSegment::LineTo(self.last));
    }

    fn quad_to(&mut self, x1: f32, y1: f32, x: f32, y: f32) {
        let (from, control, to) = (self.last, self.at(x1, y1), self.at(x, y));
        let toward = |end: [f32; 2]| {
            [
                end[0] + (control[0] - end[0]) * 2.0 / 3.0,
                end[1] + (control[1] - end[1]) * 2.0 / 3.0,
            ]
        };
        self.segments
            .push(OutlineSegment::CurveTo(toward(from), toward(to), to));
        self.last = to;
    }

    fn curve_to(&mut self, x1: f32, y1: f32, x2: f32, y2: f32, x: f32, y: f32) {
        self.last = self.at(x, y);
        let segment = OutlineSegment::CurveTo(self.at(x1, y1), self.at(x2, y2), self.last);
        self.segments.push(segment);
    }

    fn close(&mut self) {
        self.segments.push(OutlineSegment::Close);
    }
}
