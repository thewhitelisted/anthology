use std::cell::RefCell;
use std::collections::HashMap;

use gpui::{
    Bounds, Font, FontId, Hsla, ShapedLine, SharedString, TextRun, WindowTextSystem, font, px,
};

use super::fit::OutlineInk;
use super::rows::{
    MeasureTitle, OUTLINE_ROW_LINE_H, OUTLINE_ROW_PAD_Y, OutlineRow, TitleLines, is_right_to_left,
    title_lines,
};
use crate::editor_view::run_baseline_offset;
use crate::shaper::pixels_to_f32;
use crate::theme::SYSTEM_UI_MEDIUM;

pub(super) const ROW_FONT_SIZE: f32 = 11.5;

pub(super) struct RowFonts {
    rest: Font,
    current: Font,
}

impl RowFonts {
    pub(super) fn new(family: &'static str) -> Self {
        Self {
            rest: font(family),
            current: Font {
                weight: SYSTEM_UI_MEDIUM,
                ..font(family)
            },
        }
    }

    pub(super) fn of_row(&self, is_current: bool) -> &Font {
        if is_current {
            &self.current
        } else {
            &self.rest
        }
    }
}

pub(super) fn title_run(font: &Font, color: Hsla, len: usize) -> TextRun {
    TextRun {
        len,
        font: font.clone(),
        color,
        background_color: None,
        underline: None,
        strikethrough: None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct LineInk {
    left: f32,
    right: f32,
    top: f32,
    bottom: f32,
}

pub(super) trait MeasureText {
    fn width(&self, font: &Font, text: &str) -> f32;
    fn first_break(&self, font: &Font, text: &str, room: f32) -> Option<usize>;
    fn ink(&self, font: &Font, text: &str) -> LineInk;
}

struct InFont<'a, M> {
    measure: &'a M,
    font: &'a Font,
}

impl<M: MeasureText> MeasureTitle for InFont<'_, M> {
    fn width(&self, text: &str) -> f32 {
        self.measure.width(self.font, text)
    }

    fn first_break(&self, text: &str, room: f32) -> Option<usize> {
        self.measure.first_break(self.font, text, room)
    }
}

#[derive(Debug)]
pub(super) struct MeasuredTitle {
    pub(super) shown: TitleLines,
    ink: OutlineInk,
}

pub(super) fn measure_title(
    title: &str,
    room: f32,
    fonts: &RowFonts,
    measure: &impl MeasureText,
) -> MeasuredTitle {
    let [rest, current] = [false, true].map(|is_current| fonts.of_row(is_current));
    let shown = title_lines(
        title,
        room,
        &InFont {
            measure,
            font: current,
        },
    );
    let at_rest: Vec<LineInk> = shown
        .lines
        .iter()
        .map(|line| measure.ink(rest, line))
        .collect();
    let right_current = shown
        .lines
        .iter()
        .map(|line| measure.ink(current, line).right)
        .fold(0.0, f32::max);
    let last_line_top = OUTLINE_ROW_LINE_H * shown.lines.len().saturating_sub(1) as f32;
    let ink = OutlineInk {
        left: at_rest
            .iter()
            .map(|line| line.left)
            .reduce(f32::min)
            .unwrap_or(0.0),
        right_rest: at_rest.iter().map(|line| line.right).fold(0.0, f32::max),
        right_current,
        top: at_rest.first().map_or(0.0, |line| line.top),
        bottom: last_line_top + at_rest.last().map_or(0.0, |line| line.bottom),
    };
    MeasuredTitle { shown, ink }
}

pub(super) fn list_ink<'a>(
    rows: &[OutlineRow],
    title: impl Fn(&OutlineRow) -> &'a MeasuredTitle,
) -> OutlineInk {
    let inks = || rows.iter().map(|row| title(row).ink);
    let text_top = |row: &OutlineRow| row.top + OUTLINE_ROW_PAD_Y;
    OutlineInk {
        left: inks().map(|ink| ink.left).reduce(f32::min).unwrap_or(0.0),
        right_rest: inks().map(|ink| ink.right_rest).fold(0.0, f32::max),
        right_current: inks().map(|ink| ink.right_current).fold(0.0, f32::max),
        top: rows
            .first()
            .map_or(0.0, |row| text_top(row) + title(row).ink.top),
        bottom: rows
            .last()
            .map_or(0.0, |row| text_top(row) + title(row).ink.bottom),
    }
}

fn ink_sides(
    text: &str,
    glyphs: &[(f32, usize)],
    width: f32,
    glyph_sides: impl Fn(char) -> Option<(f32, f32)>,
) -> (f32, f32) {
    let sides = || {
        glyphs.iter().filter_map(|&(x, index)| {
            let ch = text.get(index..)?.chars().next()?;
            if ch.is_whitespace() {
                return None;
            }
            let own = if is_right_to_left(ch) {
                None
            } else {
                glyph_sides(ch)
            };
            Some(match own {
                Some((left, right)) => (x + left, x + right),
                None => {
                    let next = glyphs
                        .iter()
                        .map(|&(next, _)| next)
                        .filter(|next| *next > x)
                        .fold(width, f32::min);
                    (x, next)
                }
            })
        })
    };
    (
        sides().map(|side| side.0).reduce(f32::min).unwrap_or(0.0),
        sides().map(|side| side.1).reduce(f32::max).unwrap_or(width),
    )
}

type GlyphBounds = HashMap<(FontId, char), Option<Bounds<f32>>>;

pub(super) struct WindowText<'a> {
    system: &'a WindowTextSystem,
    glyphs: RefCell<GlyphBounds>,
}

impl<'a> WindowText<'a> {
    pub(super) fn new(system: &'a WindowTextSystem) -> Self {
        Self {
            system,
            glyphs: RefCell::default(),
        }
    }

    fn shape(&self, font: &Font, text: &str) -> ShapedLine {
        self.system.shape_line(
            SharedString::from(text.to_owned()),
            px(ROW_FONT_SIZE),
            &[title_run(font, gpui::black(), text.len())],
            None,
        )
    }

    fn glyph(&self, font: FontId, ch: char) -> Option<Bounds<f32>> {
        *self
            .glyphs
            .borrow_mut()
            .entry((font, ch))
            .or_insert_with(|| {
                self.system
                    .typographic_bounds(font, px(ROW_FONT_SIZE), ch)
                    .ok()
                    .map(|bounds| bounds.map(pixels_to_f32))
            })
    }
}

impl MeasureText for WindowText<'_> {
    fn width(&self, font: &Font, text: &str) -> f32 {
        pixels_to_f32(self.shape(font, text).width)
    }

    fn first_break(&self, font: &Font, text: &str, room: f32) -> Option<usize> {
        let lines = self
            .system
            .shape_text(
                SharedString::from(text.to_owned()),
                px(ROW_FONT_SIZE),
                &[title_run(font, gpui::black(), text.len())],
                Some(px(room)),
                None,
            )
            .ok()?;
        let line = lines.first()?;
        let boundary = line.wrap_boundaries().first()?;
        let run = line.runs().get(boundary.run_ix)?;
        Some(run.glyphs.get(boundary.glyph_ix)?.index)
    }

    fn ink(&self, font: &Font, text: &str) -> LineInk {
        let shaped = self.shape(font, text);
        let font_id = self.system.resolve_font(font);
        let glyphs: Vec<(f32, usize)> = shaped
            .runs
            .iter()
            .flat_map(|run| &run.glyphs)
            .map(|glyph| (pixels_to_f32(glyph.position.x), glyph.index))
            .collect();
        let (left, right) = ink_sides(text, &glyphs, pixels_to_f32(shaped.width), |ch| {
            self.glyph(font_id, ch)
                .map(|bounds| (bounds.origin.x, bounds.right()))
        });
        let baseline = run_baseline_offset(&shaped, OUTLINE_ROW_LINE_H);
        let visible = || {
            text.chars()
                .filter(|ch| !ch.is_whitespace())
                .filter_map(|ch| self.glyph(font_id, ch))
        };
        LineInk {
            left,
            right,
            top: baseline
                - visible()
                    .map(|bounds| bounds.origin.y + bounds.size.height)
                    .reduce(f32::max)
                    .unwrap_or(baseline),
            bottom: baseline
                - visible()
                    .map(|bounds| bounds.origin.y)
                    .reduce(f32::min)
                    .unwrap_or(0.0),
        }
    }
}

#[cfg(test)]
mod tests {
    use gpui::FontWeight;

    use super::*;

    #[test]
    fn rows_differ_only_in_weight_and_every_run_keeps_its_row_font() {
        let fonts = RowFonts::new(".SystemUIFont");
        assert_eq!(fonts.of_row(false).weight, FontWeight::NORMAL);
        assert_eq!(fonts.of_row(true).weight, SYSTEM_UI_MEDIUM);
        assert_eq!(fonts.of_row(true).family, fonts.of_row(false).family);
        for is_current in [false, true] {
            let font = fonts.of_row(is_current);
            let measured = title_run(font, gpui::black(), 5);
            let painted = title_run(font, gpui::white(), 5);
            assert_eq!(measured.font, *font);
            assert_eq!(painted.font, *font);
        }
    }

    struct WiderWhenMedium;

    impl MeasureText for WiderWhenMedium {
        fn width(&self, font: &Font, text: &str) -> f32 {
            let advance = if font.weight == SYSTEM_UI_MEDIUM {
                1.25
            } else {
                1.0
            };
            text.chars().count() as f32 * advance
        }

        fn first_break(&self, font: &Font, text: &str, room: f32) -> Option<usize> {
            text.match_indices(' ')
                .map(|(at, _)| at)
                .take_while(|at| self.width(font, &text[..*at]) <= room)
                .last()
                .map(|at| at + 1)
        }

        fn ink(&self, font: &Font, text: &str) -> LineInk {
            LineInk {
                left: 0.5,
                right: self.width(font, text),
                top: 3.0,
                bottom: 11.0,
            }
        }
    }

    #[test]
    fn titles_wrap_and_are_cut_at_the_weight_of_the_current_row() {
        let fonts = RowFonts::new(".SystemUIFont");
        let measured = |title: &str| measure_title(title, 10.0, &fonts, &WiderWhenMedium);
        let wrapped = measured("nine char");
        assert_eq!(wrapped.shown.lines, ["nine", "char"]);
        assert_eq!(
            wrapped.ink,
            OutlineInk {
                left: 0.5,
                right_rest: 4.0,
                right_current: 5.0,
                top: 3.0,
                bottom: 25.0,
            }
        );
        let cut = measured("abcdefgh ijklmnopq");
        assert_eq!(cut.shown.lines, ["abcdefgh", "ijklmno\u{2026}"]);
        assert!(cut.shown.is_clipped);
        assert_eq!((cut.ink.right_rest, cut.ink.right_current), (8.0, 10.0));
    }

    fn sides(text: &str, visual: &[usize]) -> (f32, f32) {
        let glyphs: Vec<(f32, usize)> = visual
            .iter()
            .enumerate()
            .map(|(at, &nth)| {
                let (index, _) = text.char_indices().nth(nth).expect("character");
                (at as f32 * 7.0, index)
            })
            .collect();
        ink_sides(text, &glyphs, glyphs.len() as f32 * 7.0, |ch| match ch {
            '\u{5d0}'..='\u{6ff}' => Some((-9.0, 30.0)),
            '\u{6f22}' => None,
            _ => Some((0.5, 6.0)),
        })
    }

    #[test]
    fn ink_reaches_the_rightmost_glyph_whichever_way_the_title_reads() {
        for (text, visual, expected) in [
            ("Part 1", &[0, 1, 2, 3, 4, 5][..], (0.5, 41.0)),
            ("\u{5e4}\u{5e8}\u{5e7} 1", &[4, 3, 2, 1, 0], (0.5, 35.0)),
            (
                "\u{645}\u{627}\u{647}\u{648}\u{61f}",
                &[4, 3, 2, 1, 0],
                (0.0, 35.0),
            ),
            (
                "\u{5db}\u{5ea}\u{5d9}\u{5d1}\u{5d4}\u{2026}",
                &[5, 4, 3, 2, 1, 0],
                (0.5, 42.0),
            ),
            ("API \u{5e9}\u{5dc}", &[0, 1, 2, 3, 5, 4], (0.5, 42.0)),
            ("\u{5e9}\u{5dc} API", &[3, 4, 5, 2, 1, 0], (0.5, 42.0)),
            ("\u{5e9}\u{5dc} v2", &[3, 4, 2, 1, 0], (0.5, 35.0)),
            ("\u{5e9} a", &[2, 1, 0], (0.5, 21.0)),
            ("a\u{6f22}", &[0, 1], (0.5, 14.0)),
        ] {
            assert_eq!(sides(text, visual), expected, "{text:?}");
        }
        assert_eq!(ink_sides("", &[], 0.0, |_| None), (0.0, 0.0));
    }
}
