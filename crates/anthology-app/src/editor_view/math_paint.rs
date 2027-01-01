use anthology_math::{MathPrimitive, OutlineSegment, RenderedMath};
use gpui::{Bounds, Hsla, PaintQuad, PathBuilder, Pixels, Point, fill, point, px, size};

use super::{PaintedPath, PaintedTextRun, run_baseline_offset};
use crate::shaper::GpuiTextShaper;

pub(super) enum MathPaintItem {
    Glyphs(PaintedTextRun),
    Rule(PaintQuad),
    Path(PaintedPath),
}

pub(super) fn math_paint_items(
    rendered: &RenderedMath,
    shaper: &GpuiTextShaper,
    origin: Point<Pixels>,
    offset: (f32, f32),
    color: Hsla,
) -> impl Iterator<Item = MathPaintItem> {
    let (box_x, box_y) = offset;
    let at = move |x: f32, y: f32| point(origin.x + px(box_x + x), origin.y + px(box_y + y));
    rendered
        .primitives
        .iter()
        .filter_map(move |primitive| match primitive {
            MathPrimitive::GlyphRun {
                x,
                y,
                text,
                font_size,
                font,
            } => {
                let shaped = shaper.shape_math_glyph(text, *font_size, *font, color);
                let line_height = (*font_size * 1.2).max(12.0);
                let base = run_baseline_offset(&shaped, line_height);
                Some(MathPaintItem::Glyphs(PaintedTextRun {
                    origin: point(origin.x + px(box_x + *x), origin.y + px(box_y + *y - base)),
                    line_height: px(line_height),
                    shaped,
                }))
            }
            MathPrimitive::Rule {
                x,
                y,
                width,
                height,
            } => Some(MathPaintItem::Rule(fill(
                Bounds::new(at(*x, *y), size(px(*width), px(*height))),
                color,
            ))),
            MathPrimitive::StrokePath {
                points,
                stroke_width,
            } => {
                let mut points = points.iter().map(|&(x, y)| at(x, y));
                let mut builder = PathBuilder::stroke(px(*stroke_width));
                builder.move_to(points.next()?);
                for next in points {
                    builder.line_to(next);
                }
                let path = builder.build().ok()?;
                Some(MathPaintItem::Path(PaintedPath { path, color }))
            }
            MathPrimitive::Outline(outline) => {
                let size = outline.font_size;
                let at = |[x, y]: [f32; 2]| at(outline.x + x * size, outline.y + y * size);
                let mut builder = PathBuilder::fill();
                for segment in &outline.segments {
                    match *segment {
                        OutlineSegment::MoveTo(to) => builder.move_to(at(to)),
                        OutlineSegment::LineTo(to) => builder.line_to(at(to)),
                        OutlineSegment::CurveTo(a, b, to) => {
                            builder.cubic_bezier_to(at(to), at(a), at(b));
                        }
                        OutlineSegment::Close => builder.close(),
                    }
                }
                let path = builder.build().ok()?;
                Some(MathPaintItem::Path(PaintedPath { path, color }))
            }
        })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use anthology_math::{GlyphOutline, MathFont};
    use gpui::{Corners, Edges, TestAppContext, red};
    use jiff::civil::Date;

    use super::*;
    use crate::theme::EditorTheme;

    fn fixture() -> RenderedMath {
        RenderedMath {
            width: 60.0,
            height: 40.0,
            baseline: 30.0,
            primitives: vec![
                MathPrimitive::GlyphRun {
                    x: 1.0,
                    y: 30.0,
                    text: "x".to_owned(),
                    font_size: 20.0,
                    font: MathFont::Math,
                },
                MathPrimitive::GlyphRun {
                    x: 20.0,
                    y: 12.0,
                    text: "if".to_owned(),
                    font_size: 8.0,
                    font: MathFont::TextBold,
                },
                MathPrimitive::Rule {
                    x: 2.0,
                    y: 3.0,
                    width: 40.0,
                    height: 1.5,
                },
                MathPrimitive::StrokePath {
                    points: Vec::new(),
                    stroke_width: 1.0,
                },
                MathPrimitive::StrokePath {
                    points: vec![(0.0, 0.0), (4.0, 6.0)],
                    stroke_width: 1.25,
                },
                MathPrimitive::Outline(GlyphOutline {
                    x: 5.0,
                    y: 7.0,
                    font_size: 10.0,
                    glyph: 1,
                    segments: vec![
                        OutlineSegment::MoveTo([0.0, 0.0]),
                        OutlineSegment::LineTo([0.5, 0.0]),
                        OutlineSegment::CurveTo([0.6, 0.1], [0.6, 0.2], [0.5, 0.3]),
                        OutlineSegment::Close,
                    ],
                }),
            ],
        }
    }

    fn stroke(width: f32, points: [(f32, f32); 2]) -> PathBuilder {
        let mut builder = PathBuilder::stroke(px(width));
        builder.move_to(point(px(points[0].0), px(points[0].1)));
        builder.line_to(point(px(points[1].0), px(points[1].1)));
        builder
    }

    fn outline() -> PathBuilder {
        let at = |x, y| point(px(x), px(y));
        let mut builder = PathBuilder::fill();
        builder.move_to(at(115.0, 212.0));
        builder.line_to(at(120.0, 212.0));
        builder.cubic_bezier_to(at(120.0, 215.0), at(121.0, 213.0), at(121.0, 214.0));
        builder.close();
        builder
    }

    #[gpui::test]
    fn each_primitive_paints_at_its_offset_in_the_given_colour(cx: &mut TestAppContext) {
        let cx = cx.add_empty_window();
        cx.update(|window, _| {
            let theme = EditorTheme::default();
            let color = red();
            assert_ne!(color, theme.text);
            let shaper = GpuiTextShaper::new(
                window.text_system().clone(),
                theme,
                Date::constant(2026, 12, 31),
            );
            let origin = point(px(100.0), px(200.0));
            let items: Vec<_> =
                math_paint_items(&fixture(), &shaper, origin, (10.0, 5.0), color).collect();
            let [
                MathPaintItem::Glyphs(large),
                MathPaintItem::Glyphs(small),
                MathPaintItem::Rule(rule),
                MathPaintItem::Path(line),
                MathPaintItem::Path(mark),
            ] = items.as_slice()
            else {
                panic!("the empty stroke is skipped and the order is kept");
            };
            for (run, text, font_size, font, at, line_height) in [
                (large, "x", 20.0, MathFont::Math, (111.0, 210.0), 24.0),
                (small, "if", 8.0, MathFont::TextBold, (130.0, 205.8), 12.0),
            ] {
                assert_eq!(run.origin.x, px(at.0), "{text}");
                assert!((run.origin.y - px(at.1)).abs() < px(0.001), "{text}");
                assert_eq!(run.line_height, px(line_height), "{text}");
                let same = shaper.shape_math_glyph(text, font_size, font, color);
                assert!(Arc::ptr_eq(&run.shaped, &same), "{text}: font or colour");
            }
            let bounds = Bounds::new(point(px(112.0), px(208.0)), size(px(40.0), px(1.5)));
            assert_eq!(rule.bounds, bounds);
            assert_eq!(rule.background, color.into());
            assert_eq!(rule.border_widths, Edges::default());
            assert_eq!(rule.corner_radii, Corners::default());
            for (path, expected) in [
                (line, stroke(1.25, [(110.0, 205.0), (114.0, 211.0)])),
                (mark, outline()),
            ] {
                let expected = expected.build().expect("the expected path builds");
                assert_eq!(format!("{:?}", path.path), format!("{expected:?}"));
                assert_eq!(path.color, color);
            }
        });
    }
}
