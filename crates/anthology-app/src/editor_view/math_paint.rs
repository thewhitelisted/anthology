use anthology_math::{MathPrimitive, RenderedMath};
use gpui::{Bounds, Hsla, PaintQuad, PathBuilder, Pixels, Point, fill, point, px, size};

use super::{PaintedPath, PaintedTextRun, run_baseline_offset};
use crate::shaper::GpuiTextShaper;

pub(super) enum MathPaintItem {
    Glyphs(PaintedTextRun),
    Rule(PaintQuad),
    Stroke(PaintedPath),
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
                style,
            } => {
                let shaped = shaper.shape_math_glyph(text, *font_size, *style, color);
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
                Some(MathPaintItem::Stroke(PaintedPath { path, color }))
            }
        })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use anthology_math::MathFontStyle::{self, MathBold, MathItalic, MathRoman, TextRoman};
    use anthology_math::{MathStyle, render_math};
    use gpui::{Corners, Edges, TestAppContext};
    use jiff::civil::Date;

    use super::*;
    use crate::theme::{EditorTheme, TaskTone};

    const INLINE_SIZE: f32 = 17.34;
    const DISPLAY_SIZE: f32 = 16.49;

    enum Expected {
        Glyphs {
            x: f32,
            y: f32,
            line_height: f32,
            text: &'static str,
            font_size: f32,
            style: MathFontStyle,
        },
        Rule {
            x: f32,
            y: f32,
            width: f32,
            height: f32,
        },
        Stroke {
            points: Vec<(f32, f32)>,
            width: f32,
        },
    }

    struct Case {
        tex: &'static str,
        display: bool,
        origin: (f32, f32),
        offset: (f32, f32),
        expected: Vec<Expected>,
    }

    fn glyphs(
        x: f32,
        y: f32,
        line_height: f32,
        text: &'static str,
        font_size: f32,
        style: MathFontStyle,
    ) -> Expected {
        Expected::Glyphs {
            x,
            y,
            line_height,
            text,
            font_size,
            style,
        }
    }

    fn rule(x: f32, y: f32, width: f32, height: f32) -> Expected {
        Expected::Rule {
            x,
            y,
            width,
            height,
        }
    }

    fn stroke(points: &[(f32, f32)], width: f32) -> Expected {
        Expected::Stroke {
            points: points.to_vec(),
            width,
        }
    }

    fn assert_item(
        item: &MathPaintItem,
        expected: &Expected,
        shaper: &GpuiTextShaper,
        color: Hsla,
        at: &str,
    ) {
        match (item, expected) {
            (
                MathPaintItem::Glyphs(run),
                Expected::Glyphs {
                    x,
                    y,
                    line_height,
                    text,
                    font_size,
                    style,
                },
            ) => {
                assert_eq!(run.origin, point(px(*x), px(*y)), "{at}");
                assert_eq!(run.line_height, px(*line_height), "{at}");
                assert_eq!(run.shaped.text.as_ref(), *text, "{at}");
                assert_eq!(run.shaped.font_size, px(*font_size), "{at}");
                let same_font_and_color = shaper.shape_math_glyph(text, *font_size, *style, color);
                assert!(
                    Arc::ptr_eq(&run.shaped, &same_font_and_color),
                    "{at}: font or colour"
                );
            }
            (
                MathPaintItem::Rule(quad),
                Expected::Rule {
                    x,
                    y,
                    width,
                    height,
                },
            ) => {
                let bounds = Bounds::new(point(px(*x), px(*y)), size(px(*width), px(*height)));
                assert_eq!(quad.bounds, bounds, "{at}");
                assert_eq!(quad.background, color.into(), "{at}");
                assert_eq!(quad.border_widths, Edges::default(), "{at}");
                assert_eq!(quad.corner_radii, Corners::default(), "{at}");
            }
            (MathPaintItem::Stroke(path), Expected::Stroke { points, width }) => {
                let mut builder = PathBuilder::stroke(px(*width));
                builder.move_to(point(px(points[0].0), px(points[0].1)));
                for (x, y) in &points[1..] {
                    builder.line_to(point(px(*x), px(*y)));
                }
                let built = builder.build().expect("expected path builds");
                assert_eq!(format!("{:?}", path.path), format!("{built:?}"), "{at}");
                assert_eq!(path.color, color, "{at}");
            }
            _ => panic!("{at}: primitive kind differs"),
        }
    }

    fn assert_cases(cx: &mut TestAppContext, cases: &[Case], color: impl Fn(&EditorTheme) -> Hsla) {
        let cx = cx.add_empty_window();
        cx.update(|window, _| {
            let theme = EditorTheme::default();
            let color = color(&theme);
            let shaper = GpuiTextShaper::new(
                window.text_system().clone(),
                theme,
                Date::constant(2026, 12, 31),
            );
            for case in cases {
                let (style, font_size) = if case.display {
                    (MathStyle::Display, DISPLAY_SIZE)
                } else {
                    (MathStyle::Inline, INLINE_SIZE)
                };
                let rendered = render_math(case.tex, style, font_size).expect("valid TeX");
                let origin = point(px(case.origin.0), px(case.origin.1));
                let items: Vec<_> =
                    math_paint_items(&rendered, &shaper, origin, case.offset, color).collect();
                assert_eq!(items.len(), case.expected.len(), "{}", case.tex);
                for (index, (item, expected)) in items.iter().zip(&case.expected).enumerate() {
                    assert_item(
                        item,
                        expected,
                        &shaper,
                        color,
                        &format!("{} item {index}", case.tex),
                    );
                }
            }
        });
    }

    #[gpui::test]
    fn editor_inline_math_paints_at_the_captured_positions(cx: &mut TestAppContext) {
        assert_cases(cx, &editor_inline_cases(), |theme| theme.text);
    }

    #[gpui::test]
    fn editor_display_math_paints_at_the_captured_positions(cx: &mut TestAppContext) {
        assert_cases(cx, &editor_display_cases(), |theme| theme.text);
    }

    #[gpui::test]
    fn editor_math_in_a_done_task_paints_in_the_struck_colour(cx: &mut TestAppContext) {
        assert_cases(cx, &editor_done_task_cases(), |theme| {
            let struck = theme
                .struck_text_color(TaskTone::Done)
                .expect("done tasks are struck");
            assert_ne!(struck, theme.text);
            struck
        });
    }

    #[gpui::test]
    fn chip_math_paints_at_the_captured_positions(cx: &mut TestAppContext) {
        assert_cases(cx, &chip_cases(), |theme| theme.text);
    }

    fn editor_inline_cases() -> Vec<Case> {
        vec![
            Case {
                tex: r"x^{2}+\mathbf{v}\text{ if}",
                display: false,
                origin: (52.0, 28.0),
                offset: (44.8, 62.80832),
                expected: vec![
                    glyphs(96.8, 87.375, 20.808, "x", 17.34, MathItalic),
                    glyphs(106.5104, 85.103455, 14.5656, "2", 12.138, MathRoman),
                    glyphs(115.839325, 87.375, 20.808, "+", 17.34, MathRoman),
                    glyphs(127.977325, 87.375, 20.808, "v", 17.34, MathBold),
                    glyphs(138.38132, 87.375, 20.808, " if", 17.34, TextRoman),
                ],
            },
            Case {
                tex: r"\frac{a}{b}",
                display: false,
                origin: (52.0, 28.0),
                offset: (44.8, 118.541595),
                expected: vec![
                    glyphs(98.8808, 140.67374, 14.981761, "a", 12.4848, MathItalic),
                    rule(97.8404, 161.1072, 9.0722885, 1.0404),
                    glyphs(98.8808, 158.36053, 14.981761, "b", 12.4848, MathItalic),
                ],
            },
            Case {
                tex: r"\sqrt[3]{y}",
                display: false,
                origin: (52.0, 28.0),
                offset: (44.8, 178.2284),
                expected: vec![
                    glyphs(96.8, 199.53307, 12.0, "3", 9.537001, MathRoman),
                    stroke(
                        &[
                            (98.7941, 221.38356),
                            (101.94998, 227.03639),
                            (107.8109, 207.2688),
                            (120.2957, 207.2688),
                        ],
                        1.0404,
                    ),
                    glyphs(109.198105, 201.54659, 20.808, "y", 17.34, MathItalic),
                ],
            },
            Case {
                tex: r"\sqrt{\frac{a}{2}}",
                display: false,
                origin: (52.0, 28.0),
                offset: (44.8, 230.9792),
                expected: vec![
                    stroke(
                        &[
                            (96.8, 281.55588),
                            (99.95588, 292.6188),
                            (105.8168, 260.0196),
                            (119.744286, 260.0196),
                        ],
                        1.0404,
                    ),
                    glyphs(109.2848, 256.57935, 14.981761, "a", 12.4848, MathItalic),
                    rule(108.2444, 277.01282, 9.0722885, 1.0404),
                    glyphs(109.409645, 274.2661, 14.981761, "2", 12.4848, MathRoman),
                ],
            },
            Case {
                tex: r"\boxed{\overline{z}}",
                display: false,
                origin: (52.0, 28.0),
                offset: (44.8, 292.74683),
                expected: vec![
                    glyphs(100.6148, 319.18625, 20.808, "z", 17.34, MathItalic),
                    rule(100.6148, 325.60202, 9.710401, 1.0404),
                    rule(96.8, 320.74683, 17.34, 1.0404),
                    rule(96.8, 347.45044, 17.34, 1.0404),
                    rule(96.8, 320.74683, 1.0404, 27.744001),
                    rule(113.0996, 320.74683, 1.0404, 27.744001),
                ],
            },
        ]
    }

    fn editor_display_cases() -> Vec<Case> {
        vec![
            Case {
                tex: r"x^{2}+\mathbf{v}\text{ if}",
                display: true,
                origin: (52.0, 28.0),
                offset: (285.3292, 419.4508),
                expected: vec![
                    glyphs(337.3292, 444.1858, 19.788, "x", 16.49, MathItalic),
                    glyphs(346.5636, 442.0256, 13.8516, "2", 11.542999, MathRoman),
                    glyphs(355.4352, 444.1858, 19.788, "+", 16.49, MathRoman),
                    glyphs(366.9782, 444.1858, 19.788, "v", 16.49, MathBold),
                    glyphs(376.87222, 444.1858, 19.788, " if", 16.49, TextRoman),
                ],
            },
            Case {
                tex: r"\frac{a}{b}",
                display: true,
                origin: (52.0, 28.0),
                offset: (308.45807, 500.92078),
                expected: vec![
                    glyphs(362.43686, 522.10046, 17.41344, "a", 14.5112, MathItalic),
                    rule(361.44748, 545.41077, 10.105072, 1.0),
                    glyphs(362.43686, 541.56934, 17.41344, "b", 14.5112, MathItalic),
                ],
            },
            Case {
                tex: r"\sqrt[3]{y}",
                display: true,
                origin: (52.0, 28.0),
                offset: (302.99823, 594.90076),
                expected: vec![
                    glyphs(354.99823, 616.25006, 12.0, "3", 9.0695, MathRoman),
                    stroke(
                        &[
                            (356.8946, 637.3236),
                            (359.89575, 642.69934),
                            (365.4694, 623.90076),
                            (377.3422, 623.90076),
                        ],
                        1.0,
                    ),
                    glyphs(366.78857, 618.45905, 19.788, "y", 16.49, MathItalic),
                ],
            },
            Case {
                tex: r"\sqrt{\frac{a}{2}}",
                display: true,
                origin: (52.0, 28.0),
                offset: (302.52167, 675.19403),
                expected: vec![
                    stroke(
                        &[
                            (354.52167, 727.84705),
                            (357.52286, 740.4826),
                            (363.09647, 704.19403),
                            (377.81873, 704.19403),
                        ],
                        1.0,
                    ),
                    glyphs(366.39447, 699.6824, 17.41344, "a", 14.5112, MathItalic),
                    rule(365.40506, 722.9926, 10.105072, 1.0),
                    glyphs(366.53958, 719.1512, 17.41344, "2", 14.5112, MathRoman),
                ],
            },
            Case {
                tex: r"\boxed{\overline{z}}",
                display: true,
                origin: (52.0, 28.0),
                offset: (306.255, 772.4826),
                expected: vec![
                    glyphs(361.8828, 798.99854, 19.788, "z", 16.49, MathItalic),
                    rule(361.8828, 805.0998, 9.2344, 1.0),
                    rule(358.255, 800.4826, 16.49, 1.0),
                    rule(358.255, 825.8666, 16.49, 1.0),
                    rule(358.255, 800.4826, 1.0, 26.383999),
                    rule(373.745, 800.4826, 1.0, 26.383999),
                ],
            },
        ]
    }

    fn editor_done_task_cases() -> Vec<Case> {
        vec![Case {
            tex: r"\sqrt{\frac{a}{2}}",
            display: false,
            origin: (52.0, 28.0),
            offset: (107.01999, 348.6188),
            expected: vec![
                stroke(
                    &[
                        (159.01999, 399.1955),
                        (162.17587, 410.25842),
                        (168.03679, 377.6592),
                        (181.96428, 377.6592),
                    ],
                    1.0404,
                ),
                glyphs(171.50479, 374.21896, 14.981761, "a", 12.4848, MathItalic),
                rule(170.46439, 394.6524, 9.0722885, 1.0404),
                glyphs(171.62964, 391.90576, 14.981761, "2", 12.4848, MathRoman),
            ],
        }]
    }

    fn chip_cases() -> Vec<Case> {
        vec![
            Case {
                tex: r"x^{2}+\mathbf{v}\text{ if}",
                display: false,
                origin: (103.0, 124.0),
                offset: (0.0, 0.0),
                expected: vec![
                    glyphs(103.0, 120.56668, 20.808, "x", 17.34, MathItalic),
                    glyphs(112.7104, 118.29514, 14.5656, "2", 12.138, MathRoman),
                    glyphs(122.03932, 120.56668, 20.808, "+", 17.34, MathRoman),
                    glyphs(134.17732, 120.56668, 20.808, "v", 17.34, MathBold),
                    glyphs(144.58133, 120.56668, 20.808, " if", 17.34, TextRoman),
                ],
            },
            Case {
                tex: r"\frac{a}{b}",
                display: false,
                origin: (103.0, 182.0),
                offset: (0.0, 0.0),
                expected: vec![
                    glyphs(105.0808, 176.13214, 14.981761, "a", 12.4848, MathItalic),
                    rule(104.0404, 196.5656, 9.0722885, 1.0404),
                    glyphs(105.0808, 193.81894, 14.981761, "b", 12.4848, MathItalic),
                ],
            },
            Case {
                tex: r"\sqrt[3]{y}",
                display: false,
                origin: (103.0, 236.0),
                offset: (0.0, 0.0),
                expected: vec![
                    glyphs(103.0, 229.30467, 12.0, "3", 9.537001, MathRoman),
                    stroke(
                        &[
                            (104.9941, 251.15517),
                            (108.14998, 256.808),
                            (114.0109, 237.0404),
                            (126.4957, 237.0404),
                        ],
                        1.0404,
                    ),
                    glyphs(115.3981, 231.3182, 20.808, "y", 17.34, MathItalic),
                ],
            },
            Case {
                tex: r"\sqrt{\frac{a}{2}}",
                display: false,
                origin: (103.0, 300.0),
                offset: (0.0, 0.0),
                expected: vec![
                    stroke(
                        &[
                            (103.0, 322.5767),
                            (106.15588, 333.6396),
                            (112.0168, 301.0404),
                            (125.94429, 301.0404),
                        ],
                        1.0404,
                    ),
                    glyphs(115.4848, 297.60016, 14.981761, "a", 12.4848, MathItalic),
                    rule(114.4444, 318.0336, 9.0722885, 1.0404),
                    glyphs(115.60965, 315.28696, 14.981761, "2", 12.4848, MathRoman),
                ],
            },
            Case {
                tex: r"\boxed{\overline{z}}",
                display: false,
                origin: (103.0, 350.0),
                offset: (0.0, 0.0),
                expected: vec![
                    glyphs(106.8148, 348.4394, 20.808, "z", 17.34, MathItalic),
                    rule(106.8148, 354.8552, 9.710401, 1.0404),
                    rule(103.0, 350.0, 17.34, 1.0404),
                    rule(103.0, 376.7036, 17.34, 1.0404),
                    rule(103.0, 350.0, 1.0404, 27.744001),
                    rule(119.2996, 350.0, 1.0404, 27.744001),
                ],
            },
        ]
    }
}
