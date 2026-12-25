use crate::parser::{AccentKind, MathNode, MatrixKind, SpaceKind, StyleKind};
use crate::{MathFontStyle, MathPrimitive, MathStyle, RenderedMath};

struct MathBox {
    width: f32,
    ascent: f32,
    descent: f32,
    primitives: Vec<MathPrimitive>,
}

impl MathBox {
    fn empty() -> Self {
        Self {
            width: 0.0,
            ascent: 0.0,
            descent: 0.0,
            primitives: Vec::new(),
        }
    }

    fn height(&self) -> f32 {
        self.ascent + self.descent
    }

    fn shift(&mut self, dx: f32, dy: f32) {
        for prim in &mut self.primitives {
            match prim {
                MathPrimitive::GlyphRun { x, y, .. } | MathPrimitive::Rule { x, y, .. } => {
                    *x += dx;
                    *y += dy;
                }
                MathPrimitive::StrokePath { points, .. } => {
                    for (px, py) in points {
                        *px += dx;
                        *py += dy;
                    }
                }
            }
        }
    }
}

pub fn layout_node(node: &MathNode, style: MathStyle, font_size: f32) -> RenderedMath {
    let display = style == MathStyle::Display;
    let mut mbox = build_box(node, font_size, display, None);
    let min_ascent = font_size * 0.8;
    let min_descent = font_size * 0.25;
    let ascent = mbox.ascent.max(min_ascent);
    let descent = mbox.descent.max(min_descent);
    let shift_y = ascent;
    mbox.shift(0.0, shift_y);
    RenderedMath {
        width: mbox.width.max(font_size * 0.4),
        height: (ascent + descent).max(font_size),
        baseline: ascent,
        primitives: mbox.primitives,
    }
}

fn build_box(
    node: &MathNode,
    font_size: f32,
    display: bool,
    style_override: Option<StyleKind>,
) -> MathBox {
    match node {
        MathNode::Row(items) => {
            let mut out = MathBox::empty();
            for item in items {
                let mut child = build_box(item, font_size, display, style_override);
                let is_op = matches!(item, MathNode::Operator(s) if is_binary_or_relation(s));
                let lead = if is_op && out.width > 0.0 {
                    font_size * 0.16
                } else {
                    0.0
                };
                let trail = if is_op { font_size * 0.16 } else { 0.0 };
                child.shift(out.width + lead, 0.0);
                out.width += lead + child.width + trail;
                out.ascent = out.ascent.max(child.ascent);
                out.descent = out.descent.max(child.descent);
                out.primitives.extend(child.primitives);
            }
            out
        }
        MathNode::Ident(text) => {
            let mapped = apply_style_text(text, style_override);
            let font_style = match style_override {
                Some(StyleKind::Roman | StyleKind::Blackboard | StyleKind::Calligraphic) => {
                    MathFontStyle::MathRoman
                }
                Some(StyleKind::Bold) => MathFontStyle::MathBold,
                Some(StyleKind::Italic) | None => MathFontStyle::MathItalic,
            };
            glyph_box(mapped, font_size, font_style)
        }
        MathNode::Number(text) => {
            let font_style = match style_override {
                Some(StyleKind::Bold) => MathFontStyle::MathBold,
                _ => MathFontStyle::MathRoman,
            };
            glyph_box(text.clone(), font_size, font_style)
        }
        MathNode::Operator(text) | MathNode::Symbol(text) => {
            glyph_box(text.clone(), font_size, MathFontStyle::MathRoman)
        }
        MathNode::Text { text, bold } => {
            let font_style = if *bold {
                MathFontStyle::MathBold
            } else {
                MathFontStyle::TextRoman
            };
            glyph_box(text.clone(), font_size, font_style)
        }
        MathNode::Styled { style, body } => build_box(body, font_size, display, Some(*style)),
        MathNode::Space(kind) => {
            let w = match kind {
                SpaceKind::NegThin => 0.0,
                SpaceKind::Thin => font_size * 0.16,
                SpaceKind::Medium => font_size * 0.22,
                SpaceKind::Thick => font_size * 0.28,
                SpaceKind::Quad => font_size * 1.0,
                SpaceKind::QQuad => font_size * 2.0,
            };
            MathBox {
                width: w,
                ascent: font_size * 0.7,
                descent: font_size * 0.2,
                primitives: Vec::new(),
            }
        }
        MathNode::Frac { num, den } => {
            let child_size = if display {
                font_size * 0.88
            } else {
                font_size * 0.72
            };
            let mut num_box = build_box(num, child_size, false, style_override);
            let mut den_box = build_box(den, child_size, false, style_override);
            let pad_x = font_size * 0.12;
            let gap = font_size * 0.12;
            let rule_h = (font_size * 0.06).max(1.0);
            let axis_y = -font_size * 0.26;
            let inner_w = num_box.width.max(den_box.width);
            let total_w = inner_w + pad_x * 2.0;

            let num_x = pad_x + (inner_w - num_box.width) * 0.5;
            let num_baseline = axis_y - rule_h * 0.5 - gap - num_box.descent;
            num_box.shift(num_x, num_baseline);

            let den_x = pad_x + (inner_w - den_box.width) * 0.5;
            let den_baseline = axis_y + rule_h * 0.5 + gap + den_box.ascent;
            den_box.shift(den_x, den_baseline);

            let ascent = (-num_baseline + num_box.ascent).max(font_size * 0.8);
            let descent = (den_baseline + den_box.descent).max(font_size * 0.3);

            let mut primitives = num_box.primitives;
            primitives.push(MathPrimitive::Rule {
                x: pad_x * 0.5,
                y: axis_y - rule_h * 0.5,
                width: total_w - pad_x,
                height: rule_h,
            });
            primitives.extend(den_box.primitives);
            MathBox {
                width: total_w,
                ascent,
                descent,
                primitives,
            }
        }
        MathNode::Sqrt { index, body } => {
            let mut body_box = build_box(body, font_size, display, style_override);
            let rule_h = (font_size * 0.06).max(1.0);
            let top_gap = font_size * 0.14;
            let overbar_y = -(body_box.ascent + top_gap);
            let hook_w = font_size * 0.52;
            let mut left_pad = 0.0_f32;
            let mut primitives = Vec::new();

            if let Some(idx_node) = index {
                let mut idx_box = build_box(idx_node, font_size * 0.55, false, style_override);
                left_pad = (idx_box.width - hook_w * 0.35).max(0.0);
                idx_box.shift(0.0, overbar_y + idx_box.ascent * 0.6);
                primitives.extend(idx_box.primitives);
            }

            let body_x = left_pad + hook_w + font_size * 0.08;
            let bottom_y = body_box.descent.max(font_size * 0.15);
            body_box.shift(body_x, 0.0);

            primitives.push(MathPrimitive::StrokePath {
                points: vec![
                    (left_pad, bottom_y * 0.2 - font_size * 0.15),
                    (left_pad + hook_w * 0.35, bottom_y),
                    (left_pad + hook_w, overbar_y),
                    (body_x + body_box.width + font_size * 0.08, overbar_y),
                ],
                stroke_width: rule_h,
            });
            primitives.extend(body_box.primitives);

            MathBox {
                width: body_x + body_box.width + font_size * 0.12,
                ascent: body_box.ascent + top_gap + rule_h,
                descent: bottom_y,
                primitives,
            }
        }
        MathNode::Script { base, sub, sup } => {
            let base_box = build_box(base, font_size, display, style_override);
            let script_size = (font_size * 0.7).max(8.0);
            let mut primitives = base_box.primitives;
            let mut extra_w = 0.0_f32;
            let mut ascent = base_box.ascent;
            let mut descent = base_box.descent;

            if let Some(sup_node) = sup {
                let mut sup_box = build_box(sup_node, script_size, false, style_override);
                let sup_y = -(base_box.ascent * 0.55 + sup_box.descent * 0.5);
                sup_box.shift(base_box.width, sup_y);
                extra_w = extra_w.max(sup_box.width);
                ascent = ascent.max(-sup_y + sup_box.ascent);
                primitives.extend(sup_box.primitives);
            }

            if let Some(sub_node) = sub {
                let mut sub_box = build_box(sub_node, script_size, false, style_override);
                let sub_y = base_box.descent.max(font_size * 0.18) + sub_box.ascent * 0.45;
                sub_box.shift(base_box.width, sub_y);
                extra_w = extra_w.max(sub_box.width);
                descent = descent.max(sub_y + sub_box.descent);
                primitives.extend(sub_box.primitives);
            }

            MathBox {
                width: base_box.width + extra_w,
                ascent,
                descent,
                primitives,
            }
        }
        MathNode::BigOp {
            symbol,
            limits,
            sub,
            sup,
        } => {
            let op_size = if display && symbol.chars().count() == 1 {
                font_size * 1.35
            } else {
                font_size
            };
            let mut op_box = glyph_box(symbol.clone(), op_size, MathFontStyle::MathRoman);
            let script_size = (font_size * 0.68).max(8.0);

            if *limits && (sub.is_some() || sup.is_some()) {
                let mut sup_box = sup
                    .as_ref()
                    .map(|n| build_box(n, script_size, false, style_override));
                let mut sub_box = sub
                    .as_ref()
                    .map(|n| build_box(n, script_size, false, style_override));
                let total_w = op_box
                    .width
                    .max(sup_box.as_ref().map_or(0.0, |b| b.width))
                    .max(sub_box.as_ref().map_or(0.0, |b| b.width));
                let gap = font_size * 0.1;

                op_box.shift((total_w - op_box.width) * 0.5, 0.0);
                let mut ascent = op_box.ascent;
                let mut descent = op_box.descent;
                let mut primitives = op_box.primitives;

                if let Some(mut s) = sup_box.take() {
                    let y = -(op_box.ascent + gap + s.descent);
                    s.shift((total_w - s.width) * 0.5, y);
                    ascent = (-y + s.ascent).max(ascent);
                    primitives.extend(s.primitives);
                }
                if let Some(mut s) = sub_box.take() {
                    let y = op_box.descent + gap + s.ascent;
                    s.shift((total_w - s.width) * 0.5, y);
                    descent = (y + s.descent).max(descent);
                    primitives.extend(s.primitives);
                }
                MathBox {
                    width: total_w + font_size * 0.14,
                    ascent,
                    descent,
                    primitives,
                }
            } else {
                let mut primitives = op_box.primitives;
                let mut extra_w = 0.0_f32;
                let mut ascent = op_box.ascent;
                let mut descent = op_box.descent;
                if let Some(sup_node) = sup {
                    let mut s = build_box(sup_node, script_size, false, style_override);
                    let y = -(op_box.ascent * 0.55);
                    s.shift(op_box.width, y);
                    extra_w = extra_w.max(s.width);
                    ascent = ascent.max(-y + s.ascent);
                    primitives.extend(s.primitives);
                }
                if let Some(sub_node) = sub {
                    let mut s = build_box(sub_node, script_size, false, style_override);
                    let y = op_box.descent + s.ascent * 0.45;
                    s.shift(op_box.width, y);
                    extra_w = extra_w.max(s.width);
                    descent = descent.max(y + s.descent);
                    primitives.extend(s.primitives);
                }
                MathBox {
                    width: op_box.width + extra_w + font_size * 0.12,
                    ascent,
                    descent,
                    primitives,
                }
            }
        }
        MathNode::Delimited { left, right, body } => {
            let mut body_box = build_box(body, font_size, display, style_override);
            let delim_size = (body_box.height() * 0.92).max(font_size);
            let mut x = 0.0_f32;
            let mut primitives = Vec::new();
            let mut ascent = body_box.ascent;
            let mut descent = body_box.descent;

            if !left.is_empty() {
                let l = glyph_box(left.clone(), delim_size, MathFontStyle::MathRoman);
                ascent = ascent.max(l.ascent);
                descent = descent.max(l.descent);
                x += l.width;
                primitives.extend(l.primitives);
            }
            body_box.shift(x, 0.0);
            x += body_box.width;
            primitives.extend(body_box.primitives);
            if !right.is_empty() {
                let mut r = glyph_box(right.clone(), delim_size, MathFontStyle::MathRoman);
                r.shift(x, 0.0);
                ascent = ascent.max(r.ascent);
                descent = descent.max(r.descent);
                x += r.width;
                primitives.extend(r.primitives);
            }
            MathBox {
                width: x,
                ascent,
                descent,
                primitives,
            }
        }
        MathNode::Accent { accent, body } => {
            let body_box = build_box(body, font_size, display, style_override);
            let mut primitives = body_box.primitives;
            let mut ascent = body_box.ascent;
            let mut descent = body_box.descent;
            let rule_h = (font_size * 0.06).max(1.0);
            match accent {
                AccentKind::Overline => {
                    let y = -(body_box.ascent + font_size * 0.1);
                    primitives.push(MathPrimitive::Rule {
                        x: 0.0,
                        y,
                        width: body_box.width,
                        height: rule_h,
                    });
                    ascent += font_size * 0.16;
                }
                AccentKind::Underline => {
                    let y = body_box.descent + font_size * 0.08;
                    primitives.push(MathPrimitive::Rule {
                        x: 0.0,
                        y,
                        width: body_box.width,
                        height: rule_h,
                    });
                    descent += font_size * 0.16;
                }
                _ => {
                    let mark = match accent {
                        AccentKind::Hat => "\u{02C6}",
                        AccentKind::Bar => "\u{00AF}",
                        AccentKind::Tilde => "\u{02DC}",
                        AccentKind::Vec => "\u{2192}",
                        AccentKind::Dot => "\u{02D9}",
                        AccentKind::DDot => "\u{00A8}",
                        AccentKind::Overline | AccentKind::Underline => "",
                    };
                    let mut mark_box =
                        glyph_box(mark.to_owned(), font_size * 0.75, MathFontStyle::MathRoman);
                    let y = -(body_box.ascent + font_size * 0.06);
                    mark_box.shift((body_box.width - mark_box.width) * 0.5, y);
                    ascent += font_size * 0.25;
                    primitives.extend(mark_box.primitives);
                }
            }
            MathBox {
                width: body_box.width,
                ascent,
                descent,
                primitives,
            }
        }
        MathNode::Boxed(body) => {
            let mut body_box = build_box(body, font_size, display, style_override);
            let pad = font_size * 0.22;
            let rule = (font_size * 0.06).max(1.0);
            body_box.shift(pad, 0.0);
            let total_w = body_box.width + pad * 2.0;
            let top = -(body_box.ascent + pad);
            let bottom = body_box.descent + pad;
            let total_h = bottom - top;
            let mut primitives = body_box.primitives;
            primitives.push(MathPrimitive::Rule {
                x: 0.0,
                y: top,
                width: total_w,
                height: rule,
            });
            primitives.push(MathPrimitive::Rule {
                x: 0.0,
                y: bottom - rule,
                width: total_w,
                height: rule,
            });
            primitives.push(MathPrimitive::Rule {
                x: 0.0,
                y: top,
                width: rule,
                height: total_h,
            });
            primitives.push(MathPrimitive::Rule {
                x: total_w - rule,
                y: top,
                width: rule,
                height: total_h,
            });
            MathBox {
                width: total_w,
                ascent: -top,
                descent: bottom,
                primitives,
            }
        }
        MathNode::Matrix { kind, rows } => {
            let mut built_rows: Vec<Vec<MathBox>> = rows
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|cell| build_box(cell, font_size, false, style_override))
                        .collect()
                })
                .collect();
            let col_count = built_rows.iter().map(Vec::len).max().unwrap_or(0);
            let mut col_widths = vec![0.0_f32; col_count];
            for row in &built_rows {
                for (c, cell) in row.iter().enumerate() {
                    col_widths[c] = col_widths[c].max(cell.width);
                }
            }
            let col_gap = font_size * 0.6;
            let row_gap = font_size * 0.35;
            let row_metrics: Vec<(f32, f32)> = built_rows
                .iter()
                .map(|row| {
                    let a = row
                        .iter()
                        .map(|c| c.ascent)
                        .fold(font_size * 0.75, f32::max);
                    let d = row
                        .iter()
                        .map(|c| c.descent)
                        .fold(font_size * 0.25, f32::max);
                    (a, d)
                })
                .collect();
            let total_h: f32 = row_metrics.iter().map(|(a, d)| a + d).sum::<f32>()
                + row_gap * (row_metrics.len().saturating_sub(1) as f32);
            let grid_w: f32 =
                col_widths.iter().sum::<f32>() + col_gap * (col_count.saturating_sub(1) as f32);

            let (left_d, right_d) = match kind {
                MatrixKind::Plain | MatrixKind::Aligned => ("", ""),
                MatrixKind::Paren => ("(", ")"),
                MatrixKind::Bracket => ("[", "]"),
                MatrixKind::Brace => ("{", "}"),
                MatrixKind::Bar => ("|", "|"),
                MatrixKind::DoubleBar => ("\u{2016}", "\u{2016}"),
                MatrixKind::Cases => ("{", ""),
            };
            let delim_size = (total_h * 0.85).max(font_size);
            let mut x_offset = 0.0_f32;
            let mut primitives = Vec::new();
            let top_y = -total_h * 0.5 - font_size * 0.22;

            if !left_d.is_empty() {
                let mut l = glyph_box(left_d.to_owned(), delim_size, MathFontStyle::MathRoman);
                l.shift(0.0, top_y + total_h * 0.5 + l.ascent * 0.3);
                x_offset += l.width + font_size * 0.1;
                primitives.extend(l.primitives);
            }

            let mut cur_y = top_y;
            for (r_idx, row) in built_rows.iter_mut().enumerate() {
                let (row_a, row_d) = row_metrics[r_idx];
                let baseline_y = cur_y + row_a;
                let mut cur_x = x_offset;
                for (c_idx, cell) in row.iter_mut().enumerate() {
                    let dx = if *kind == MatrixKind::Cases || *kind == MatrixKind::Aligned {
                        0.0
                    } else {
                        (col_widths[c_idx] - cell.width) * 0.5
                    };
                    cell.shift(cur_x + dx, baseline_y);
                    primitives.append(&mut cell.primitives);
                    cur_x += col_widths[c_idx] + col_gap;
                }
                cur_y += row_a + row_d + row_gap;
            }

            let mut total_w = x_offset + grid_w;
            if !right_d.is_empty() {
                let mut r = glyph_box(right_d.to_owned(), delim_size, MathFontStyle::MathRoman);
                r.shift(
                    total_w + font_size * 0.1,
                    top_y + total_h * 0.5 + r.ascent * 0.3,
                );
                total_w += r.width + font_size * 0.1;
                primitives.extend(r.primitives);
            }

            MathBox {
                width: total_w,
                ascent: -top_y,
                descent: total_h + top_y,
                primitives,
            }
        }
    }
}

fn glyph_box(text: String, font_size: f32, style: MathFontStyle) -> MathBox {
    let width = estimate_text_width(&text, font_size, style);
    let ascent = font_size * 0.78;
    let descent = font_size * 0.22;
    MathBox {
        width,
        ascent,
        descent,
        primitives: vec![MathPrimitive::GlyphRun {
            x: 0.0,
            y: 0.0,
            text,
            font_size,
            style,
        }],
    }
}

fn estimate_text_width(text: &str, font_size: f32, style: MathFontStyle) -> f32 {
    let factor = match style {
        MathFontStyle::MathBold => 0.6,
        MathFontStyle::MathItalic => 0.56,
        MathFontStyle::MathRoman | MathFontStyle::TextRoman => 0.54,
    };
    let units: f32 = text
        .chars()
        .map(|ch| match ch {
            ' ' => 0.28,
            'i' | 'l' | '!' | '|' | '.' | ',' | ':' | ';' | '\'' | '\u{2032}' => 0.32,
            '(' | ')' | '[' | ']' | '{' | '}' => 0.38,
            'm' | 'w' | 'M' | 'W' | '\u{2211}' | '\u{220F}' | '\u{221E}' => 0.82,
            c if c.is_ascii_uppercase() => 0.68,
            _ => factor,
        })
        .sum();
    (units * font_size).max(font_size * 0.25)
}

fn is_binary_or_relation(s: &str) -> bool {
    matches!(s, "+" | "\u{2212}" | "=" | "<" | ">" | ":")
}

fn apply_style_text(text: &str, style: Option<StyleKind>) -> String {
    match style {
        Some(StyleKind::Blackboard) => text
            .chars()
            .map(|ch| match ch {
                'C' => '\u{2102}',
                'H' => '\u{210D}',
                'N' => '\u{2115}',
                'P' => '\u{2119}',
                'Q' => '\u{211A}',
                'R' => '\u{211D}',
                'Z' => '\u{2124}',
                'A'..='Z' => char::from_u32(0x1D538 + (ch as u32 - 'A' as u32)).unwrap_or(ch),
                _ => ch,
            })
            .collect(),
        Some(StyleKind::Calligraphic) => text
            .chars()
            .map(|ch| match ch {
                'B' => '\u{212C}',
                'E' => '\u{2130}',
                'F' => '\u{2131}',
                'H' => '\u{210B}',
                'I' => '\u{2110}',
                'L' => '\u{2112}',
                'M' => '\u{2133}',
                'R' => '\u{211B}',
                'A'..='Z' => char::from_u32(0x1D49C + (ch as u32 - 'A' as u32)).unwrap_or(ch),
                _ => ch,
            })
            .collect(),
        _ => text.to_owned(),
    }
}
