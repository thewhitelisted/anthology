use crate::alphabet::{StyleKind, styled_char};
use crate::fonts::{Ink, MathFont, MathFonts, RunMetrics};
use crate::parser::{AccentKind, MathNode, MatrixKind, SpaceKind};
use crate::text_runs::TextRun;
use crate::{GlyphOutline, MathPrimitive, MathStyle, RenderedMath};

struct Item {
    bounds: Ink,
    primitive: Option<MathPrimitive>,
}

impl Item {
    fn run(
        text: String,
        font: MathFont,
        font_size: f32,
        metrics: &RunMetrics,
        (x, y): (f32, f32),
    ) -> Self {
        let ink = metrics.ink.unwrap_or(Ink {
            left: 0.0,
            top: 0.0,
            right: 0.0,
            bottom: 0.0,
        });
        Self {
            bounds: Ink {
                left: x + ink.left.min(0.0) * font_size,
                top: y + ink.top * font_size,
                right: x + ink.right.max(metrics.advance) * font_size,
                bottom: y + ink.bottom * font_size,
            },
            primitive: Some(MathPrimitive::GlyphRun {
                x,
                y,
                text,
                font_size,
                font,
            }),
        }
    }

    fn rule(x: f32, y: f32, width: f32, height: f32) -> Self {
        Self {
            bounds: Ink {
                left: x,
                top: y,
                right: x + width,
                bottom: y + height,
            },
            primitive: Some(MathPrimitive::Rule {
                x,
                y,
                width,
                height,
            }),
        }
    }

    fn stroke(points: Vec<(f32, f32)>, stroke_width: f32) -> Self {
        let xs = || points.iter().map(|point| point.0);
        let ys = || points.iter().map(|point| point.1);
        Self {
            bounds: Ink {
                left: xs().fold(f32::INFINITY, f32::min),
                top: ys().fold(f32::INFINITY, f32::min) - stroke_width * 0.5,
                right: xs().fold(f32::NEG_INFINITY, f32::max),
                bottom: ys().fold(f32::NEG_INFINITY, f32::max) + stroke_width * 0.5,
            },
            primitive: Some(MathPrimitive::StrokePath {
                points,
                stroke_width,
            }),
        }
    }

    fn space(width: f32) -> Self {
        Self {
            bounds: Ink {
                left: 0.0,
                top: 0.0,
                right: width,
                bottom: 0.0,
            },
            primitive: None,
        }
    }

    fn shift(&mut self, dx: f32, dy: f32) {
        self.bounds.left += dx;
        self.bounds.right += dx;
        self.bounds.top += dy;
        self.bounds.bottom += dy;
        match &mut self.primitive {
            Some(
                MathPrimitive::GlyphRun { x, y, .. }
                | MathPrimitive::Rule { x, y, .. }
                | MathPrimitive::Outline(GlyphOutline { x, y, .. }),
            ) => {
                *x += dx;
                *y += dy;
            }
            Some(MathPrimitive::StrokePath { points, .. }) => {
                for (px, py) in points {
                    *px += dx;
                    *py += dy;
                }
            }
            None => {}
        }
    }
}

struct MathBox {
    width: f32,
    italic: f32,
    accent_x: Option<f32>,
    ascent: f32,
    descent: f32,
    items: Vec<Item>,
}

impl MathBox {
    fn new(width: f32, ascent: f32, descent: f32, items: Vec<Item>) -> Self {
        Self {
            width,
            italic: 0.0,
            accent_x: None,
            ascent,
            descent,
            items,
        }
    }

    fn empty() -> Self {
        Self::new(0.0, 0.0, 0.0, Vec::new())
    }

    fn height(&self) -> f32 {
        self.ascent + self.descent
    }

    fn shift(&mut self, dx: f32, dy: f32) {
        for item in &mut self.items {
            item.shift(dx, dy);
        }
    }

    fn bounds(&self) -> Option<Ink> {
        self.items
            .iter()
            .map(|item| item.bounds)
            .reduce(|a, b| Ink {
                left: a.left.min(b.left),
                top: a.top.min(b.top),
                right: a.right.max(b.right),
                bottom: a.bottom.max(b.bottom),
            })
    }
}

pub fn layout_node(
    node: &MathNode,
    style: MathStyle,
    font_size: f32,
    fonts: &MathFonts,
) -> RenderedMath {
    let display = style == MathStyle::Display;
    let mut mbox = build_box(node, fonts, font_size, display, None);
    let bounds = mbox.bounds().unwrap_or(Ink {
        left: 0.0,
        top: 0.0,
        right: 0.0,
        bottom: 0.0,
    });
    let painted = mbox.items.iter().any(|item| item.primitive.is_some());
    let min_width = if painted { 0.0 } else { font_size * 0.4 };
    let ascent = mbox.ascent.max(font_size * 0.8).max(-bounds.top);
    let descent = mbox.descent.max(font_size * 0.25).max(bounds.bottom);
    mbox.shift(-bounds.left, ascent);
    RenderedMath {
        width: (bounds.right - bounds.left).max(min_width),
        height: (ascent + descent).max(font_size),
        baseline: ascent,
        primitives: mbox
            .items
            .into_iter()
            .filter_map(|item| item.primitive)
            .collect(),
    }
}

fn build_box(
    node: &MathNode,
    fonts: &MathFonts,
    font_size: f32,
    display: bool,
    style_override: Option<StyleKind>,
) -> MathBox {
    match node {
        MathNode::Row(items) => {
            if let [item] = items.as_slice()
                && !matches!(item, MathNode::Operator(_))
            {
                return build_box(item, fonts, font_size, display, style_override);
            }
            let mut out = MathBox::empty();
            for item in items {
                let mut child = build_box(item, fonts, font_size, display, style_override);
                let is_op = matches!(item, MathNode::Operator(s) if is_binary_or_relation(s));
                let lead = if is_op && out.width > 0.0 {
                    font_size * 0.16
                } else {
                    0.0
                };
                let trail = if is_op { font_size * 0.16 } else { 0.0 };
                let child_x = out.width + out.italic + lead;
                child.shift(child_x, 0.0);
                out.width = child_x + child.width + trail;
                out.italic = child.italic;
                out.ascent = out.ascent.max(child.ascent);
                out.descent = out.descent.max(child.descent);
                out.items.extend(child.items);
            }
            out
        }
        MathNode::Ident(text)
        | MathNode::Number(text)
        | MathNode::Operator(text)
        | MathNode::Symbol(text) => math_box(text, fonts, font_size, style_override),
        MathNode::Function(name) => run_box(name, fonts, font_size, MathFont::Math),
        MathNode::Text(runs) => text_box(runs, fonts, font_size),
        MathNode::Styled { style, body } => {
            build_box(body, fonts, font_size, display, Some(*style))
        }
        MathNode::Space(kind) => {
            let w = match kind {
                SpaceKind::NegThin => 0.0,
                SpaceKind::Thin => font_size * 0.16,
                SpaceKind::Medium => font_size * 0.22,
                SpaceKind::Thick => font_size * 0.28,
                SpaceKind::Quad => font_size * 1.0,
                SpaceKind::QQuad => font_size * 2.0,
            };
            MathBox::new(w, font_size * 0.7, font_size * 0.2, vec![Item::space(w)])
        }
        MathNode::Frac { num, den } => {
            let child_size = if display {
                font_size * 0.88
            } else {
                font_size * 0.72
            };
            let mut num_box = build_box(num, fonts, child_size, false, style_override);
            let mut den_box = build_box(den, fonts, child_size, false, style_override);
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

            let mut items = num_box.items;
            items.push(Item::rule(
                pad_x * 0.5,
                axis_y - rule_h * 0.5,
                total_w - pad_x,
                rule_h,
            ));
            items.extend(den_box.items);
            MathBox::new(total_w, ascent, descent, items)
        }
        MathNode::Sqrt { index, body } => {
            let mut body_box = build_box(body, fonts, font_size, display, style_override);
            let rule_h = (font_size * 0.06).max(1.0);
            let top_gap = font_size * 0.14;
            let overbar_y = -(body_box.ascent + top_gap);
            let hook_w = font_size * 0.52;
            let mut left_pad = 0.0_f32;
            let mut items = Vec::new();

            if let Some(idx_node) = index {
                let mut idx_box =
                    build_box(idx_node, fonts, font_size * 0.55, false, style_override);
                left_pad = (idx_box.width - hook_w * 0.35).max(0.0);
                idx_box.shift(0.0, overbar_y + idx_box.ascent * 0.6);
                items.extend(idx_box.items);
            }

            let body_x = left_pad + hook_w + font_size * 0.08;
            let bottom_y = body_box.descent.max(font_size * 0.15);
            body_box.shift(body_x, 0.0);

            items.push(Item::stroke(
                vec![
                    (left_pad, bottom_y * 0.2 - font_size * 0.15),
                    (left_pad + hook_w * 0.35, bottom_y),
                    (left_pad + hook_w, overbar_y),
                    (body_x + body_box.width + font_size * 0.08, overbar_y),
                ],
                rule_h,
            ));
            items.extend(body_box.items);

            MathBox::new(
                body_x + body_box.width + font_size * 0.12,
                body_box.ascent + top_gap + rule_h,
                bottom_y,
                items,
            )
        }
        MathNode::Script { base, sub, sup } => {
            let base_box = build_box(base, fonts, font_size, display, style_override);
            let script_size = (font_size * 0.7).max(8.0);
            let mut items = base_box.items;
            let mut extra_w = 0.0_f32;
            let mut ascent = base_box.ascent;
            let mut descent = base_box.descent;

            if let Some(sup_node) = sup {
                let mut sup_box = build_box(sup_node, fonts, script_size, false, style_override);
                let sup_y = -(base_box.ascent * 0.55 + sup_box.descent * 0.5);
                let sup_x = base_box.width + base_box.italic;
                sup_box.shift(sup_x, sup_y);
                extra_w = extra_w.max(base_box.italic + sup_box.width);
                ascent = ascent.max(-sup_y + sup_box.ascent);
                items.extend(sup_box.items);
            }

            if let Some(sub_node) = sub {
                let mut sub_box = build_box(sub_node, fonts, script_size, false, style_override);
                let sub_y = base_box.descent.max(font_size * 0.18) + sub_box.ascent * 0.45;
                sub_box.shift(base_box.width, sub_y);
                extra_w = extra_w.max(sub_box.width);
                descent = descent.max(sub_y + sub_box.descent);
                items.extend(sub_box.items);
            }

            MathBox::new(base_box.width + extra_w, ascent, descent, items)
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
            let mut op_box = run_box(symbol, fonts, op_size, MathFont::Math);
            let script_size = (font_size * 0.68).max(8.0);

            if *limits && (sub.is_some() || sup.is_some()) {
                let mut sup_box = sup
                    .as_ref()
                    .map(|n| build_box(n, fonts, script_size, false, style_override));
                let mut sub_box = sub
                    .as_ref()
                    .map(|n| build_box(n, fonts, script_size, false, style_override));
                let total_w = op_box
                    .width
                    .max(sup_box.as_ref().map_or(0.0, |b| b.width))
                    .max(sub_box.as_ref().map_or(0.0, |b| b.width));
                let gap = font_size * 0.1;

                op_box.shift((total_w - op_box.width) * 0.5, 0.0);
                let mut ascent = op_box.ascent;
                let mut descent = op_box.descent;
                let mut items = op_box.items;

                if let Some(mut s) = sup_box.take() {
                    let y = -(op_box.ascent + gap + s.descent);
                    s.shift((total_w - s.width) * 0.5, y);
                    ascent = (-y + s.ascent).max(ascent);
                    items.extend(s.items);
                }
                if let Some(mut s) = sub_box.take() {
                    let y = op_box.descent + gap + s.ascent;
                    s.shift((total_w - s.width) * 0.5, y);
                    descent = (y + s.descent).max(descent);
                    items.extend(s.items);
                }
                MathBox::new(total_w + font_size * 0.14, ascent, descent, items)
            } else {
                let mut items = op_box.items;
                let mut extra_w = 0.0_f32;
                let mut ascent = op_box.ascent;
                let mut descent = op_box.descent;
                if let Some(sup_node) = sup {
                    let mut s = build_box(sup_node, fonts, script_size, false, style_override);
                    let y = -(op_box.ascent * 0.55);
                    s.shift(op_box.width, y);
                    extra_w = extra_w.max(s.width);
                    ascent = ascent.max(-y + s.ascent);
                    items.extend(s.items);
                }
                if let Some(sub_node) = sub {
                    let mut s = build_box(sub_node, fonts, script_size, false, style_override);
                    let y = op_box.descent + s.ascent * 0.45;
                    s.shift(op_box.width, y);
                    extra_w = extra_w.max(s.width);
                    descent = descent.max(y + s.descent);
                    items.extend(s.items);
                }
                MathBox::new(
                    op_box.width + extra_w + font_size * 0.12,
                    ascent,
                    descent,
                    items,
                )
            }
        }
        MathNode::Delimited { left, right, body } => {
            let mut body_box = build_box(body, fonts, font_size, display, style_override);
            let delim_size = (body_box.height() * 0.92).max(font_size);
            let mut x = 0.0_f32;
            let mut items = Vec::new();
            let mut ascent = body_box.ascent;
            let mut descent = body_box.descent;

            if !left.is_empty() {
                let l = run_box(left, fonts, delim_size, MathFont::Math);
                ascent = ascent.max(l.ascent);
                descent = descent.max(l.descent);
                x += l.width;
                items.extend(l.items);
            }
            body_box.shift(x, 0.0);
            x += body_box.width;
            items.extend(body_box.items);
            if !right.is_empty() {
                let mut r = run_box(right, fonts, delim_size, MathFont::Math);
                r.shift(x, 0.0);
                ascent = ascent.max(r.ascent);
                descent = descent.max(r.descent);
                x += r.width;
                items.extend(r.items);
            }
            MathBox::new(x, ascent, descent, items)
        }
        MathNode::Accent { accent, body } => {
            let body = sole_node(body);
            let mut body_box = build_box(body, fonts, font_size, display, style_override);
            let is_rule = matches!(accent, AccentKind::Overline | AccentKind::Underline);
            if is_rule || body_box.items.len() != 1 {
                body_box.italic = 0.0;
            }
            if is_rule {
                body_box.accent_x = None;
            }
            let rule_h = (font_size * 0.06).max(1.0);
            match accent {
                AccentKind::Overline => {
                    let y = -(body_box.ascent + font_size * 0.1);
                    let rule = Item::rule(0.0, y, body_box.width, rule_h);
                    body_box.items.push(rule);
                    body_box.ascent += font_size * 0.16;
                }
                AccentKind::Underline => {
                    let y = body_box.descent + font_size * 0.08;
                    let rule = Item::rule(0.0, y, body_box.width, rule_h);
                    body_box.items.push(rule);
                    body_box.descent += font_size * 0.16;
                }
                AccentKind::Mark(mark) => place_mark(&mut body_box, *mark, false, fonts, font_size),
                AccentKind::WideMark(mark) => {
                    place_mark(&mut body_box, *mark, true, fonts, font_size);
                }
            }
            body_box
        }
        MathNode::Boxed(body) => {
            let mut body_box = build_box(body, fonts, font_size, display, style_override);
            let pad = font_size * 0.22;
            let rule = (font_size * 0.06).max(1.0);
            body_box.shift(pad, 0.0);
            let total_w = body_box.width + pad * 2.0;
            let top = -(body_box.ascent + pad);
            let bottom = body_box.descent + pad;
            let total_h = bottom - top;
            let mut items = body_box.items;
            items.push(Item::rule(0.0, top, total_w, rule));
            items.push(Item::rule(0.0, bottom - rule, total_w, rule));
            items.push(Item::rule(0.0, top, rule, total_h));
            items.push(Item::rule(total_w - rule, top, rule, total_h));
            MathBox::new(total_w, -top, bottom, items)
        }
        MathNode::Matrix { kind, rows } => {
            let mut built_rows: Vec<Vec<MathBox>> = rows
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|cell| build_box(cell, fonts, font_size, false, style_override))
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
            let mut items = Vec::new();
            let top_y = -total_h * 0.5 - font_size * 0.22;

            if !left_d.is_empty() {
                let mut l = run_box(left_d, fonts, delim_size, MathFont::Math);
                l.shift(0.0, top_y + total_h * 0.5 + l.ascent * 0.3);
                x_offset += l.width + font_size * 0.1;
                items.extend(l.items);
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
                    items.append(&mut cell.items);
                    cur_x += col_widths[c_idx] + col_gap;
                }
                cur_y += row_a + row_d + row_gap;
            }

            let mut total_w = x_offset + grid_w;
            if !right_d.is_empty() {
                let mut r = run_box(right_d, fonts, delim_size, MathFont::Math);
                r.shift(
                    total_w + font_size * 0.1,
                    top_y + total_h * 0.5 + r.ascent * 0.3,
                );
                total_w += r.width + font_size * 0.1;
                items.extend(r.items);
            }

            MathBox::new(total_w, -top_y, total_h + top_y, items)
        }
    }
}

fn sole_node(node: &MathNode) -> &MathNode {
    match node {
        MathNode::Row(items) => match items.as_slice() {
            [item] => sole_node(item),
            _ => node,
        },
        _ => node,
    }
}

fn nominal_box(width: f32, font_size: f32, items: Vec<Item>) -> MathBox {
    MathBox::new(width, font_size * 0.78, font_size * 0.22, items)
}

fn run_box(text: &str, fonts: &MathFonts, font_size: f32, font: MathFont) -> MathBox {
    let metrics = fonts.run(font, text);
    let item = Item::run(text.to_owned(), font, font_size, &metrics, (0.0, 0.0));
    nominal_box(metrics.advance * font_size, font_size, vec![item])
}

fn text_box(runs: &[TextRun], fonts: &MathFonts, font_size: f32) -> MathBox {
    let mut out = nominal_box(0.0, font_size, Vec::new());
    for run in runs {
        let mut child = run_box(&run.text, fonts, font_size, run.font);
        child.shift(out.width, 0.0);
        out.width += child.width;
        out.items.extend(child.items);
    }
    out
}

fn math_box(text: &str, fonts: &MathFonts, font_size: f32, style: Option<StyleKind>) -> MathBox {
    let mut out = nominal_box(0.0, font_size, Vec::new());
    for (index, ch) in text.chars().enumerate() {
        let glyph = styled_char(ch, style).to_string();
        let metrics = fonts.run(MathFont::Math, &glyph);
        let x = out.width + out.italic;
        let item = Item::run(glyph, MathFont::Math, font_size, &metrics, (x, 0.0));
        out.items.push(item);
        out.width = x + metrics.advance * font_size;
        out.italic = metrics.italic * font_size;
        out.accent_x = (index == 0).then_some(metrics.accent_x * font_size);
    }
    out
}

fn place_mark(body: &mut MathBox, mark: char, wide: bool, fonts: &MathFonts, font_size: f32) {
    let body_top = body.bounds().map_or(0.0, |bounds| -bounds.top);
    let max_width = wide.then_some(body.width / font_size);
    let (glyph, is_base) = fonts.accent_glyph(mark, max_width);
    let metrics = fonts.math_glyph(glyph);
    let Some(ink) = metrics.ink else {
        return;
    };
    let x = body.accent_x.unwrap_or(body.width * 0.5) - metrics.accent_x * font_size;
    let y = (fonts.accent_base_height() * font_size - body_top).min(0.0);
    let spacing = spacing_mark(mark)
        .filter(|_| is_base)
        .and_then(|spacing| Some((spacing, fonts.run(MathFont::Math, spacing).ink?)));
    let primitive = match spacing {
        Some((spacing, spacing_ink)) => MathPrimitive::GlyphRun {
            x: x + (ink.left - spacing_ink.left) * font_size,
            y: y + (ink.top - spacing_ink.top) * font_size,
            text: spacing.to_owned(),
            font_size,
            font: MathFont::Math,
        },
        None => MathPrimitive::Outline(GlyphOutline {
            x,
            y,
            font_size,
            glyph: glyph.0,
            segments: fonts.math_outline(glyph),
        }),
    };
    let bounds = Ink {
        left: x + ink.left * font_size,
        top: y + ink.top * font_size,
        right: x + ink.right * font_size,
        bottom: y + ink.bottom * font_size,
    };
    body.ascent = body.ascent.max(-bounds.top);
    body.items.push(Item {
        bounds,
        primitive: Some(primitive),
    });
}

fn spacing_mark(mark: char) -> Option<&'static str> {
    match mark {
        '\u{0300}' => Some("\u{0060}"),
        '\u{0301}' => Some("\u{00B4}"),
        '\u{0302}' => Some("\u{02C6}"),
        '\u{0303}' => Some("\u{02DC}"),
        '\u{0304}' => Some("\u{00AF}"),
        '\u{0306}' => Some("\u{02D8}"),
        '\u{0307}' => Some("\u{02D9}"),
        '\u{0308}' => Some("\u{00A8}"),
        '\u{030A}' => Some("\u{02DA}"),
        '\u{030C}' => Some("\u{02C7}"),
        _ => None,
    }
}

fn is_binary_or_relation(s: &str) -> bool {
    matches!(s, "+" | "\u{2212}" | "=" | "<" | ">" | "\u{2236}")
}
