use crate::alphabet::StyleKind;
use crate::fonts::MathFont;
use crate::layout::{Context, MathBox, build_box};
use crate::parser::{MathNode, MatrixKind, Space};
use crate::spacing::{self, Class, Item, Metrics};

const UNITS_PER_MU: f32 = 65536.0;
const MU_PER_EM: f32 = 18.0;

pub struct Row<'a> {
    start: Context<'a>,
    now: Context<'a>,
    items: Vec<Item>,
    boxes: Vec<MathBox>,
}

pub fn lay_out_list(node: &MathNode, context: Context<'_>) -> MathBox {
    let mut row = Row::new(context);
    row.extend(node);
    row.finish()
}

pub fn lay_out_group(node: &MathNode, context: Context<'_>) -> MathBox {
    MathBox {
        italic: 0.0,
        ..lay_out_list(node, context)
    }
}

impl<'a> Row<'a> {
    pub fn new(context: Context<'a>) -> Self {
        Self {
            start: context,
            now: context,
            items: Vec::new(),
            boxes: Vec::new(),
        }
    }

    pub fn extend(&mut self, node: &MathNode) {
        let mut nodes = Vec::new();
        splice(items_of(node), self.start.alphabet, &mut nodes);
        for (node, alphabet) in nodes {
            match node {
                MathNode::Space(space) => {
                    if let Some(item) = self.space(*space) {
                        self.settle_italic(false);
                        self.items.push(item);
                    }
                }
                MathNode::Style(size) => {
                    self.settle_italic(false);
                    self.now = self.now.switched_to(*size);
                    self.items.push(Item::Style(*size));
                }
                _ => {
                    let context = self.now.with_alphabet(alphabet);
                    self.settle_italic(node.starts_with_a_glyph());
                    self.push(node.class(), build_box(node, context));
                }
            }
        }
    }

    pub fn extent(&self) -> (f32, f32) {
        self.boxes
            .iter()
            .fold((0.0, 0.0), |(ascent, descent), child| {
                (child.ascent.max(ascent), child.descent.max(descent))
            })
    }

    pub fn enclose(&mut self, open: MathBox, close: MathBox) {
        self.settle_italic(false);
        let width = self.units(open.width);
        let class = Class::Open;
        self.items.insert(0, Item::Atom { class, width });
        self.boxes.insert(0, open);
        self.push(Class::Close, close);
    }

    pub fn finish(self) -> MathBox {
        let size = self.start.size();
        let mu = |style| (UNITS_PER_MU * self.start.size_of(style) / size).round() as u32;
        let metrics = Metrics {
            text_mu: mu(spacing::Size::Text),
            script_mu: mu(spacing::Size::Script),
            script_script_mu: mu(spacing::Size::ScriptScript),
        };
        let row = spacing::row(metrics, self.start.style, &self.items);
        let em = |units: i64| units as f32 * size / (UNITS_PER_MU * MU_PER_EM);
        let (ascent, descent) = self.extent();
        let mut out = MathBox::new(em(row.width), ascent, descent, Vec::new());
        if let (Some(Item::Atom { .. }), Some(last)) = (self.items.last(), self.boxes.last()) {
            out.italic = last.italic;
        }
        if let [only] = self.boxes.as_slice() {
            out.accent_x = only.accent_x;
        }
        if self
            .items
            .iter()
            .any(|item| matches!(item, Item::Mu(_) | Item::Kern(_)))
        {
            out.reserve_space(size);
        }
        for (mut child, placed) in self.boxes.into_iter().zip(row.placed) {
            child.shift(em(placed.x), 0.0);
            out.items.extend(child.items);
        }
        out
    }

    fn units(&self, width: f32) -> i64 {
        (width / self.start.size() * UNITS_PER_MU * MU_PER_EM).round() as i64
    }

    fn push(&mut self, class: Class, child: MathBox) {
        let width = self.units(child.width);
        self.items.push(Item::Atom { class, width });
        self.boxes.push(child);
    }

    fn settle_italic(&mut self, before_a_glyph: bool) {
        let Some(last) = self.boxes.last() else {
            return;
        };
        if !(before_a_glyph || last.keeps_italic) {
            return;
        }
        let italic = self.units(last.italic);
        if let Some(Item::Atom { width, .. }) = self.items.last_mut() {
            *width += italic;
        }
    }

    fn space(&self, space: Space) -> Option<Item> {
        let base = self.start.base;
        match space {
            Space::Mu(count) => Some(Item::Mu(count)),
            Space::MuOutsideScripts(count) => {
                (!self.now.style.size.is_script()).then_some(Item::Mu(count))
            }
            Space::Quads(count) => Some(Item::Kern(self.units(base * f32::from(count)))),
            Space::Word => {
                let word = self.start.fonts.advance(MathFont::Text, " ");
                Some(Item::Kern(self.units(base * word)))
            }
        }
    }
}

fn items_of(node: &MathNode) -> &[MathNode] {
    match node {
        MathNode::Row(items) => items,
        _ => std::slice::from_ref(node),
    }
}

fn splice<'n>(
    items: &'n [MathNode],
    alphabet: Option<StyleKind>,
    out: &mut Vec<(&'n MathNode, Option<StyleKind>)>,
) {
    for item in items {
        match item {
            MathNode::Spliced(items) => splice(items, alphabet, out),
            MathNode::Styled { style, body } if style.joins_the_row() => {
                splice(items_of(body), Some(*style), out);
            }
            _ => out.push((item, alphabet)),
        }
    }
}

impl MathNode {
    pub fn class(&self) -> Class {
        match self {
            Self::Atom { class, .. } | Self::Fence { class, .. } => *class,
            Self::Function(_) | Self::BigOp { .. } => Class::Op,
            Self::Script { base, .. } => base.class(),
            Self::Styled { style, body } => match (style, items_of(body)) {
                (StyleKind::Roman | StyleKind::Italic, _) => Class::Ord,
                (StyleKind::BoldItalic, [only]) => match only.class() {
                    class @ (Class::Bin | Class::Rel) => class,
                    _ => Class::Ord,
                },
                (_, [only]) => only.class(),
                _ => Class::Ord,
            },
            Self::Delimited { .. } => Class::Inner,
            Self::Matrix { kind, .. } => match kind {
                MatrixKind::Plain
                | MatrixKind::Small
                | MatrixKind::Array(_)
                | MatrixKind::Aligned => Class::Ord,
                MatrixKind::Paren
                | MatrixKind::Bracket
                | MatrixKind::Brace
                | MatrixKind::Bar
                | MatrixKind::DoubleBar
                | MatrixKind::Cases => Class::Inner,
            },
            Self::Row(_)
            | Self::Spliced(_)
            | Self::Text(_)
            | Self::Space(_)
            | Self::Style(_)
            | Self::Frac { .. }
            | Self::Sqrt { .. }
            | Self::Accent { .. }
            | Self::Boxed(_) => Class::Ord,
        }
    }

    fn starts_with_a_glyph(&self) -> bool {
        match self {
            Self::Atom { class, .. } => *class != Class::Inner,
            Self::BigOp { symbol, .. } => symbol.chars().count() == 1,
            Self::Script { base, .. } => base.starts_with_a_glyph(),
            Self::Styled { style, body } => match (style, items_of(body)) {
                (StyleKind::Roman | StyleKind::Italic, [only]) => only.is_a_math_symbol(),
                (_, [first, ..]) => style.joins_the_row() && first.starts_with_a_glyph(),
                _ => false,
            },
            _ => false,
        }
    }

    fn is_a_math_symbol(&self) -> bool {
        match self {
            Self::Atom { text, .. } => {
                self.stands_for_its_group() && !text.chars().all(|ch| ch.is_ascii_alphanumeric())
            }
            Self::Styled { style, .. } => {
                (!style.joins_the_row() || self.stands_for_its_group())
                    && self.starts_with_a_glyph()
            }
            _ => false,
        }
    }
}
