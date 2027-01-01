use crate::fonts::MathFont;
use crate::layout::{Context, MathBox, run_box};
use crate::parser::{Align, MathNode, MatrixKind};
use crate::row::lay_out_list;
use crate::spacing::Size;

impl MatrixKind {
    fn delimiters(&self) -> (&'static str, &'static str) {
        match self {
            Self::Plain | Self::Small | Self::Array(_) | Self::Aligned => ("", ""),
            Self::Paren => ("(", ")"),
            Self::Bracket => ("[", "]"),
            Self::Brace => ("{", "}"),
            Self::Bar => ("|", "|"),
            Self::DoubleBar => ("\u{2016}", "\u{2016}"),
            Self::Cases => ("{", ""),
        }
    }

    fn side_space(&self) -> f32 {
        match self {
            Self::Small => 3.0 / 18.0,
            Self::Array(_) => 0.5,
            _ => 0.0,
        }
    }

    fn space_after(&self, column: usize) -> f32 {
        match self {
            Self::Small => 5.0 / 18.0,
            Self::Aligned if column.is_multiple_of(2) => 0.0,
            _ => 1.0,
        }
    }

    fn align(&self, column: usize) -> Align {
        match self {
            Self::Cases => Align::Left,
            Self::Aligned if column.is_multiple_of(2) => Align::Right,
            Self::Aligned => Align::Left,
            Self::Array(columns) => columns.get(column).copied().unwrap_or(Align::Center),
            _ => Align::Center,
        }
    }
}

pub fn lay_out_matrix(kind: &MatrixKind, rows: &[Vec<MathNode>], context: Context<'_>) -> MathBox {
    let font_size = context.size();
    let cell_context = match (kind, context.style.size) {
        (MatrixKind::Small, _) => context.switched_to(Size::Script),
        (_, Size::Display) => context.switched_to(Size::Text),
        (_, size) => context.switched_to(size),
    };
    let cell_size = cell_context.size();
    let built_rows: Vec<Vec<MathBox>> = rows
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| lay_out_list(cell, cell_context))
                .collect()
        })
        .collect();
    let column_count = built_rows.iter().map(Vec::len).max().unwrap_or(0);
    let mut columns = vec![(0.0_f32, 0.0_f32); column_count];
    for row in &built_rows {
        for ((_, width), cell) in columns.iter_mut().zip(row) {
            *width = width.max(cell.width);
        }
    }
    let side = kind.side_space() * font_size;
    let mut grid_width = side;
    for (index, (x, width)) in columns.iter_mut().enumerate() {
        *x = grid_width;
        grid_width += *width;
        if index + 1 < column_count {
            grid_width += kind.space_after(index) * font_size;
        }
    }
    grid_width += side;

    let row_gap = cell_size * 0.35;
    let row_metrics: Vec<(f32, f32)> = built_rows
        .iter()
        .map(|row| {
            let ascents = row.iter().map(|cell| cell.ascent);
            let descents = row.iter().map(|cell| cell.descent);
            (
                ascents.fold(cell_size * 0.75, f32::max),
                descents.fold(cell_size * 0.25, f32::max),
            )
        })
        .collect();
    let total_h: f32 = row_metrics.iter().map(|(a, d)| a + d).sum::<f32>()
        + row_gap * (row_metrics.len().saturating_sub(1) as f32);
    let top_y = -total_h * 0.5 - font_size * 0.22;

    let (left, right) = kind.delimiters();
    let delimiter_size = (total_h * 0.85).max(font_size);
    let mut items = Vec::new();
    let mut delimiter = |text: &str, x: f32| {
        if text.is_empty() {
            return 0.0;
        }
        let mut fence = run_box(text, context.fonts, delimiter_size, MathFont::Math);
        fence.shift(x, top_y + total_h * 0.5 + fence.ascent * 0.3);
        items.append(&mut fence.items);
        fence.width
    };
    let grid_x = delimiter(left, 0.0);
    let width = grid_x + grid_width + delimiter(right, grid_x + grid_width);

    let mut row_y = top_y;
    for (row, (ascent, descent)) in built_rows.into_iter().zip(row_metrics) {
        for (index, (mut cell, (x, width))) in row.into_iter().zip(&columns).enumerate() {
            let slack = width - cell.width;
            let indent = match kind.align(index) {
                Align::Left => 0.0,
                Align::Center => slack * 0.5,
                Align::Right => slack,
            };
            cell.shift(grid_x + x + indent, row_y + ascent);
            items.append(&mut cell.items);
        }
        row_y += ascent + descent + row_gap;
    }
    MathBox::new(width, -top_y, total_h + top_y, items)
}
