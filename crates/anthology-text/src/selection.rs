use std::ops::Range;

use crate::buffer::Content;
use crate::error::PositionError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisualKind {
    Char,
    Line,
    Block { to_line_end: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectionKind {
    Exclusive,
    Visual(VisualKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Selection {
    pub anchor: usize,
    pub head: usize,
    pub kind: SelectionKind,
}

impl Selection {
    pub fn caret(at: usize) -> Self {
        Selection {
            anchor: at,
            head: at,
            kind: SelectionKind::Exclusive,
        }
    }

    pub fn ranges(&self, content: &Content) -> Result<Vec<Range<usize>>, PositionError> {
        content.check_grapheme_boundary(self.anchor)?;
        content.check_grapheme_boundary(self.head)?;
        let start = self.anchor.min(self.head);
        let end = self.anchor.max(self.head);
        let range = match self.kind {
            SelectionKind::Exclusive => start..end,
            SelectionKind::Visual(VisualKind::Char) => start..content.grapheme_after(end)?.end,
            SelectionKind::Visual(VisualKind::Line) => {
                content.line_range(content.line_of(start))?.start
                    ..content.line_range(content.line_of(end))?.end
            }
            SelectionKind::Visual(VisualKind::Block { to_line_end }) => {
                return self.block_ranges(content, to_line_end);
            }
        };
        Ok(vec![range])
    }

    fn block_ranges(
        &self,
        content: &Content,
        to_line_end: bool,
    ) -> Result<Vec<Range<usize>>, PositionError> {
        let anchor_column = content.grapheme_column(self.anchor)?;
        let head_column = content.grapheme_column(self.head)?;
        let left = anchor_column.min(head_column);
        let right = anchor_column.max(head_column) + 1;
        let first_line = content.line_of(self.anchor.min(self.head));
        let last_line = content.line_of(self.anchor.max(self.head));
        let mut ranges = Vec::new();
        for line in first_line..=last_line {
            let block_start = content.offset_at_grapheme_column(line, left)?;
            let block_end = if to_line_end {
                content.line_content_range(line)?.end
            } else {
                content.offset_at_grapheme_column(line, right)?
            };
            if block_start < block_end {
                ranges.push(block_start..block_end);
            }
        }
        Ok(ranges)
    }
}

impl Content {
    pub fn grapheme_after(&self, at: usize) -> Result<Range<usize>, PositionError> {
        self.check_grapheme_boundary(at)?;
        Ok(at..self.next_grapheme_boundary(at)?.unwrap_or(at))
    }
}
