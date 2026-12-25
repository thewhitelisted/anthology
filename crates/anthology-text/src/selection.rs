use std::ops::Range;

use unicode_properties::{EmojiStatus, UnicodeEmoji};
use unicode_segmentation::UnicodeSegmentation;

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelectUnit {
    Word,
    Line,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WordClass {
    Word,
    Space,
    Emoji,
    Other,
}

fn shows_as_emoji(first: char, grapheme: &str) -> bool {
    let status = first.emoji_status();
    let presentation = matches!(
        status,
        EmojiStatus::EmojiPresentation
            | EmojiStatus::EmojiPresentationAndModifierBase
            | EmojiStatus::EmojiPresentationAndEmojiComponent
            | EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
    );
    let mut rest = grapheme.chars().skip(1);
    let marked = rest.clone().any(|c| {
        c == '\u{FE0F}'
            || c == '\u{20E3}'
            || c.emoji_status() == EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
    });
    first.is_emoji_char() && !rest.any(|c| c == '\u{FE0E}') && (presentation || marked)
}

#[cfg(test)]
thread_local! {
    static PROBES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn probe() {
    #[cfg(test)]
    PROBES.with(|probes| probes.set(probes.get() + 1));
}

fn word_class(grapheme: &str) -> WordClass {
    match grapheme.chars().next() {
        Some(c) if shows_as_emoji(c, grapheme) => WordClass::Emoji,
        Some(c) if c.is_alphanumeric() || c == '_' => WordClass::Word,
        Some(c) if c.is_whitespace() => WordClass::Space,
        _ => WordClass::Other,
    }
}

impl Selection {
    pub fn spanning_units(origin: Range<usize>, target: Range<usize>) -> Self {
        let (anchor, head) = if target.start < origin.start {
            (origin.end, target.start)
        } else {
            (origin.start, origin.end.max(target.end))
        };
        Selection {
            anchor,
            head,
            kind: SelectionKind::Exclusive,
        }
    }
}

impl Content {
    pub fn word_at(&self, at: usize) -> Result<Range<usize>, PositionError> {
        self.word_at_with_delimiters(at, &[])
    }

    pub fn word_at_with_delimiters(
        &self,
        at: usize,
        delimiters: &[Range<usize>],
    ) -> Result<Range<usize>, PositionError> {
        self.check_grapheme_boundary(at)?;
        let line = self.line_content_range(self.line_of(at))?;
        let text = self
            .slice(line.clone())
            .expect("a line's content range lies inside the text on char boundaries");
        let mut on_line: Vec<&Range<usize>> = delimiters
            .iter()
            .filter(|d| {
                probe();
                d.start < line.end && line.start < d.end
            })
            .collect();
        on_line.sort_unstable_by_key(|d| d.start);
        let mut pending = on_line.into_iter().peekable();
        let mut masked_until = 0;
        let classes: Vec<(usize, WordClass)> = text
            .grapheme_indices(true)
            .map(|(start, grapheme)| {
                let absolute = line.start + start;
                while let Some(d) = pending.next_if(|d| {
                    probe();
                    d.start <= absolute
                }) {
                    masked_until = masked_until.max(d.end);
                }
                let class = if absolute < masked_until {
                    WordClass::Other
                } else {
                    word_class(grapheme)
                };
                (start, class)
            })
            .collect();
        let Some(last) = classes.len().checked_sub(1) else {
            return Ok(at..at);
        };
        let rel = at - line.start;
        let hit = classes.partition_point(|&(start, _)| start < rel).min(last);
        let class = classes[hit].1;
        let first = classes[..hit]
            .iter()
            .rposition(|&(_, c)| c != class)
            .map_or(0, |i| i + 1);
        let end = classes[hit..]
            .iter()
            .position(|&(_, c)| c != class)
            .map_or(text.len(), |i| classes[hit + i].0);
        Ok(line.start + classes[first].0..line.start + end)
    }

    pub fn unit_at(&self, at: usize, unit: SelectUnit) -> Result<Range<usize>, PositionError> {
        match unit {
            SelectUnit::Word => self.word_at(at),
            SelectUnit::Line => {
                self.check_grapheme_boundary(at)?;
                self.line_range(self.line_of(at))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::PROBES;
    use crate::{Loaded, TextBuffer};

    #[test]
    fn delimiter_probes_grow_with_line_and_delimiter_count_not_their_product() {
        let units = 2000;
        let line = "_a_ ".repeat(units);
        let text = format!("{line}\n{line}\n{line}");
        let Loaded::Editable(buffer) = TextBuffer::load(text.as_bytes().to_vec()) else {
            panic!("ASCII text loads as editable");
        };
        let delimiters: Vec<_> = (0..3 * units)
            .flat_map(|unit| {
                let start = unit * 4 + unit / units;
                [start..start + 1, start + 2..start + 3]
            })
            .collect();
        let clicked = line.len() + 1;
        let clusters = line.len();
        PROBES.with(|probes| probes.set(0));
        assert_eq!(
            buffer.word_at_with_delimiters(clicked + 1, &delimiters),
            Ok(clicked + 1..clicked + 2)
        );
        let probes = PROBES.with(std::cell::Cell::get);
        assert!(
            probes <= delimiters.len() + 2 * clusters,
            "{probes} probes for {clusters} clusters and {} delimiters",
            delimiters.len()
        );
    }
}
