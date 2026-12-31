use anthology_text::{Loaded, TextBuffer};
use gpui::SharedString;

use crate::editor_state::snap_grapheme_back;
use crate::outline::{OutlineHeading, heading_indent_px};

pub const OUTLINE_ROW_LINE_H: f32 = 15.0;
pub const OUTLINE_ROW_PAD_Y: f32 = 5.0;
pub const OUTLINE_ROW_MAX_LINES: usize = 2;
pub const OUTLINE_GROUP_GAP: f32 = 7.0;
const ELLIPSIS: char = '\u{2026}';

#[derive(Debug, Clone, PartialEq)]
pub struct OutlineRow {
    pub title: SharedString,
    pub shown: SharedString,
    pub lines: usize,
    pub indent: f32,
    pub gap_above: f32,
    pub top: f32,
    pub target_offset: usize,
}

impl OutlineRow {
    pub fn is_clipped(&self) -> bool {
        self.shown != self.title
    }

    pub fn height(&self) -> f32 {
        OUTLINE_ROW_PAD_Y * 2.0 + OUTLINE_ROW_LINE_H * self.lines as f32
    }

    pub fn bottom(&self) -> f32 {
        self.top + self.height()
    }
}

pub fn listed_outline_start(headings: &[OutlineHeading]) -> usize {
    let title_is_only_h1 = headings.first().is_some_and(|first| first.level == 1)
        && headings.iter().filter(|heading| heading.level == 1).count() == 1;
    usize::from(title_is_only_h1)
}

fn whole_graphemes(title: &str, end: usize) -> usize {
    match TextBuffer::load(title.as_bytes().to_vec()) {
        Loaded::Editable(buffer) if buffer.len_bytes() == title.len() => {
            snap_grapheme_back(&buffer, end)
        }
        _ => end,
    }
}

fn clamp_title(title: &str, line_count: impl Fn(&str) -> usize) -> (String, usize) {
    let lines = line_count(title).max(1);
    if lines <= OUTLINE_ROW_MAX_LINES {
        return (title.to_owned(), lines);
    }
    let clipped = |end: usize| format!("{}{ELLIPSIS}", title[..end].trim_end());
    let ends: Vec<usize> = title.char_indices().map(|(at, _)| at).collect();
    let fitting = ends.partition_point(|&end| line_count(&clipped(end)) <= OUTLINE_ROW_MAX_LINES);
    let end = fitting.checked_sub(1).map_or(0, |last| ends[last]);
    let shown = clipped(whole_graphemes(title, end));
    let lines = line_count(&shown).clamp(1, OUTLINE_ROW_MAX_LINES);
    (shown, lines)
}

pub(super) fn build_rows(
    listed: &[OutlineHeading],
    width: f32,
    line_count: impl Fn(&str, f32) -> usize,
) -> Vec<OutlineRow> {
    let min_level = listed.iter().map(|h| h.level).min().unwrap_or(1);
    let mut rows: Vec<OutlineRow> = Vec::with_capacity(listed.len());
    let mut previous_level = min_level;
    for heading in listed {
        let indent = heading_indent_px(heading.level, min_level);
        let starts_group = heading.level == min_level && previous_level > min_level;
        let gap_above = if starts_group { OUTLINE_GROUP_GAP } else { 0.0 };
        let (shown, lines) = clamp_title(&heading.title, |text| line_count(text, width - indent));
        rows.push(OutlineRow {
            title: heading.title.clone().into(),
            shown: shown.into(),
            lines,
            indent,
            gap_above,
            top: rows.last().map_or(0.0, OutlineRow::bottom) + gap_above,
            target_offset: heading.content_offset,
        });
        previous_level = heading.level;
    }
    rows
}

pub fn outline_scroll_to_show(
    scroll: f32,
    row_top: f32,
    row_bottom: f32,
    viewport: f32,
    content: f32,
    margin: f32,
) -> f32 {
    let margin = margin
        .min((viewport - (row_bottom - row_top)) * 0.5)
        .max(0.0);
    let max_scroll = (content - viewport).max(0.0);
    let lowest = row_bottom + margin - viewport;
    let highest = row_top - margin;
    scroll.max(lowest).min(highest).clamp(0.0, max_scroll)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn headings(levels: &[u8]) -> Vec<OutlineHeading> {
        levels
            .iter()
            .enumerate()
            .map(|(at, &level)| OutlineHeading {
                level,
                title: format!("Heading {at}"),
                byte_offset: at * 20,
                content_offset: at * 20 + usize::from(level) + 1,
            })
            .collect()
    }

    fn words_per_line(limit: usize) -> impl Fn(&str) -> usize {
        move |text| {
            let mut lines = 1;
            let mut used = 0;
            for word in text.split(' ') {
                let len = word.chars().count();
                if used > 0 && used + 1 + len > limit {
                    lines += 1;
                    used = 0;
                }
                used += len + usize::from(used > 0);
                while used > limit {
                    lines += 1;
                    used -= limit;
                }
            }
            lines
        }
    }

    #[test]
    fn only_a_leading_sole_h1_is_left_out_of_the_list() {
        for (levels, start) in [
            (&[][..], 0),
            (&[1], 1),
            (&[1, 2, 3], 1),
            (&[1, 3, 3], 1),
            (&[1, 2, 1], 0),
            (&[2, 1, 2], 0),
            (&[2, 3], 0),
        ] {
            assert_eq!(listed_outline_start(&headings(levels)), start, "{levels:?}");
        }
    }

    #[test]
    fn rows_have_fixed_heights_indents_and_group_gaps() {
        let rows = build_rows(&headings(&[2, 3, 4, 6, 3, 2, 2, 4, 2]), 120.0, |_, _| 1);
        let indents: Vec<f32> = rows.iter().map(|row| row.indent).collect();
        assert_eq!(indents, [0.0, 10.0, 20.0, 20.0, 10.0, 0.0, 0.0, 20.0, 0.0]);
        let tops: Vec<f32> = rows.iter().map(|row| row.top).collect();
        assert_eq!(
            tops,
            [0.0, 25.0, 50.0, 75.0, 100.0, 132.0, 157.0, 182.0, 214.0]
        );
        assert!(rows.iter().all(|row| row.height() == 25.0));
        let two_line = build_rows(&headings(&[2, 3]), 120.0, |_, _| 2);
        assert_eq!(two_line[0].height(), 40.0);
        assert_eq!(two_line[1].top, 40.0);
    }

    #[test]
    fn titles_wrap_in_the_width_left_after_their_indent() {
        let widths = std::cell::RefCell::new(Vec::new());
        build_rows(&headings(&[2, 3, 6]), 120.0, |_, width| {
            widths.borrow_mut().push(width);
            1
        });
        assert_eq!(*widths.borrow(), [120.0, 110.0, 100.0]);
    }

    #[test]
    fn long_titles_stop_at_two_lines_with_an_ellipsis() {
        let count = words_per_line(10);
        assert_eq!(clamp_title("Short", &count), ("Short".to_owned(), 1));
        assert_eq!(
            clamp_title("Exactly ten more", &count),
            ("Exactly ten more".to_owned(), 2)
        );
        let title = "Writing back safely while another editor has the note open";
        let (shown, lines) = clamp_title(title, &count);
        assert_eq!(lines, 2);
        assert_eq!(count(&shown), 2);
        assert_eq!(shown, "Writing back safe\u{2026}");
    }

    #[test]
    fn a_clipped_title_never_splits_a_grapheme() {
        let family = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
        let title = family.repeat(12);
        let (shown, _) = clamp_title(&title, words_per_line(8));
        let kept = shown.strip_suffix('\u{2026}').expect("ellipsis");
        assert!(!kept.is_empty());
        assert_eq!(kept, family.repeat(kept.len() / family.len()));
    }

    #[test]
    fn the_list_moves_only_as_far_as_the_active_row_needs() {
        let show =
            |scroll, top| outline_scroll_to_show(scroll, top, top + 25.0, 200.0, 1000.0, 28.0);
        assert_eq!(show(0.0, 50.0), 0.0);
        assert_eq!(show(100.0, 200.0), 100.0);
        assert_eq!(show(0.0, 300.0), 153.0);
        assert_eq!(show(400.0, 300.0), 272.0);
        assert_eq!(show(400.0, 0.0), 0.0);
        assert_eq!(show(0.0, 975.0), 800.0);
        assert_eq!(
            outline_scroll_to_show(50.0, 0.0, 25.0, 200.0, 100.0, 28.0),
            0.0
        );
        for top in 0..975_u16 {
            let top = f32::from(top);
            let scroll = show(500.0, top);
            assert!(
                scroll <= top && top + 25.0 <= scroll + 200.0,
                "row at {top}"
            );
        }
    }
}
