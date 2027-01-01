use anthology_text::{Loaded, TextBuffer};
use gpui::SharedString;

use crate::editor_state::snap_grapheme_back;
use crate::outline::{OUTLINE_MIN_HEADINGS, OutlineHeading};

pub const OUTLINE_ROW_LINE_H: f32 = 14.0;
pub const OUTLINE_ROW_PAD_Y: f32 = 4.0;
const ELLIPSIS: char = '\u{2026}';
const LONGEST_STUB: usize = 2;

#[derive(Debug, Clone, PartialEq)]
pub struct OutlineRow {
    pub title: SharedString,
    pub lines: Vec<SharedString>,
    pub is_clipped: bool,
    pub top: f32,
    pub heading: usize,
    pub target_offset: usize,
}

impl OutlineRow {
    pub fn text_height(&self) -> f32 {
        OUTLINE_ROW_LINE_H * self.lines.len() as f32
    }

    pub fn height(&self) -> f32 {
        OUTLINE_ROW_PAD_Y * 2.0 + self.text_height()
    }

    pub fn bottom(&self) -> f32 {
        self.top + self.height()
    }
}

pub(super) trait MeasureTitle {
    fn width(&self, text: &str) -> f32;
    fn first_break(&self, text: &str, room: f32) -> Option<usize>;
}

pub fn main_outline_level(headings: &[OutlineHeading]) -> Option<u8> {
    (1..=6)
        .find(|level| headings.iter().filter(|h| h.level == *level).count() >= OUTLINE_MIN_HEADINGS)
}

pub fn listed_outline_heading(headings: &[OutlineHeading], current: usize) -> Option<usize> {
    let main = main_outline_level(headings)?;
    let nearest = headings
        .get(..=current)?
        .iter()
        .rposition(|heading| heading.level <= main)?;
    (headings[nearest].level == main).then_some(nearest)
}

fn whole_graphemes(title: &str, end: usize) -> usize {
    match TextBuffer::load(title.as_bytes().to_vec()) {
        Loaded::Editable(buffer) if buffer.len_bytes() == title.len() => {
            snap_grapheme_back(&buffer, end)
        }
        _ => end,
    }
}

fn cut_title(text: &str, room: f32, measure: &impl MeasureTitle) -> (String, bool) {
    if measure.width(text) <= room {
        return (text.to_owned(), false);
    }
    let cut = |end: usize| {
        let kept = text[..end].trim_end().trim_end_matches([',', ';', ':']);
        format!("{kept}{ELLIPSIS}")
    };
    let ends: Vec<usize> = text.char_indices().map(|(at, _)| at).collect();
    let fitting = ends.partition_point(|&end| measure.width(&cut(end)) <= room);
    let end = fitting.checked_sub(1).map_or(0, |last| ends[last]);
    let end = whole_graphemes(text, end);
    let end = match text[..end].rfind(' ') {
        Some(space)
            if space > 0
                && !text[end..].starts_with(' ')
                && text[space + 1..end].chars().count() <= LONGEST_STUB =>
        {
            space
        }
        _ => end,
    };
    (cut(end), true)
}

pub(super) fn is_right_to_left(ch: char) -> bool {
    matches!(
        ch,
        '\u{590}'..='\u{8ff}'
            | '\u{fb1d}'..='\u{fdff}'
            | '\u{fe70}'..='\u{fefe}'
            | '\u{10800}'..='\u{10fff}'
            | '\u{1e800}'..='\u{1efff}'
    )
}

fn break_in_reading_order(title: &str, room: f32, measure: &impl MeasureTitle) -> usize {
    let fits = |end: &usize| measure.width(title[..*end].trim_end()) <= room;
    let words: Vec<usize> = title.match_indices(' ').map(|(at, _)| at + 1).collect();
    if let Some(last) = words.partition_point(fits).checked_sub(1) {
        return words[last];
    }
    let ends: Vec<usize> = title.char_indices().map(|(at, _)| at).collect();
    let end = ends.partition_point(fits).checked_sub(1);
    whole_graphemes(title, end.map_or(0, |last| ends[last]))
}

fn split_title(title: &str, room: f32, measure: &impl MeasureTitle) -> (Vec<String>, bool) {
    let rest_at = if measure.width(title) <= room {
        None
    } else if title.chars().any(is_right_to_left) {
        Some(break_in_reading_order(title, room, measure)).filter(|at| *at > 0)
    } else {
        measure.first_break(title, room)
    };
    match rest_at {
        Some(at) if !title[at..].trim_start().is_empty() => {
            let (rest, is_clipped) = cut_title(title[at..].trim_start(), room, measure);
            (vec![title[..at].trim_end().to_owned(), rest], is_clipped)
        }
        _ => {
            let (line, is_clipped) = cut_title(title, room, measure);
            (vec![line], is_clipped)
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct TitleLines {
    pub(super) title: SharedString,
    pub(super) lines: Vec<SharedString>,
    pub(super) is_clipped: bool,
}

pub(super) fn title_lines(title: &str, room: f32, measure: &impl MeasureTitle) -> TitleLines {
    let (lines, is_clipped) = split_title(title, room, measure);
    TitleLines {
        title: title.to_owned().into(),
        lines: lines.into_iter().map(SharedString::from).collect(),
        is_clipped,
    }
}

pub(super) fn build_rows(
    headings: &[OutlineHeading],
    mut shown: impl FnMut(&str) -> TitleLines,
) -> Vec<OutlineRow> {
    let main = main_outline_level(headings);
    let mut top = 0.0;
    headings
        .iter()
        .enumerate()
        .filter(|(_, heading)| Some(heading.level) == main)
        .map(|(at, heading)| {
            let TitleLines {
                title,
                lines,
                is_clipped,
            } = shown(&heading.title);
            let row = OutlineRow {
                title,
                lines,
                is_clipped,
                top,
                heading: at,
                target_offset: heading.content_offset,
            };
            top = row.bottom();
            row
        })
        .collect()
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

    struct Monospace;

    impl MeasureTitle for Monospace {
        fn width(&self, text: &str) -> f32 {
            text.chars().count() as f32
        }

        fn first_break(&self, text: &str, room: f32) -> Option<usize> {
            let mut word_start = None;
            let mut previous = '\0';
            for (count, (at, ch)) in text.char_indices().enumerate() {
                if previous == ' ' && ch != ' ' {
                    word_start = Some(at);
                }
                if (count + 1) as f32 > room && ch != ' ' {
                    return Some(word_start.unwrap_or(at));
                }
                previous = ch;
            }
            None
        }
    }

    #[test]
    fn the_shallowest_repeated_level_is_listed() {
        for (levels, main) in [
            (&[][..], None),
            (&[1], None),
            (&[1, 2], None),
            (&[2, 1], None),
            (&[1, 2, 2, 3, 3], Some(2)),
            (&[1, 2, 3, 3], Some(3)),
            (&[1, 2, 1], Some(1)),
            (&[2, 3, 2], Some(2)),
            (&[1, 4, 4, 6, 6], Some(4)),
        ] {
            assert_eq!(main_outline_level(&headings(levels)), main, "{levels:?}");
        }
        let rows = build_rows(&headings(&[1, 2, 3, 2, 4, 2]), |title| {
            title_lines(title, 50.0, &Monospace)
        });
        let listed: Vec<usize> = rows.iter().map(|row| row.heading).collect();
        assert_eq!(listed, [1, 3, 5]);
    }

    #[test]
    fn a_deeper_heading_marks_the_listed_heading_it_belongs_to() {
        let note = headings(&[1, 2, 3, 4, 2, 3, 1, 3]);
        let marked: Vec<Option<usize>> =
            (0..8).map(|at| listed_outline_heading(&note, at)).collect();
        assert_eq!(main_outline_level(&note), Some(1));
        assert_eq!(marked, [0, 0, 0, 0, 0, 0, 6, 6].map(Some).to_vec());
        let note = headings(&[1, 3, 2, 3, 4, 2, 6]);
        let marked: Vec<Option<usize>> =
            (0..7).map(|at| listed_outline_heading(&note, at)).collect();
        assert_eq!(
            marked,
            [None, None, Some(2), Some(2), Some(2), Some(5), Some(5)]
        );
        let after_appendix = headings(&[2, 2, 1, 3]);
        assert_eq!(listed_outline_heading(&after_appendix, 1), Some(1));
        assert_eq!(listed_outline_heading(&after_appendix, 2), None);
        assert_eq!(listed_outline_heading(&after_appendix, 3), None);
    }

    #[test]
    fn rows_are_one_or_two_lines_tall_without_gaps() {
        let mut note = headings(&[2, 2, 2]);
        note[1].title = "Sync without a server".to_owned();
        let rows = build_rows(&note, |title| title_lines(title, 12.0, &Monospace));
        let heights: Vec<f32> = rows.iter().map(OutlineRow::height).collect();
        assert_eq!(heights, [22.0, 36.0, 22.0]);
        let tops: Vec<f32> = rows.iter().map(|row| row.top).collect();
        assert_eq!(tops, [0.0, 22.0, 58.0]);
    }

    #[test]
    fn long_titles_stop_at_two_lines_with_an_ellipsis() {
        let split = |title: &str, room| split_title(title, room, &Monospace);
        let lines =
            |text: &[&str]| -> Vec<String> { text.iter().map(|line| (*line).to_owned()).collect() };
        assert_eq!(split("Short", 10.0), (lines(&["Short"]), false));
        assert_eq!(
            split("Exactly ten more", 11.0),
            (lines(&["Exactly ten", "more"]), false)
        );
        let title = "Writing back safely while another editor has the note open";
        assert_eq!(
            split(title, 15.0),
            (lines(&["Writing back", "safely while\u{2026}"]), true)
        );
        assert_eq!(
            split("Ones too two, three and", 8.0),
            (lines(&["Ones too", "two\u{2026}"]), true)
        );
        assert_eq!(
            split("Incomprehensibilities", 10.0),
            (lines(&["Incomprehe", "nsibiliti\u{2026}"]), true)
        );
        for room in 4..40_u16 {
            let (lines, _) = split(title, f32::from(room));
            assert!(lines.len() <= 2);
            assert!(
                lines
                    .iter()
                    .all(|line| line.chars().count() <= usize::from(room))
            );
        }
    }

    struct BreaksFromTheLeftEdge;

    impl MeasureTitle for BreaksFromTheLeftEdge {
        fn width(&self, text: &str) -> f32 {
            Monospace.width(text)
        }

        fn first_break(&self, text: &str, room: f32) -> Option<usize> {
            let from_end = text.char_indices().rev().nth(room as usize);
            from_end.map(|(at, _)| at)
        }
    }

    #[test]
    fn right_to_left_titles_break_in_reading_order_and_fit_the_room() {
        let split = |title: &str, room| split_title(title, room, &BreaksFromTheLeftEdge);
        let word = "\u{5db}\u{5ea}\u{5d9}\u{5d1}\u{5d4}";
        let title = [word; 6].join(" ");
        let (lines, is_clipped) = split(&title, 12.0);
        assert_eq!(
            lines,
            [format!("{word} {word}"), format!("{word} {word}\u{2026}")]
        );
        assert!(is_clipped);
        let long_word = "\u{645}\u{627}\u{647}\u{648}".repeat(5);
        for title in [
            title.as_str(),
            &long_word,
            &format!("{word} 2026 notes {word} v2 {word} {word}"),
            &format!("Meeting with {word} about {word}?"),
        ] {
            for room in 4..40_u16 {
                let (lines, _) = split(title, f32::from(room));
                assert!(lines.len() <= 2);
                assert!(title.starts_with(lines[0].trim_end_matches('\u{2026}')));
                for line in &lines {
                    assert!(line.chars().count() <= usize::from(room), "{line:?}");
                }
            }
        }
    }

    #[test]
    fn a_cut_title_never_splits_a_grapheme() {
        let family = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
        let (cut, is_clipped) = cut_title(&family.repeat(12), 13.0, &Monospace);
        assert!(is_clipped);
        assert_eq!(cut, format!("{}\u{2026}", family.repeat(2)));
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
