use std::collections::BTreeSet;
use std::ops::Range;

use anthology_text::{Loaded, PositionError, Selection, SelectionKind, TextBuffer, VisualKind};
use proptest::prelude::*;
use unicode_segmentation::UnicodeSegmentation;

#[path = "../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

const PIECES: &[&str] = &[
    "a",
    "b",
    "é",
    "e\u{301}",
    "\u{65e5}",
    "\r\n",
    "\n",
    "\r",
    "\u{1f1eb}\u{1f1f7}",
    " ",
];

const KINDS: &[SelectionKind] = &[
    SelectionKind::Exclusive,
    SelectionKind::Visual(VisualKind::Char),
    SelectionKind::Visual(VisualKind::Line),
    SelectionKind::Visual(VisualKind::Block { to_line_end: false }),
    SelectionKind::Visual(VisualKind::Block { to_line_end: true }),
];

fn one(range: Range<usize>) -> Vec<Range<usize>> {
    vec![range]
}

fn holding(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn boundaries(text: &str) -> BTreeSet<usize> {
    text.grapheme_indices(true)
        .map(|(at, _)| at)
        .chain([text.len()])
        .collect()
}

fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(at, _)| at + 1))
        .collect()
}

fn line_of(text: &str, offset: usize) -> usize {
    line_starts(text)
        .iter()
        .rposition(|&start| start <= offset)
        .expect("the first line starts at 0")
}

fn line_bounds(text: &str, line: usize) -> (usize, usize, usize) {
    let starts = line_starts(text);
    let start = starts[line];
    let end = starts.get(line + 1).copied().unwrap_or(text.len());
    let slice = &text[start..end];
    let content = slice
        .strip_suffix("\r\n")
        .or_else(|| slice.strip_suffix('\n'))
        .unwrap_or(slice);
    (start, start + content.len(), end)
}

fn clusters(text: &str, range: Range<usize>) -> Vec<Range<usize>> {
    text[range.clone()]
        .grapheme_indices(true)
        .map(|(at, cluster)| range.start + at..range.start + at + cluster.len())
        .collect()
}

fn column(text: &str, offset: usize) -> usize {
    let (start, _, _) = line_bounds(text, line_of(text, offset));
    text[start..offset].graphemes(true).count()
}

fn reference(text: &str, anchor: usize, head: usize, kind: SelectionKind) -> Vec<Range<usize>> {
    let (low, high) = (anchor.min(head), anchor.max(head));
    let single = match kind {
        SelectionKind::Exclusive => low..high,
        SelectionKind::Visual(VisualKind::Char) => {
            low..boundaries(text)
                .range(high + 1..)
                .next()
                .copied()
                .unwrap_or(high)
        }
        SelectionKind::Visual(VisualKind::Line) => {
            line_bounds(text, line_of(text, low)).0..line_bounds(text, line_of(text, high)).2
        }
        SelectionKind::Visual(VisualKind::Block { to_line_end }) => {
            let left = column(text, anchor).min(column(text, head));
            let right = column(text, anchor).max(column(text, head));
            return (line_of(text, low)..=line_of(text, high))
                .filter_map(|line| {
                    let (start, content_end, _) = line_bounds(text, line);
                    let chosen: Vec<Range<usize>> = clusters(text, start..content_end)
                        .into_iter()
                        .enumerate()
                        .filter(|(index, _)| *index >= left && (to_line_end || *index <= right))
                        .map(|(_, cluster)| cluster)
                        .collect();
                    Some(chosen.first()?.start..chosen.last()?.end)
                })
                .collect();
        }
    };
    vec![single]
}

fn check_laws(
    text: &str,
    selection: Selection,
    ranges: &[Range<usize>],
) -> Result<(), TestCaseError> {
    let cuts = boundaries(text);
    for pair in ranges.windows(2) {
        prop_assert!(pair[0].end < pair[1].start, "{:?}", ranges);
    }
    for range in ranges {
        prop_assert!(range.start <= range.end);
        prop_assert!(
            cuts.contains(&range.start) && cuts.contains(&range.end),
            "{:?}",
            range
        );
    }
    let (low, high) = (
        selection.anchor.min(selection.head),
        selection.anchor.max(selection.head),
    );
    match selection.kind {
        SelectionKind::Exclusive => prop_assert_eq!(ranges, &one(low..high)[..]),
        SelectionKind::Visual(VisualKind::Char) => {
            prop_assert_eq!(ranges.len(), 1);
            prop_assert_eq!(ranges[0].start, low);
            prop_assert!(ranges[0].end > high || high == text.len());
        }
        SelectionKind::Visual(VisualKind::Line) => {
            prop_assert_eq!(ranges.len(), 1);
            let range = &ranges[0];
            prop_assert!(range.start == 0 || text[..range.start].ends_with('\n'));
            prop_assert!(range.end == text.len() || text[..range.end].ends_with('\n'));
            prop_assert!(range.start <= low && high <= range.end);
        }
        SelectionKind::Visual(VisualKind::Block { .. }) => {
            for range in ranges {
                prop_assert!(range.start < range.end);
                prop_assert!(!text[range.clone()].contains('\n'));
            }
        }
    }
    Ok(())
}

fn check_all_pairs(text: &str) -> Result<(), TestCaseError> {
    let buffer = holding(text);
    let cuts = boundaries(text);
    for &anchor in &cuts {
        for &head in &cuts {
            for &kind in KINDS {
                let selection = Selection { anchor, head, kind };
                let ranges = selection
                    .ranges(&buffer)
                    .expect("ends on grapheme boundaries");
                prop_assert_eq!(
                    &ranges,
                    &reference(text, anchor, head, kind),
                    "{:?} in {:?}",
                    selection,
                    text
                );
                check_laws(text, selection, &ranges)?;
            }
        }
    }
    Ok(())
}

#[test]
fn examples() {
    let text = "ab\r\ncd\u{65e5}e\u{301}\n\nxyz";
    let buffer = holding(text);
    let ranges = |anchor, head, kind| Selection { anchor, head, kind }.ranges(&buffer).unwrap();
    let block = |to_line_end| SelectionKind::Visual(VisualKind::Block { to_line_end });
    assert_eq!(Selection::caret(1).ranges(&buffer), Ok(one(1..1)));
    assert_eq!(ranges(4, 0, SelectionKind::Exclusive), one(0..4));
    assert_eq!(
        ranges(1, 1, SelectionKind::Visual(VisualKind::Char)),
        one(1..2)
    );
    assert_eq!(
        ranges(2, 0, SelectionKind::Visual(VisualKind::Char)),
        one(0..4)
    );
    assert_eq!(
        ranges(6, 9, SelectionKind::Visual(VisualKind::Char)),
        one(6..12)
    );
    assert_eq!(
        ranges(15, 15, SelectionKind::Visual(VisualKind::Char)),
        one(15..16)
    );
    assert_eq!(
        ranges(17, 17, SelectionKind::Visual(VisualKind::Char)),
        one(17..17)
    );
    assert_eq!(
        ranges(5, 5, SelectionKind::Visual(VisualKind::Line)),
        one(4..13)
    );
    assert_eq!(
        ranges(15, 0, SelectionKind::Visual(VisualKind::Line)),
        one(0..17)
    );
    assert_eq!(
        ranges(13, 12, SelectionKind::Visual(VisualKind::Line)),
        one(4..14)
    );
    assert_eq!(ranges(1, 15, block(false)), [1..2, 5..6, 15..16]);
    assert_eq!(ranges(15, 1, block(false)), [1..2, 5..6, 15..16]);
    assert_eq!(ranges(0, 9, block(false)), [0..2, 4..12]);
    assert_eq!(ranges(6, 16, block(false)), [6..9, 16..17]);
    assert_eq!(ranges(5, 15, block(true)), [5..12, 15..17]);
    assert_eq!(ranges(2, 2, block(false)), Vec::<Range<usize>>::new());
}

#[test]
fn an_empty_buffer_selects_nothing_in_every_kind() {
    let buffer = holding("");
    for &kind in KINDS {
        let ranges = Selection {
            anchor: 0,
            head: 0,
            kind,
        }
        .ranges(&buffer)
        .unwrap();
        let expected: Vec<Range<usize>> = match kind {
            SelectionKind::Visual(VisualKind::Block { .. }) => vec![],
            _ => one(0..0),
        };
        assert_eq!(ranges, expected, "{kind:?}");
    }
}

#[test]
fn ends_that_are_not_grapheme_boundaries_are_rejected() {
    let buffer = holding("e\u{301}\r\n\u{65e5}");
    for &kind in KINDS {
        let at = |anchor, head| Selection { anchor, head, kind }.ranges(&buffer);
        assert_eq!(
            at(1, 0),
            Err(PositionError::NotGraphemeBoundary { offset: 1 })
        );
        assert_eq!(
            at(0, 4),
            Err(PositionError::NotGraphemeBoundary { offset: 4 })
        );
        assert_eq!(at(0, 6), Err(PositionError::NotCharBoundary { offset: 6 }));
        assert_eq!(
            at(9, 0),
            Err(PositionError::OffsetOutOfBounds { offset: 9, len: 8 })
        );
        assert!(at(3, 5).is_ok());
    }
}

#[test]
fn small_texts_match_the_reference_for_every_pair_of_ends() {
    for text in [
        "",
        "a",
        "\n",
        "\r\n",
        "ab\ncd",
        "a\r\n\r\nb",
        "e\u{301}x\n\u{65e5}",
        "\n\n",
    ] {
        check_all_pairs(text).unwrap();
    }
}

proptest! {
    #![proptest_config(fixed_seed::cases(256))]

    #[test]
    fn ranges_match_the_reference_for_every_pair_of_ends(
        pieces in prop::collection::vec(prop::sample::select(PIECES), 0..12),
    ) {
        check_all_pairs(&pieces.concat())?;
    }
}
