use std::collections::BTreeSet;

use anthology_text::{Edit, Loaded, PositionError, TextBuffer, UNICODE_VERSION, graphemes};
use proptest::prelude::*;
use unicode_segmentation::UnicodeSegmentation;

const BREAK_TEST: &str = include_str!("data/GraphemeBreakTest-18.0.0.txt");
const BOM: &[u8] = b"\xEF\xBB\xBF";

const PIECES: &[&str] = &[
    "a",
    "é",
    "e\u{301}",
    "\u{301}",
    "\r",
    "\n",
    "\r\n",
    "\u{feff}",
    "\u{0}",
    "\u{7}",
    "\u{1f1eb}",
    "\u{1f1f7}",
    "\u{1f469}",
    "\u{200d}",
    "\u{1f4bb}",
    "\u{1f3fd}",
    "\u{fe0f}",
    "\u{2764}",
    "\u{1100}",
    "\u{1161}",
    "\u{11a8}",
    "\u{d55c}",
    "\u{600}",
    "\u{903}",
    "\u{915}",
    "\u{94d}",
    "\u{937}",
    "\u{200c}",
    "\u{65e5}",
    " ",
];

struct Case {
    text: String,
    boundaries: BTreeSet<usize>,
}

fn break_test_cases() -> Vec<Case> {
    BREAK_TEST
        .lines()
        .filter_map(|line| line.split('#').next())
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(|line| {
            let mut text = String::new();
            let mut boundaries = BTreeSet::new();
            for token in line.split_whitespace() {
                match token {
                    "÷" => {
                        boundaries.insert(text.len());
                    }
                    "×" => {}
                    hex => {
                        let code = u32::from_str_radix(hex, 16).expect("a hex code point");
                        text.push(char::from_u32(code).expect("a scalar value"));
                    }
                }
            }
            Case { text, boundaries }
        })
        .collect()
}

fn editable(bytes: Vec<u8>) -> TextBuffer {
    match TextBuffer::load(bytes) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn holding(text: &str) -> TextBuffer {
    editable([BOM, text.as_bytes()].concat())
}

fn reference_boundaries(text: &str) -> BTreeSet<usize> {
    text.grapheme_indices(true)
        .map(|(at, _)| at)
        .chain([text.len()])
        .collect()
}

fn check_against(buffer: &TextBuffer, text: &str, boundaries: &BTreeSet<usize>) {
    let clusters: Vec<(usize, &str)> = graphemes(text).collect();
    let starts: BTreeSet<usize> = clusters.iter().map(|(start, _)| *start).collect();
    let mut expected = boundaries.clone();
    expected.remove(&text.len());
    assert_eq!(starts, expected, "starts of the graphemes of {text:?}");
    let joined: String = clusters.iter().map(|(_, cluster)| *cluster).collect();
    assert_eq!(joined, text);
    assert_eq!(buffer.text(), text);
    for offset in 0..=text.len() + 1 {
        let expected = boundaries.contains(&offset);
        assert_eq!(
            buffer.is_grapheme_boundary(offset),
            expected,
            "offset {offset} of {text:?}"
        );
        if !text.is_char_boundary(offset) {
            continue;
        }
        let next = boundaries.range(offset + 1..).next().copied();
        let prev = boundaries.range(..offset).next_back().copied();
        assert_eq!(
            buffer.next_grapheme_boundary(offset),
            Ok(next),
            "next from {offset} of {text:?}"
        );
        assert_eq!(
            buffer.prev_grapheme_boundary(offset),
            Ok(prev),
            "prev from {offset} of {text:?}"
        );
        if expected {
            assert_eq!(
                buffer.grapheme_after(offset),
                Ok(offset..next.unwrap_or(offset)),
                "grapheme after {offset} of {text:?}"
            );
        } else {
            assert_eq!(
                buffer.grapheme_after(offset),
                Err(PositionError::NotGraphemeBoundary { offset })
            );
        }
    }
}

#[test]
fn the_vendored_test_file_is_for_the_unicode_version_the_segmenter_implements() {
    assert_eq!(UNICODE_VERSION, (18, 0, 0));
    assert_eq!(
        BREAK_TEST.lines().next(),
        Some("# GraphemeBreakTest-18.0.0.txt")
    );
}

#[test]
fn every_case_of_the_unicode_grapheme_break_test_holds() {
    let cases = break_test_cases();
    assert_eq!(cases.len(), 853);
    assert!(BREAK_TEST.contains("# Lines: 853\n"));
    for case in &cases {
        check_against(&holding(&case.text), &case.text, &case.boundaries);
    }
}

#[test]
fn every_case_of_the_unicode_grapheme_break_test_holds_across_rope_chunks() {
    let filler = "x".repeat(997);
    for (index, case) in break_test_cases().iter().enumerate() {
        let lead = format!("{}\n", &filler[..index % filler.len()]);
        let text = format!("{lead}{}\u{7}{filler}", case.text);
        let mut boundaries = reference_boundaries(&text);
        let inside = lead.len()..lead.len() + case.text.len();
        boundaries.retain(|at| !inside.contains(at));
        boundaries.extend(case.boundaries.iter().map(|at| at + lead.len()));
        check_against(&holding(&text), &text, &boundaries);
    }
}

#[test]
fn out_of_bounds_and_mid_char_offsets_are_rejected() {
    let buffer = holding("é\r\n");
    assert!(!buffer.is_grapheme_boundary(1));
    assert!(!buffer.is_grapheme_boundary(3));
    assert!(!buffer.is_grapheme_boundary(5));
    assert!(buffer.is_grapheme_boundary(2));
    assert!(buffer.is_grapheme_boundary(4));
    assert_eq!(
        buffer.next_grapheme_boundary(1),
        Err(PositionError::NotCharBoundary { offset: 1 })
    );
    assert_eq!(
        buffer.prev_grapheme_boundary(5),
        Err(PositionError::OffsetOutOfBounds { offset: 5, len: 4 })
    );
    assert_eq!(buffer.next_grapheme_boundary(3), Ok(Some(4)));
    assert_eq!(buffer.prev_grapheme_boundary(3), Ok(Some(2)));
    assert_eq!(
        buffer.grapheme_column(3),
        Err(PositionError::NotGraphemeBoundary { offset: 3 })
    );
    assert_eq!(
        buffer.grapheme_column(9),
        Err(PositionError::OffsetOutOfBounds { offset: 9, len: 4 })
    );
    assert_eq!(
        buffer.grapheme_after(1),
        Err(PositionError::NotCharBoundary { offset: 1 })
    );
    assert_eq!(
        buffer.offset_at_grapheme_column(2, 0),
        Err(PositionError::LineOutOfBounds {
            line: 2,
            line_count: 2
        })
    );
}

#[test]
fn an_empty_text_has_one_boundary_and_no_graphemes() {
    let buffer = holding("");
    assert!(buffer.is_grapheme_boundary(0));
    assert_eq!(buffer.next_grapheme_boundary(0), Ok(None));
    assert_eq!(buffer.prev_grapheme_boundary(0), Ok(None));
    assert_eq!(buffer.grapheme_after(0), Ok(0..0));
    assert_eq!(buffer.grapheme_column(0), Ok(0));
    assert_eq!(buffer.offset_at_grapheme_column(0, 3), Ok(0));
}

#[test]
fn columns_count_graphemes_from_the_line_start_and_stop_before_the_line_break() {
    let buffer = holding("ab\r\ne\u{301}\u{65e5}x\n");
    assert_eq!(buffer.grapheme_column(4), Ok(0));
    assert_eq!(buffer.grapheme_column(7), Ok(1));
    assert_eq!(buffer.grapheme_column(10), Ok(2));
    assert_eq!(buffer.grapheme_column(11), Ok(3));
    assert_eq!(buffer.grapheme_column(2), Ok(2));
    assert_eq!(buffer.offset_at_grapheme_column(1, 1), Ok(7));
    assert_eq!(buffer.offset_at_grapheme_column(1, 3), Ok(11));
    assert_eq!(buffer.offset_at_grapheme_column(1, 4), Ok(11));
    assert_eq!(buffer.offset_at_grapheme_column(0, 9), Ok(2));
    assert_eq!(buffer.offset_at_grapheme_column(2, 1), Ok(12));
}

fn cluster_text(max_pieces: usize) -> impl Strategy<Value = String> {
    prop_oneof![
        4 => prop::collection::vec(prop::sample::select(PIECES), 0..=max_pieces)
            .prop_map(|pieces| pieces.concat()),
        1 => any::<String>(),
        1 => (prop::sample::select(&["\u{1f1eb}", "\u{1f469}\u{200d}", "\u{915}\u{94d}", "\u{301}"][..]), 200usize..700)
            .prop_map(|(piece, count)| format!("a{}", piece.repeat(count))),
    ]
}

fn check_laws(buffer: &TextBuffer, text: &str) -> Result<(), TestCaseError> {
    let boundaries = reference_boundaries(text);
    for offset in 0..=text.len() + 1 {
        prop_assert_eq!(
            buffer.is_grapheme_boundary(offset),
            boundaries.contains(&offset)
        );
        if !text.is_char_boundary(offset) {
            continue;
        }
        let next = buffer
            .next_grapheme_boundary(offset)
            .expect("a char boundary");
        let prev = buffer
            .prev_grapheme_boundary(offset)
            .expect("a char boundary");
        prop_assert_eq!(next, boundaries.range(offset + 1..).next().copied());
        prop_assert_eq!(prev, boundaries.range(..offset).next_back().copied());
        for found in [next, prev].into_iter().flatten() {
            prop_assert!(text.is_char_boundary(found));
            prop_assert!(!(text[..found].ends_with('\r') && text[found..].starts_with('\n')));
        }
        if boundaries.contains(&offset) {
            if let Some(next) = next {
                prop_assert_eq!(
                    buffer.prev_grapheme_boundary(next).expect("a boundary"),
                    Some(offset)
                );
            }
            if let Some(prev) = prev {
                prop_assert_eq!(
                    buffer.next_grapheme_boundary(prev).expect("a boundary"),
                    Some(offset)
                );
            }
        }
    }
    Ok(())
}

fn reference_column(text: &str, offset: usize) -> usize {
    let line_start = text[..offset].rfind('\n').map_or(0, |at| at + 1);
    text[line_start..offset].graphemes(true).count()
}

proptest! {
    #![proptest_config(test_knobs::cases(256))]

    #[test]
    fn boundaries_match_the_segmenter_on_the_whole_string(text in cluster_text(64)) {
        check_laws(&holding(&text), &text)?;
    }

    #[test]
    fn boundaries_match_the_segmenter_in_texts_spanning_many_rope_chunks(
        text in cluster_text(3000),
        insert_at in any::<prop::sample::Index>(),
        inserted in cluster_text(40),
    ) {
        let mut buffer = holding(&text);
        let mut text = text;
        let at = (0..=text.len()).filter(|&at| text.is_char_boundary(at)).collect::<Vec<_>>();
        let at = at[insert_at.index(at.len())];
        if buffer.apply(&[Edit::new(at..at, inserted.clone())]).is_ok() {
            text.insert_str(at, &inserted);
        }
        check_laws(&buffer, &text)?;
    }

    #[test]
    fn a_byte_order_mark_does_not_move_any_boundary(text in cluster_text(32)) {
        let with = holding(&text);
        if !text.starts_with('\u{feff}') {
            let without = editable(text.clone().into_bytes());
            for offset in 0..=text.len() + 1 {
                prop_assert_eq!(with.is_grapheme_boundary(offset), without.is_grapheme_boundary(offset));
            }
        }
        prop_assert_eq!(with.bom_len(), 3);
        check_laws(&with, &text)?;
    }

    #[test]
    fn columns_match_a_grapheme_count_from_the_line_start(text in cluster_text(48)) {
        let buffer = holding(&text);
        for offset in reference_boundaries(&text) {
            let column = reference_column(&text, offset);
            prop_assert_eq!(buffer.grapheme_column(offset), Ok(column));
            let (line, _) = buffer.line_column(offset).unwrap();
            let content_end = buffer.line_content_range(line).unwrap().end;
            if offset <= content_end {
                prop_assert_eq!(buffer.offset_at_grapheme_column(line, column), Ok(offset));
            }
        }
        for line in 0..buffer.line_count() {
            let content = buffer.line_content_range(line).unwrap();
            let count = text[content.clone()].graphemes(true).count();
            prop_assert_eq!(buffer.offset_at_grapheme_column(line, count + 1), Ok(content.end));
            prop_assert_eq!(buffer.offset_at_grapheme_column(line, 0), Ok(content.start));
        }
    }
}
