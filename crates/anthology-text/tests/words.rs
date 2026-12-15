use std::ops::Range;

use anthology_text::{Loaded, PositionError, SelectUnit, Selection, SelectionKind, TextBuffer};
use proptest::prelude::*;
use unicode_properties::{EmojiStatus, UnicodeEmoji};
use unicode_segmentation::UnicodeSegmentation;

fn holding(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn word(text: &str, at: usize) -> &str {
    let range = holding(text).word_at(at).expect("a grapheme boundary");
    &text[range]
}

#[test]
fn letters_digits_and_underscore_form_one_word() {
    assert_eq!(word("foo_bar baz", 2), "foo_bar");
    assert_eq!(word("foo_bar baz", 4), "foo_bar");
    assert_eq!(word("task2 done", 0), "task2");
    assert_eq!(word("task2 done", 4), "task2");
    assert_eq!(word("_x9_", 3), "_x9_");
    assert_eq!(word("2026", 1), "2026");
}

#[test]
fn punctuation_runs_and_whitespace_runs_are_units() {
    assert_eq!(word("foo...bar", 4), "...");
    assert_eq!(word("foo...bar", 3), "...");
    assert_eq!(word("foo...bar", 6), "bar");
    assert_eq!(word("a   b", 2), "   ");
    assert_eq!(word("a   b", 1), "   ");
    assert_eq!(word("a \t b", 2), " \t ");
    assert_eq!(word("x(--)y", 1), "(--)");
    assert_eq!(word("@due(2026-12-05)", 0), "@");
    assert_eq!(word("@due(2026-12-05)", 1), "due");
    assert_eq!(word("@due(2026-12-05)", 4), "(");
    assert_eq!(word("@due(2026-12-05)", 9), "-");
    assert_eq!(word("#tag", 0), "#");
    assert_eq!(word("a, b", 1), ",");
}

#[test]
fn unicode_letters_and_digits_are_word_characters() {
    assert_eq!(word("café au", 0), "café");
    assert_eq!(word("cafe\u{301} au", 3), "cafe\u{301}");
    assert_eq!(
        word("\u{65e5}\u{672c}\u{8a9e} x", 3),
        "\u{65e5}\u{672c}\u{8a9e}"
    );
    assert_eq!(word("Straße.", 0), "Straße");
    assert_eq!(
        word("\u{43f}\u{440}\u{438}\u{432}\u{435}\u{442} x", 4),
        "\u{43f}\u{440}\u{438}\u{432}\u{435}\u{442}"
    );
    assert_eq!(word("x\u{661}\u{662}y z", 1), "x\u{661}\u{662}y");
}

#[test]
fn emoji_runs_are_their_own_unit_and_are_never_split() {
    let thumbs = "\u{1f44d}\u{1f3fd}";
    let family = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
    let flag = "\u{1f1eb}\u{1f1f7}";
    let text = format!("ok{thumbs}{family}!go {flag}");
    let after_ok = 2;
    assert_eq!(word(&text, after_ok), format!("{thumbs}{family}"));
    assert_eq!(
        word(&text, after_ok + thumbs.len()),
        format!("{thumbs}{family}")
    );
    let bang = after_ok + thumbs.len() + family.len();
    assert_eq!(word(&text, bang), "!");
    assert_eq!(word(&text, 0), "ok");
    let go = text.find("go").expect("go is in the text");
    assert_eq!(word(&text, go), "go");
    let flag_at = text.find(flag).expect("flag is in the text");
    assert_eq!(word(&text, flag_at), flag);
}

#[test]
fn keycaps_and_presentation_selectors_make_emoji_and_text_style_stays_punctuation() {
    let one = "1\u{fe0f}\u{20e3}";
    let hash = "#\u{fe0f}\u{20e3}";
    assert_eq!(word(&format!("a{one}b"), 1), one);
    assert_eq!(word(&format!("a{one}b"), 0), "a");
    assert_eq!(word(&format!("{one}{hash}x"), 0), format!("{one}{hash}"));
    assert_eq!(word("12x", 0), "12x");
    let red_heart = "\u{2764}\u{fe0f}";
    assert_eq!(word(&format!("{red_heart}..."), 0), red_heart);
    assert_eq!(word("\u{2764}...", 0), "\u{2764}...");
    assert_eq!(word("\u{a9}!", 0), "\u{a9}!");
    assert_eq!(word("\u{a9}\u{fe0f}!", 0), "\u{a9}\u{fe0f}");
    let pointing = "\u{261d}\u{1f3fd}";
    assert_eq!(
        word(&format!("{pointing}\u{1f600}."), 0),
        format!("{pointing}\u{1f600}")
    );
    assert_eq!(word("\u{1f600}\u{fe0e}.", 0), "\u{1f600}\u{fe0e}.");
    let pirate = "\u{1f3f4}\u{200d}\u{2620}\u{fe0f}";
    assert_eq!(word(&format!("x {pirate} y"), 2), pirate);
}

#[test]
fn line_start_line_end_and_empty_lines() {
    let text = "alpha beta\n\ngamma";
    assert_eq!(word(text, 0), "alpha");
    assert_eq!(word(text, 10), "beta");
    assert_eq!(holding(text).word_at(11), Ok(11..11));
    assert_eq!(word(text, 12), "gamma");
    assert_eq!(word(text, text.len()), "gamma");
    assert_eq!(holding("").word_at(0), Ok(0..0));
    assert_eq!(holding("\n").word_at(1), Ok(1..1));
    assert_eq!(word("end.\r\nnext", 4), ".");
    assert_eq!(word("tail  ", 6), "  ");
}

#[test]
fn a_word_never_crosses_a_line_break() {
    assert_eq!(word("foo\nbar", 0), "foo");
    assert_eq!(word("foo\nbar", 4), "bar");
    assert_eq!(word("a  \n  b", 1), "  ");
    assert_eq!(word("a  \n  b", 4), "  ");
    assert_eq!(word("x\r\n\r\ny", 0), "x");
}

#[test]
fn offsets_off_a_grapheme_boundary_are_refused() {
    let text = holding("e\u{301}x");
    assert_eq!(
        text.word_at(1),
        Err(PositionError::NotGraphemeBoundary { offset: 1 })
    );
    assert_eq!(
        holding("é").word_at(1),
        Err(PositionError::NotCharBoundary { offset: 1 })
    );
    assert_eq!(
        holding("ab").word_at(3),
        Err(PositionError::OffsetOutOfBounds { offset: 3, len: 2 })
    );
    assert_eq!(
        holding("ab").unit_at(3, SelectUnit::Line),
        Err(PositionError::OffsetOutOfBounds { offset: 3, len: 2 })
    );
}

#[test]
fn a_line_unit_is_the_whole_logical_line_with_its_break() {
    let text = holding("one two\r\nthree\n\nlast");
    assert_eq!(text.unit_at(4, SelectUnit::Line), Ok(0..9));
    assert_eq!(text.unit_at(7, SelectUnit::Line), Ok(0..9));
    assert_eq!(text.unit_at(9, SelectUnit::Line), Ok(9..15));
    assert_eq!(text.unit_at(15, SelectUnit::Line), Ok(15..16));
    assert_eq!(text.unit_at(20, SelectUnit::Line), Ok(16..20));
    assert_eq!(text.unit_at(4, SelectUnit::Word), Ok(4..7));
    assert_eq!(text.unit_at(3, SelectUnit::Word), Ok(3..4));
}

#[test]
fn spanning_units_keeps_the_origin_and_grows_toward_the_target() {
    let at = |anchor, head| Selection {
        anchor,
        head,
        kind: SelectionKind::Exclusive,
    };
    assert_eq!(Selection::spanning_units(4..7, 4..7), at(4, 7));
    assert_eq!(Selection::spanning_units(4..7, 9..12), at(4, 12));
    assert_eq!(Selection::spanning_units(4..7, 7..8), at(4, 8));
    assert_eq!(Selection::spanning_units(4..7, 0..3), at(7, 0));
    assert_eq!(Selection::spanning_units(4..7, 3..4), at(7, 3));
    assert_eq!(Selection::spanning_units(4..7, 5..6), at(4, 7));
    assert_eq!(Selection::spanning_units(4..4, 4..4), at(4, 4));
    assert_eq!(Selection::spanning_units(4..4, 1..2), at(4, 1));
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Class {
    Word,
    Space,
    Emoji,
    Other,
}

fn class(cluster: &str) -> Class {
    let c = cluster.chars().next().expect("a cluster is never empty");
    let later: Vec<char> = cluster.chars().skip(1).collect();
    let default_emoji = matches!(
        c.emoji_status(),
        EmojiStatus::EmojiPresentation
            | EmojiStatus::EmojiPresentationAndModifierBase
            | EmojiStatus::EmojiPresentationAndEmojiComponent
            | EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
    );
    let skin_tone = |m: &char| ('\u{1f3fb}'..='\u{1f3ff}').contains(m);
    let asks_emoji = later
        .iter()
        .any(|m| *m == '\u{fe0f}' || *m == '\u{20e3}' || skin_tone(m));
    if c.is_emoji_char() && !later.contains(&'\u{fe0e}') && (default_emoji || asks_emoji) {
        Class::Emoji
    } else if c.is_alphabetic() || c.is_numeric() || c == '_' {
        Class::Word
    } else if c.is_whitespace() {
        Class::Space
    } else {
        Class::Other
    }
}

fn line_content(text: &str, at: usize) -> Range<usize> {
    let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
    let end = text[start..].find('\n').map_or(text.len(), |i| start + i);
    let end = if text[start..end].ends_with('\r') && end < text.len() {
        end - 1
    } else {
        end
    };
    start..end
}

fn reference_word(text: &str, at: usize) -> Range<usize> {
    reference_word_with(text, at, &[])
}

fn reference_word_with(text: &str, at: usize, delimiters: &[Range<usize>]) -> Range<usize> {
    let class = |cluster: &Range<usize>| {
        if delimiters.iter().any(|d| d.contains(&cluster.start)) {
            Class::Other
        } else {
            class(&text[cluster.clone()])
        }
    };
    let line = line_content(text, at);
    let clusters: Vec<Range<usize>> = text[line.clone()]
        .grapheme_indices(true)
        .map(|(i, g)| line.start + i..line.start + i + g.len())
        .collect();
    let Some(hit) = clusters.iter().position(|c| c.start == at).or_else(|| {
        (at == line.end)
            .then(|| clusters.len().checked_sub(1))
            .flatten()
    }) else {
        return at..at;
    };
    let wanted = class(&clusters[hit]);
    let mut first = hit;
    while first > 0 && class(&clusters[first - 1]) == wanted {
        first -= 1;
    }
    let mut last = hit;
    while last + 1 < clusters.len() && class(&clusters[last + 1]) == wanted {
        last += 1;
    }
    clusters[first].start..clusters[last].end
}

fn boundaries(text: &str) -> Vec<usize> {
    text.grapheme_indices(true)
        .map(|(i, _)| i)
        .chain([text.len()])
        .collect()
}

fn check_all_offsets(text: &str) {
    let buffer = holding(text);
    for at in boundaries(text) {
        let got = buffer.word_at(at).expect("every boundary is accepted");
        assert_eq!(got, reference_word(text, at), "{text:?} at {at}");
        let line = line_content(text, at);
        assert!(
            line.start <= got.start && got.end <= line.end,
            "{text:?} at {at}"
        );
        assert!(
            got.contains(&at) || got.end == at || got.is_empty(),
            "{text:?} at {at}"
        );
    }
}

const PIECES: &[&str] = &[
    "a",
    "_",
    "7",
    " ",
    ".",
    "\n",
    "e\u{301}",
    "\u{1f44d}\u{1f3fd}",
    "1\u{fe0f}\u{20e3}",
    "\r\n",
];

#[test]
fn every_offset_of_every_short_text_matches_the_reference() {
    let mut texts = vec![String::new()];
    let mut frontier = vec![String::new()];
    for _ in 0..5 {
        frontier = frontier
            .iter()
            .flat_map(|prefix| PIECES.iter().map(move |piece| format!("{prefix}{piece}")))
            .collect();
        texts.extend(frontier.iter().cloned());
    }
    for text in &texts {
        check_all_offsets(text);
    }
}

fn piece() -> impl Strategy<Value = &'static str> {
    prop::sample::select(vec![
        "a",
        "Z",
        "_",
        "0",
        "\u{661}",
        "\u{65e5}",
        "é",
        "e\u{301}",
        " ",
        "\t",
        "\u{a0}",
        ".",
        "-",
        "(",
        ")",
        "@",
        "#",
        "!",
        "\u{1f44d}\u{1f3fd}",
        "\u{1f1eb}\u{1f1f7}",
        "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}",
        "1\u{fe0f}\u{20e3}",
        "#\u{fe0f}\u{20e3}",
        "\u{2764}\u{fe0f}",
        "\u{2764}",
        "\u{a9}",
        "\u{1f600}\u{fe0e}",
        "\u{261d}\u{1f3fd}",
        "\u{1f600}",
        "\n",
        "\r\n",
        "\r",
    ])
}

fn delimited(text: &str, at: usize, delimiters: &[Range<usize>]) -> Range<usize> {
    holding(text)
        .word_at_with_delimiters(at, delimiters)
        .expect("a grapheme boundary")
}

#[test]
fn a_delimiter_cluster_is_its_own_punctuation_run() {
    assert_eq!(delimited("_italic_", 3, &[0..1, 7..8]), 1..7);
    assert_eq!(delimited("_italic_", 0, &[0..1, 7..8]), 0..1);
    assert_eq!(delimited("_italic_.", 8, &[0..1, 7..8]), 7..9);
    assert_eq!(delimited("_italic_", 3, &[]), 0..8);
    assert_eq!(delimited("a\n_b_", 4, &[3..4, 5..6]), 4..5);
}

#[test]
fn only_the_byte_a_cluster_starts_at_decides_whether_it_is_a_delimiter() {
    let text = "_\u{301}x_";
    assert_eq!(delimited(text, 0, &[1..3, 4..5]), 0..4);
    assert_eq!(delimited(text, 0, &[0..1, 4..5]), 0..3);
    assert_eq!(delimited(text, 3, &[0..1, 4..5]), 3..4);
    assert_eq!(delimited(text, 0, &[2..4, 4..5]), 0..3);
    assert_eq!(delimited(text, 3, &[2..4, 4..5]), 3..5);
    assert_eq!(
        holding(text).word_at_with_delimiters(1, &[0..1, 4..5]),
        Err(PositionError::NotGraphemeBoundary { offset: 1 })
    );
}

fn delimiter() -> impl Strategy<Value = Range<usize>> {
    (0usize..40, 0usize..4).prop_map(|(start, len)| start..start + len)
}

proptest! {
    #![proptest_config(test_knobs::cases(512))]

    #[test]
    fn random_texts_match_the_reference(pieces in prop::collection::vec(piece(), 0..24)) {
        check_all_offsets(&pieces.concat());
    }

    #[test]
    fn random_delimiters_match_the_reference(
        pieces in prop::collection::vec(piece(), 0..16),
        delimiters in prop::collection::vec(delimiter(), 0..6),
    ) {
        let text = pieces.concat();
        let buffer = holding(&text);
        for at in boundaries(&text) {
            prop_assert_eq!(
                buffer.word_at_with_delimiters(at, &delimiters),
                Ok(reference_word_with(&text, at, &delimiters)),
                "{:?} at {}", text, at
            );
        }
    }
}
