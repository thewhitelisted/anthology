use std::ops::Range;
use std::time::{Duration, Instant};

use anthology_app::{emphasis_delimiters, emphasis_word_at};
use anthology_parse::parse;
use anthology_text::{Loaded, PositionError, Selection, SelectionKind, TextBuffer};

fn loaded(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn word(text: &str, at: usize) -> Option<Range<usize>> {
    match emphasis_word_at(&loaded(text), &parse(text), at) {
        Ok(range) => Some(range),
        Err(PositionError::NotGraphemeBoundary { .. } | PositionError::NotCharBoundary { .. }) => {
            None
        }
        Err(other) => panic!("{text:?} at {at}: {other:?}"),
    }
}

fn check(text: &str, cases: &[(usize, Option<Range<usize>>)]) {
    for (at, want) in cases {
        assert_eq!(word(text, *at), *want, "{text:?} at {at}");
    }
}

type Cases<'a> = &'a [(usize, Option<Range<usize>>)];

#[test]
fn the_pinned_lean_scenarios_hold() {
    let scenarios: &[(&str, Cases)] = &[
        (
            "_italic_",
            &[
                (1, Some(1..7)),
                (3, Some(1..7)),
                (6, Some(1..7)),
                (0, Some(0..1)),
                (7, Some(7..8)),
                (8, Some(7..8)),
            ],
        ),
        (
            "__bold__",
            &[
                (2, Some(2..6)),
                (5, Some(2..6)),
                (0, Some(0..2)),
                (1, Some(0..2)),
                (6, Some(6..8)),
            ],
        ),
        (
            "___both___",
            &[
                (3, Some(3..7)),
                (6, Some(3..7)),
                (1, Some(0..3)),
                (9, Some(7..10)),
            ],
        ),
        (
            "_two words_",
            &[
                (1, Some(1..4)),
                (3, Some(1..4)),
                (4, Some(4..5)),
                (5, Some(5..10)),
                (9, Some(5..10)),
                (10, Some(10..11)),
            ],
        ),
        (
            "snake_case",
            &[(0, Some(0..10)), (5, Some(0..10)), (10, Some(0..10))],
        ),
        ("foo_bar_baz", &[(4, Some(0..11)), (7, Some(0..11))]),
        (
            "_snake_case_",
            &[
                (1, Some(1..11)),
                (6, Some(1..11)),
                (10, Some(1..11)),
                (11, Some(11..12)),
            ],
        ),
        ("__init__", &[(3, Some(2..6))]),
        ("_italic_.", &[(7, Some(7..9)), (8, Some(7..9))]),
        (
            "(_x_)",
            &[(2, Some(2..3)), (1, Some(0..2)), (3, Some(3..5))],
        ),
        ("[_x_](u)", &[(2, Some(2..3)), (3, Some(3..6))]),
        ("# _h_", &[(3, Some(3..4)), (2, Some(2..3))]),
        ("> _q_", &[(3, Some(3..4))]),
        ("- [ ] _t_", &[(7, Some(7..8))]),
        ("a\n_b_", &[(3, Some(3..4)), (0, Some(0..1))]),
        (
            "_two\nwords_",
            &[(1, Some(1..4)), (5, Some(5..10)), (10, Some(10..11))],
        ),
        ("`_x_`", &[(2, Some(1..4))]),
        ("_foo", &[(1, Some(0..4))]),
        ("*italic*", &[(1, Some(1..7)), (7, Some(7..8))]),
        ("*_x_*", &[(2, Some(2..3)), (0, Some(0..2))]),
        (
            "_a_ snake_case",
            &[
                (1, Some(1..2)),
                (0, Some(0..1)),
                (2, Some(2..3)),
                (4, Some(4..14)),
                (9, Some(4..14)),
            ],
        ),
        (
            "`__init__`",
            &[(1, Some(1..9)), (3, Some(1..9)), (0, Some(0..1))],
        ),
        (
            "_\u{e9}_",
            &[
                (1, Some(1..3)),
                (0, Some(0..1)),
                (3, Some(3..4)),
                (4, Some(3..4)),
                (2, None),
            ],
        ),
        (
            "_\u{1f642}_",
            &[(1, Some(1..5)), (0, Some(0..1)), (5, Some(5..6)), (3, None)],
        ),
        ("\u{e9}_x_", &[(0, Some(0..5)), (2, Some(0..5)), (1, None)]),
        (
            "\u{e9} _xy_",
            &[
                (4, Some(4..6)),
                (5, Some(4..6)),
                (3, Some(3..4)),
                (6, Some(6..7)),
                (0, Some(0..2)),
            ],
        ),
        (
            "_e\u{301}_",
            &[
                (1, Some(1..4)),
                (0, Some(0..1)),
                (4, Some(4..5)),
                (2, None),
                (3, None),
            ],
        ),
        (
            "_\u{301}x_",
            &[
                (0, Some(0..3)),
                (3, Some(3..4)),
                (4, Some(4..5)),
                (1, None),
                (2, None),
            ],
        ),
        ("a\n", &[(2, Some(2..2))]),
    ];
    for (text, cases) in scenarios {
        check(text, cases);
    }
}

#[test]
fn an_underscore_carrying_a_combining_accent_is_a_delimiter_cluster_of_its_own() {
    let text = "_\u{301}x_";
    assert_eq!(emphasis_delimiters(&parse(text)), vec![0..1, 4..5]);
    let buffer = loaded(text);
    assert!(!buffer.is_grapheme_boundary(1));
    check(
        text,
        &[(0, Some(0..3)), (3, Some(3..4)), (1, None), (2, None)],
    );
}

#[test]
fn emphasis_continued_under_a_quote_marker_selects_each_word_without_the_markers() {
    let text = "> _two\n> words_";
    assert_eq!(emphasis_delimiters(&parse(text)), vec![2..3, 14..15]);
    check(
        text,
        &[
            (2, Some(2..3)),
            (3, Some(3..6)),
            (5, Some(3..6)),
            (9, Some(9..14)),
            (13, Some(9..14)),
            (14, Some(14..15)),
            (8, Some(8..9)),
        ],
    );
}

#[test]
fn emphasis_continued_in_a_list_item_selects_each_word_without_the_markers() {
    let text = "- **two\n  words** end";
    assert_eq!(emphasis_delimiters(&parse(text)), vec![2..4, 15..17]);
    check(
        text,
        &[
            (2, Some(2..4)),
            (4, Some(4..7)),
            (10, Some(10..15)),
            (14, Some(10..15)),
            (15, Some(15..17)),
            (18, Some(18..21)),
            (8, Some(8..10)),
        ],
    );
}

#[test]
fn nested_emphasis_masks_the_delimiters_of_every_level() {
    check(
        "*a _b_ c*",
        &[
            (0, Some(0..1)),
            (1, Some(1..2)),
            (3, Some(3..4)),
            (4, Some(4..5)),
        ],
    );
    check(
        "**_x_** and",
        &[(0, Some(0..3)), (3, Some(3..4)), (4, Some(4..7))],
    );
}

#[test]
fn dragging_across_emphasis_words_spans_whole_words_without_the_outer_delimiters() {
    let span = |text: &str, from: usize, to: usize| {
        let origin = word(text, from).expect("boundary");
        let target = word(text, to).expect("boundary");
        Selection::spanning_units(origin, target)
    };
    let exclusive = |anchor, head| Selection {
        anchor,
        head,
        kind: SelectionKind::Exclusive,
    };
    assert_eq!(span("_two words_", 1, 6), exclusive(1, 10));
    assert_eq!(span("_two words_", 6, 2), exclusive(10, 1));
    assert_eq!(span("_two\nwords_", 2, 7), exclusive(1, 10));
    assert_eq!(span("_snake_case_", 3, 3), exclusive(1, 11));
}

#[test]
#[ignore = "a timing check on a 1 MB line; run with --ignored"]
fn a_double_click_on_a_one_megabyte_emphasis_line_takes_well_under_ten_seconds() {
    let text = "_ab_ cd ".repeat(1 << 17);
    let buffer = loaded(&text);
    let document = parse(&text);
    let at = text.len() / 2 + 1;
    let started = Instant::now();
    assert_eq!(emphasis_word_at(&buffer, &document, at), Ok(at..at + 2));
    let elapsed = started.elapsed();
    assert!(elapsed < Duration::from_secs(10), "{elapsed:?}");
}
