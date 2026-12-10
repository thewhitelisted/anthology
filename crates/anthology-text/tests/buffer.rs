use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};

use anthology_text::{
    AppliedEdit, Edit, InvalidUtf8, LineEnding, Loaded, PositionError, RangeError,
    ReplaceRangesError, TextBuffer, TransactionError, strip_bom,
};

const BOM: &[u8] = b"\xEF\xBB\xBF";

struct ValidInput {
    name: &'static str,
    bytes: Vec<u8>,
    line_ending: LineEnding,
    line_count: usize,
}

struct InvalidInput {
    name: &'static str,
    bytes: &'static [u8],
    first_invalid_byte: usize,
}

fn valid_input_space() -> Vec<ValidInput> {
    let long_line = format!("{}👍{}", "a".repeat(200_000), "é".repeat(50_000));
    vec![
        ValidInput {
            name: "empty",
            bytes: b"".to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 1,
        },
        ValidInput {
            name: "ascii",
            bytes: b"hello\nworld\n".to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 3,
        },
        ValidInput {
            name: "multibyte, emoji, zwj and combining marks",
            bytes: "héllo\n👩‍👩‍👧 e\u{301}\n日本語".as_bytes().to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 3,
        },
        ValidInput {
            name: "crlf",
            bytes: b"a\r\nb\r\n".to_vec(),
            line_ending: LineEnding::CrLf,
            line_count: 3,
        },
        ValidInput {
            name: "mixed, crlf first",
            bytes: b"a\r\nb\nc\r\nd".to_vec(),
            line_ending: LineEnding::CrLf,
            line_count: 4,
        },
        ValidInput {
            name: "mixed, lf first",
            bytes: b"a\nb\r\nc".to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 3,
        },
        ValidInput {
            name: "lone cr is not a line break",
            bytes: b"a\rb\r".to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 1,
        },
        ValidInput {
            name: "lone cr then crlf",
            bytes: b"a\r\rb\r\n".to_vec(),
            line_ending: LineEnding::CrLf,
            line_count: 2,
        },
        ValidInput {
            name: "bom with crlf",
            bytes: [BOM, b"x\r\ny"].concat(),
            line_ending: LineEnding::CrLf,
            line_count: 2,
        },
        ValidInput {
            name: "bom only",
            bytes: BOM.to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 1,
        },
        ValidInput {
            name: "no trailing newline",
            bytes: b"one\ntwo".to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 2,
        },
        ValidInput {
            name: "very long line",
            bytes: long_line.into_bytes(),
            line_ending: LineEnding::Lf,
            line_count: 1,
        },
        ValidInput {
            name: "nul and control bytes",
            bytes: b"\0\x01\t\x7f".to_vec(),
            line_ending: LineEnding::Lf,
            line_count: 1,
        },
    ]
}

fn invalid_input_space() -> Vec<InvalidInput> {
    vec![
        InvalidInput {
            name: "invalid at start",
            bytes: b"\xFFabc",
            first_invalid_byte: 0,
        },
        InvalidInput {
            name: "invalid in middle",
            bytes: b"ab\xC3(cd",
            first_invalid_byte: 2,
        },
        InvalidInput {
            name: "truncated sequence at end",
            bytes: b"abc\xE2\x82",
            first_invalid_byte: 3,
        },
        InvalidInput {
            name: "lone continuation byte",
            bytes: b"ok\x80",
            first_invalid_byte: 2,
        },
        InvalidInput {
            name: "overlong two-byte slash",
            bytes: b"\xC0\xAF",
            first_invalid_byte: 0,
        },
        InvalidInput {
            name: "overlong three-byte slash",
            bytes: b"a\xE0\x80\xAF",
            first_invalid_byte: 1,
        },
        InvalidInput {
            name: "overlong four-byte",
            bytes: b"\xF0\x80\x80\xAF",
            first_invalid_byte: 0,
        },
        InvalidInput {
            name: "high surrogate",
            bytes: b"x\xED\xA0\x80",
            first_invalid_byte: 1,
        },
        InvalidInput {
            name: "low surrogate",
            bytes: b"xy\xED\xBF\xBF",
            first_invalid_byte: 2,
        },
        InvalidInput {
            name: "above U+10FFFF",
            bytes: b"\xF4\x90\x80\x80",
            first_invalid_byte: 0,
        },
        InvalidInput {
            name: "invalid after bom",
            bytes: b"\xEF\xBB\xBF\xFF",
            first_invalid_byte: 3,
        },
        InvalidInput {
            name: "truncated bom",
            bytes: b"\xEF\xBB",
            first_invalid_byte: 0,
        },
        InvalidInput {
            name: "latin-1 text",
            bytes: b"caf\xE9\n",
            first_invalid_byte: 3,
        },
    ]
}

fn editable(bytes: &[u8]) -> TextBuffer {
    match TextBuffer::load(bytes.to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("expected editable, got {:?}", read_only.error()),
    }
}

#[test]
fn every_valid_input_loads_editable_and_round_trips_byte_exact() {
    for input in valid_input_space() {
        let buffer = editable(&input.bytes);
        assert_eq!(buffer.to_bytes(), input.bytes, "{}", input.name);
        assert_eq!(buffer.line_ending(), input.line_ending, "{}", input.name);
        assert_eq!(buffer.line_count(), input.line_count, "{}", input.name);
        assert_eq!(
            buffer.bom_len() > 0,
            input.bytes.starts_with(BOM),
            "{}",
            input.name
        );
        assert!(!buffer.can_undo() && !buffer.can_redo(), "{}", input.name);
    }
}

#[test]
fn every_invalid_input_loads_read_only_with_first_invalid_offset() {
    for input in invalid_input_space() {
        match TextBuffer::load(input.bytes.to_vec()) {
            Loaded::ReadOnly(read_only) => {
                assert_eq!(
                    read_only.error(),
                    InvalidUtf8 {
                        file_offset: input.first_invalid_byte
                    },
                    "{}",
                    input.name
                );
                assert_eq!(read_only.bytes(), input.bytes, "{}", input.name);
            }
            Loaded::Editable(_) => panic!("{} loaded as editable", input.name),
        }
    }
}

#[test]
fn bom_is_excluded_from_text_and_survives_deleting_everything() {
    let mut buffer = editable(&[BOM, b"abc"].concat());
    assert_eq!(buffer.text(), "abc");
    assert_eq!(buffer.len_bytes(), 3);
    assert!(!buffer.is_empty());
    buffer.apply(&[Edit::new(0..3, "")]).unwrap();
    assert!(buffer.is_empty());
    assert_eq!(buffer.to_bytes(), BOM);
}

#[test]
fn insert_newline_uses_the_detected_style() {
    let mut crlf = editable(b"a\r\nb\nc");
    crlf.insert_newline(1).unwrap();
    assert_eq!(crlf.to_bytes(), b"a\r\n\r\nb\nc");

    let mut lf = editable(b"a\nb\r\nc");
    lf.insert_newline(6).unwrap();
    assert_eq!(lf.to_bytes(), b"a\nb\r\nc\n");

    let mut none = editable(b"abc");
    none.insert_newline(0).unwrap();
    assert_eq!(none.to_bytes(), b"\nabc");
}

#[test]
fn insert_newline_rejects_bad_positions() {
    let mut buffer = editable("é".as_bytes());
    assert_eq!(
        buffer.insert_newline(1),
        Err(TransactionError::InvalidEdit {
            index: 0,
            reason: RangeError::NotCharBoundary { offset: 1 }
        })
    );
    assert_eq!(
        buffer.insert_newline(3),
        Err(TransactionError::InvalidEdit {
            index: 0,
            reason: RangeError::OutOfBounds { offset: 3, len: 2 }
        })
    );
    assert_eq!(buffer.text(), "é");
    assert!(!buffer.can_undo());
}

#[test]
fn edits_apply_in_order_against_the_text_left_by_the_previous_edit() {
    let mut buffer = editable(b"xyz");
    let applied = buffer
        .apply(&[
            Edit::new(0..0, "ab"),
            Edit::new(1..3, "Q"),
            Edit::new(4..4, "!"),
        ])
        .unwrap();
    assert_eq!(buffer.text(), "aQyz!");
    assert_eq!(
        applied,
        vec![
            AppliedEdit {
                replaced: 0..0,
                inserted: 0..2
            },
            AppliedEdit {
                replaced: 1..3,
                inserted: 1..2
            },
            AppliedEdit {
                replaced: 4..4,
                inserted: 4..5
            },
        ]
    );
}

#[test]
fn each_range_error_is_reported_with_the_failing_edit_index() {
    let mut buffer = editable("aé".as_bytes());
    let cases = [
        (
            Edit::new(Range { start: 2, end: 1 }, ""),
            RangeError::Reversed { start: 2, end: 1 },
        ),
        (
            Edit::new(0..4, ""),
            RangeError::OutOfBounds { offset: 4, len: 3 },
        ),
        (
            Edit::new(9..9, ""),
            RangeError::OutOfBounds { offset: 9, len: 3 },
        ),
        (
            Edit::new(2..3, ""),
            RangeError::NotCharBoundary { offset: 2 },
        ),
        (
            Edit::new(0..2, ""),
            RangeError::NotCharBoundary { offset: 2 },
        ),
    ];
    for (bad, reason) in cases {
        let result = buffer.apply(&[Edit::new(0..1, "z"), bad.clone()]);
        assert_eq!(
            result,
            Err(TransactionError::InvalidEdit { index: 1, reason }),
            "{bad:?}"
        );
        assert_eq!(buffer.text(), "aé");
        assert!(!buffer.can_undo());
    }
}

#[test]
fn transaction_error_exposes_its_reason_as_source() {
    let error = TransactionError::InvalidEdit {
        index: 0,
        reason: RangeError::NotCharBoundary { offset: 1 },
    };
    let source = std::error::Error::source(&error).map(ToString::to_string);
    assert_eq!(
        source.as_deref(),
        Some("offset 1 is not on a char boundary")
    );
}

#[test]
fn failed_transaction_leaves_redo_stack_intact() {
    let mut buffer = editable(b"ab");
    buffer.apply(&[Edit::new(2..2, "c")]).unwrap();
    buffer.undo().unwrap();
    assert!(
        buffer
            .apply(&[Edit::new(0..0, "x"), Edit::new(99..99, "")])
            .is_err()
    );
    assert!(buffer.can_redo());
    buffer.redo().unwrap();
    assert_eq!(buffer.text(), "abc");
}

#[test]
fn undo_and_redo_on_empty_stacks_return_none_and_change_nothing() {
    let mut buffer = editable(b"ab");
    assert_eq!(buffer.undo(), None);
    assert_eq!(buffer.redo(), None);
    assert_eq!(buffer.to_bytes(), b"ab");
}

#[test]
fn undo_reverts_last_transaction_and_redo_reapplies_it() {
    let mut buffer = editable(b"hello");
    buffer
        .apply(&[Edit::new(0..1, "J"), Edit::new(5..5, "!")])
        .unwrap();
    buffer.apply(&[Edit::new(0..0, ">")]).unwrap();
    assert_eq!(buffer.text(), ">Jello!");

    let undone = buffer.undo().unwrap();
    assert_eq!(
        undone,
        vec![AppliedEdit {
            replaced: 0..1,
            inserted: 0..0
        }]
    );
    assert_eq!(buffer.text(), "Jello!");

    let undone = buffer.undo().unwrap();
    assert_eq!(
        undone,
        vec![
            AppliedEdit {
                replaced: 5..6,
                inserted: 5..5
            },
            AppliedEdit {
                replaced: 0..1,
                inserted: 0..1
            },
        ]
    );
    assert_eq!(buffer.text(), "hello");
    assert!(!buffer.can_undo());

    let redone = buffer.redo().unwrap();
    assert_eq!(
        redone,
        vec![
            AppliedEdit {
                replaced: 0..1,
                inserted: 0..1
            },
            AppliedEdit {
                replaced: 5..5,
                inserted: 5..6
            },
        ]
    );
    assert_eq!(buffer.text(), "Jello!");
    buffer.redo().unwrap();
    assert_eq!(buffer.text(), ">Jello!");
    assert!(!buffer.can_redo());
}

#[test]
fn new_transaction_clears_redo() {
    let mut buffer = editable(b"a");
    buffer.apply(&[Edit::new(1..1, "b")]).unwrap();
    buffer.undo().unwrap();
    buffer.apply(&[Edit::new(1..1, "c")]).unwrap();
    assert!(!buffer.can_redo());
    assert_eq!(buffer.redo(), None);
    assert_eq!(buffer.text(), "ac");
}

#[test]
fn empty_transaction_is_not_recorded_and_keeps_redo() {
    let mut buffer = editable(b"a");
    buffer.apply(&[Edit::new(1..1, "b")]).unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.apply(&[]), Ok(vec![]));
    assert!(buffer.can_redo());
    assert!(!buffer.can_undo());
}

#[test]
fn group_merges_transactions_into_one_undo_unit() {
    let mut buffer = editable(b"ab\ncd");
    let value = buffer.group(|group| {
        group.apply(&[Edit::new(0..0, "1")]).unwrap();
        group.insert_newline(group.len_bytes()).unwrap();
        group.apply(&[Edit::new(0..1, "2")]).unwrap();
        group.text()
    });
    assert_eq!(value, "2ab\ncd\n");
    assert_eq!(buffer.text(), "2ab\ncd\n");
    let undone = buffer.undo().unwrap();
    assert_eq!(undone.len(), 3);
    assert_eq!(buffer.text(), "ab\ncd");
    assert!(!buffer.can_undo());
    buffer.redo().unwrap();
    assert_eq!(buffer.text(), "2ab\ncd\n");
}

#[test]
fn group_keeps_successful_transactions_when_one_fails() {
    let mut buffer = editable(b"ab");
    buffer.group(|group| {
        group.apply(&[Edit::new(0..0, "x")]).unwrap();
        assert!(
            group
                .apply(&[
                    Edit::new(0..0, "y"),
                    Edit::new(Range { start: 1, end: 0 }, "")
                ])
                .is_err()
        );
    });
    assert_eq!(buffer.text(), "xab");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
    assert!(!buffer.can_undo());
}

#[test]
fn empty_group_records_nothing_and_keeps_redo() {
    let mut buffer = editable(b"a");
    buffer.apply(&[Edit::new(0..0, "b")]).unwrap();
    buffer.undo().unwrap();
    buffer.group(|group| {
        assert!(group.apply(&[Edit::new(5..5, "")]).is_err());
    });
    assert!(!buffer.can_undo());
    assert!(buffer.can_redo());
}

#[test]
fn group_new_unit_clears_redo() {
    let mut buffer = editable(b"a");
    buffer.apply(&[Edit::new(0..0, "b")]).unwrap();
    buffer.undo().unwrap();
    buffer.group(|group| {
        group.apply(&[Edit::new(0..0, "c")]).unwrap();
    });
    assert!(!buffer.can_redo());
}

#[test]
fn group_records_its_edits_even_when_the_closure_panics() {
    let mut buffer = editable(b"a");
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        buffer.group(|group| {
            group.apply(&[Edit::new(1..1, "b")]).unwrap();
            panic!("caller failure");
        })
    }));
    assert!(outcome.is_err());
    assert_eq!(buffer.text(), "ab");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
}

#[test]
fn reload_replaces_only_the_changed_middle() {
    let mut buffer = editable(b"line one\nline two\nline three\n");
    let applied = buffer.reload(b"line one\nline 2\nline three\n").unwrap();
    assert_eq!(
        applied,
        vec![AppliedEdit {
            replaced: 14..17,
            inserted: 14..15
        }]
    );
    assert_eq!(buffer.to_bytes(), b"line one\nline 2\nline three\n");
}

#[test]
fn reload_trims_to_char_boundaries() {
    let cases: [(&str, &str, AppliedEdit); 4] = [
        (
            "aé",
            "aè",
            AppliedEdit {
                replaced: 1..3,
                inserted: 1..3,
            },
        ),
        (
            "é",
            "©",
            AppliedEdit {
                replaced: 0..2,
                inserted: 0..2,
            },
        ),
        (
            "aaa",
            "aa",
            AppliedEdit {
                replaced: 2..3,
                inserted: 2..2,
            },
        ),
        (
            "éé",
            "é",
            AppliedEdit {
                replaced: 2..4,
                inserted: 2..2,
            },
        ),
    ];
    for (old, new, expected) in cases {
        let mut buffer = editable(old.as_bytes());
        assert_eq!(
            buffer.reload(new.as_bytes()),
            Ok(vec![expected]),
            "{old} -> {new}"
        );
        assert_eq!(buffer.text(), new);
    }
}

#[test]
fn reload_is_undoable_and_clears_redo_like_any_edit() {
    let mut buffer = editable(b"a");
    buffer.apply(&[Edit::new(1..1, "b")]).unwrap();
    buffer.undo().unwrap();
    buffer.reload(b"xyz").unwrap();
    assert!(!buffer.can_redo());
    buffer.undo().unwrap();
    assert_eq!(buffer.to_bytes(), b"a");
    buffer.redo().unwrap();
    assert_eq!(buffer.to_bytes(), b"xyz");
}

#[test]
fn reload_with_identical_bytes_records_nothing() {
    let mut buffer = editable(b"same");
    buffer.apply(&[Edit::new(0..0, "x")]).unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.reload(b"same"), Ok(vec![]));
    assert!(!buffer.can_undo());
    assert!(buffer.can_redo());
}

#[test]
fn reload_rejects_invalid_utf8_and_leaves_buffer_unchanged() {
    let mut buffer = editable(b"keep");
    buffer.apply(&[Edit::new(4..4, "!")]).unwrap();
    buffer.undo().unwrap();
    assert_eq!(
        buffer.reload(b"ke\xFFep"),
        Err(InvalidUtf8 { file_offset: 2 })
    );
    assert_eq!(
        buffer.reload(b"\xEF\xBB\xBF\xC0\xAF"),
        Err(InvalidUtf8 { file_offset: 3 })
    );
    assert_eq!(buffer.to_bytes(), b"keep");
    assert!(!buffer.can_undo());
    assert!(buffer.can_redo());
}

#[test]
fn reload_adopts_new_bom_and_line_ending_and_undo_restores_them() {
    let mut buffer = editable(b"a\nb");
    buffer.reload(&[BOM, b"a\r\nb"].concat()).unwrap();
    assert_eq!(buffer.bom_len(), 3);
    assert_eq!(buffer.line_ending(), LineEnding::CrLf);
    buffer.insert_newline(0).unwrap();
    assert_eq!(buffer.to_bytes(), [BOM, b"\r\na\r\nb"].concat());
    buffer.undo().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.bom_len(), 0);
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    assert_eq!(buffer.to_bytes(), b"a\nb");
    buffer.redo().unwrap();
    assert_eq!(buffer.bom_len(), 3);
    assert_eq!(buffer.line_ending(), LineEnding::CrLf);
}

#[test]
fn reload_that_only_adds_a_bom_is_an_undoable_unit() {
    let mut buffer = editable(b"text");
    assert_eq!(buffer.reload(&[BOM, b"text"].concat()), Ok(vec![]));
    assert_eq!(buffer.bom_len(), 3);
    assert!(buffer.can_undo());
    assert_eq!(buffer.undo(), Some(vec![]));
    assert_eq!(buffer.to_bytes(), b"text");
}

#[test]
fn reload_inside_a_group_joins_the_unit() {
    let mut buffer = editable(b"a");
    buffer.group(|group| {
        group.apply(&[Edit::new(1..1, "b")]).unwrap();
        group.reload(b"xyz\r\n").unwrap();
    });
    assert_eq!(buffer.line_ending(), LineEnding::CrLf);
    buffer.undo().unwrap();
    assert_eq!(buffer.to_bytes(), b"a");
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    assert!(!buffer.can_undo());
}

#[test]
fn line_ranges_split_on_lf_with_crlf_as_one_terminator() {
    let buffer = editable(b"ab\r\nc\rd\n\r\nlast\r");
    assert_eq!(buffer.line_count(), 4);
    let expected = [(0..4, 0..2), (4..8, 4..7), (8..10, 8..8), (10..15, 10..15)];
    for (line, (full, content)) in expected.into_iter().enumerate() {
        assert_eq!(buffer.line_range(line), Ok(full), "line {line}");
        assert_eq!(buffer.line_content_range(line), Ok(content), "line {line}");
    }
    let out_of_bounds = Err(PositionError::LineOutOfBounds {
        line: 4,
        line_count: 4,
    });
    assert_eq!(buffer.line_range(4), out_of_bounds);
    assert_eq!(buffer.line_content_range(4), out_of_bounds);
}

#[test]
fn trailing_newline_creates_an_empty_last_line() {
    let buffer = editable(b"a\n");
    assert_eq!(buffer.line_count(), 2);
    assert_eq!(buffer.line_range(1), Ok(2..2));
    assert_eq!(buffer.line_column(2), Ok((1, 0)));
    assert_eq!(buffer.offset(1, 0), Ok(2));
}

#[test]
fn line_column_and_offset_convert_both_ways() {
    let buffer = editable("aé\r\n👍x".as_bytes());
    let pairs = [
        (0, (0, 0)),
        (1, (0, 1)),
        (3, (0, 3)),
        (5, (1, 0)),
        (9, (1, 4)),
        (10, (1, 5)),
    ];
    for (offset, (line, column)) in pairs {
        assert_eq!(buffer.line_column(offset), Ok((line, column)), "{offset}");
        assert_eq!(buffer.offset(line, column), Ok(offset), "{offset}");
    }
}

#[test]
fn position_errors_are_typed() {
    let buffer = editable("aé\nb".as_bytes());
    assert_eq!(
        buffer.line_column(6),
        Err(PositionError::OffsetOutOfBounds { offset: 6, len: 5 })
    );
    assert_eq!(
        buffer.line_column(2),
        Err(PositionError::NotCharBoundary { offset: 2 })
    );
    assert_eq!(
        buffer.offset(0, 2),
        Err(PositionError::NotCharBoundary { offset: 2 })
    );
    assert_eq!(
        buffer.offset(0, 4),
        Err(PositionError::ColumnOutOfBounds {
            line: 0,
            column: 4,
            max: 3
        })
    );
    assert_eq!(buffer.offset(0, 3), Ok(3));
    assert_eq!(
        buffer.offset(1, 2),
        Err(PositionError::ColumnOutOfBounds {
            line: 1,
            column: 2,
            max: 1
        })
    );
    assert_eq!(
        buffer.offset(2, 0),
        Err(PositionError::LineOutOfBounds {
            line: 2,
            line_count: 2
        })
    );
}

#[test]
fn char_boundary_check_covers_bounds_and_multibyte() {
    let buffer = editable("a👍".as_bytes());
    let boundaries: Vec<bool> = (0..7)
        .map(|offset| buffer.is_char_boundary(offset))
        .collect();
    assert_eq!(boundaries, [true, true, false, false, false, true, false]);
}

#[test]
fn slice_returns_text_and_typed_errors() {
    let buffer = editable("aéb".as_bytes());
    assert_eq!(buffer.slice(1..3), Ok("é".to_owned()));
    assert_eq!(buffer.slice(4..4), Ok(String::new()));
    assert_eq!(
        buffer.slice(Range { start: 2, end: 1 }),
        Err(RangeError::Reversed { start: 2, end: 1 })
    );
    assert_eq!(
        buffer.slice(0..5),
        Err(RangeError::OutOfBounds { offset: 5, len: 4 })
    );
    assert_eq!(
        buffer.slice(0..2),
        Err(RangeError::NotCharBoundary { offset: 2 })
    );
}

#[test]
fn line_ending_strings() {
    assert_eq!(LineEnding::Lf.as_str(), "\n");
    assert_eq!(LineEnding::CrLf.as_str(), "\r\n");
}

#[test]
fn strip_bom_removes_exactly_one_leading_bom() {
    assert_eq!(strip_bom(b""), (0, &b""[..]));
    assert_eq!(strip_bom(b"abc"), (0, &b"abc"[..]));
    assert_eq!(strip_bom(BOM), (3, &b""[..]));
    assert_eq!(strip_bom(b"\xEF\xBB\xBFabc"), (3, &b"abc"[..]));
    assert_eq!(strip_bom(b"\xEF\xBB\xBF\xEF\xBB\xBF"), (3, BOM));
    assert_eq!(strip_bom(b"\xEF\xBBabc"), (0, &b"\xEF\xBBabc"[..]));
    assert_eq!(strip_bom(b"a\xEF\xBB\xBF"), (0, &b"a\xEF\xBB\xBF"[..]));
}

#[test]
fn bom_len_matches_strip_bom_for_editable_and_read_only_files() {
    let files: [&[u8]; 4] = [b"abc", b"\xEF\xBB\xBFabc", b"\xFF", b"\xEF\xBB\xBF\xFF"];
    for file in files {
        let expected = strip_bom(file).0;
        let actual = match TextBuffer::load(file.to_vec()) {
            Loaded::Editable(buffer) => buffer.bom_len(),
            Loaded::ReadOnly(read_only) => read_only.bom_len(),
        };
        assert_eq!(actual, expected, "{file:?}");
    }
}

#[test]
fn invalid_utf8_offset_is_a_file_offset_including_the_bom() {
    let file = b"\xEF\xBB\xBFab\xFF";
    match TextBuffer::load(file.to_vec()) {
        Loaded::ReadOnly(read_only) => {
            assert_eq!(read_only.error(), InvalidUtf8 { file_offset: 5 });
            assert_eq!(read_only.bom_len(), 3);
            assert_eq!(read_only.bytes()[read_only.error().file_offset], 0xFF);
        }
        Loaded::Editable(_) => panic!("loaded invalid UTF-8 as editable"),
    }
    let mut buffer = editable(b"x");
    assert_eq!(buffer.reload(file), Err(InvalidUtf8 { file_offset: 5 }));
}

#[test]
fn text_offsets_exclude_the_bom() {
    let buffer = editable(b"\xEF\xBB\xBFab\ncd");
    assert_eq!(buffer.bom_len(), 3);
    assert_eq!(buffer.line_range(1), Ok(3..5));
    assert_eq!(buffer.line_column(3), Ok((1, 0)));
    assert_eq!(buffer.slice(0..2), Ok("ab".to_owned()));
}

#[test]
fn files_without_a_line_break_report_lf() {
    for file in [&b""[..], b"single line", b"\xEF\xBB\xBF", b"cr only\r"] {
        assert_eq!(editable(file).line_ending(), LineEnding::Lf, "{file:?}");
    }
}

#[test]
fn loading_any_file_leaves_the_buffer_clean() {
    for input in valid_input_space() {
        let buffer = editable(&input.bytes);
        assert!(!buffer.is_dirty(), "{}", input.name);
        assert_eq!(buffer.revision(), 0, "{}", input.name);
    }
}

#[test]
fn ropey_line_semantics_only_break_on_lf() {
    let non_breaks = ["\r", "\u{2028}", "\u{2029}", "\u{85}", "\u{b}", "\u{c}"];
    for separator in non_breaks {
        let text = format!("a{separator}b{separator}");
        let buffer = editable(text.as_bytes());
        assert_eq!(buffer.line_count(), 1, "{separator:?}");
        assert_eq!(buffer.line_range(0), Ok(0..text.len()), "{separator:?}");
    }
}

#[test]
fn positions_never_fall_between_cr_and_lf() {
    let buffer = editable(b"ab\r\ncd");
    assert_eq!(
        buffer.offset(0, 3),
        Err(PositionError::ColumnOutOfBounds {
            line: 0,
            column: 3,
            max: 2
        })
    );
    assert_eq!(buffer.offset(0, 2), Ok(2));
    assert_eq!(
        buffer.line_column(3),
        Err(PositionError::InsideLineBreak { offset: 3 })
    );
    assert_eq!(buffer.line_column(2), Ok((0, 2)));
    assert_eq!(buffer.line_column(4), Ok((1, 0)));
    let lone_cr = editable(b"a\rb");
    assert_eq!(lone_cr.line_column(2), Ok((0, 2)));
    assert_eq!(lone_cr.offset(0, 2), Ok(2));
}

#[test]
fn reload_of_own_bytes_records_nothing_even_after_line_ending_drift() {
    let mut buffer = editable(b"");
    buffer.apply(&[Edit::new(0..0, "a\r\nb")]).unwrap();
    buffer.apply(&[Edit::new(4..4, "c")]).unwrap();
    buffer.undo().unwrap();
    assert!(buffer.can_redo());
    let revision = buffer.revision();
    let own_bytes = buffer.to_bytes();
    assert_eq!(buffer.reload(&own_bytes), Ok(vec![]));
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    assert!(buffer.can_redo());
    assert_eq!(buffer.revision(), revision);
    buffer.undo().unwrap();
    assert_eq!(buffer.to_bytes(), b"");
}

type Attempt = (&'static str, fn(&mut TextBuffer));

#[test]
fn leading_bom_char_without_a_bom_is_rejected_without_side_effects() {
    let mut buffer = editable(b"x\xEF\xBB\xBFy");
    buffer.apply(&[Edit::new(5..5, "1")]).unwrap();
    buffer.mark_saved();
    buffer.apply(&[Edit::new(6..6, "2")]).unwrap();
    buffer.undo().unwrap();
    buffer.apply(&[Edit::new(6..6, "3")]).unwrap();
    buffer.apply(&[Edit::new(7..7, "4")]).unwrap();
    buffer.undo().unwrap();
    let before = (
        buffer.to_bytes(),
        buffer.revision(),
        buffer.is_dirty(),
        buffer.can_undo(),
        buffer.can_redo(),
    );
    assert_eq!(before.0, "x\u{feff}y13".as_bytes());
    assert!(before.2 && before.3 && before.4);

    let attempts: [Attempt; 5] = [
        ("insert at start", |b| {
            assert_eq!(
                b.apply(&[Edit::new(0..0, "\u{feff}")]),
                Err(TransactionError::LeadingBomChar)
            )
        }),
        ("delete what precedes it", |b| {
            assert_eq!(
                b.apply(&[Edit::new(0..1, "")]),
                Err(TransactionError::LeadingBomChar)
            )
        }),
        ("valid edits followed by the exposing one", |b| {
            assert_eq!(
                b.apply(&[Edit::new(6..6, "z"), Edit::new(0..1, "")]),
                Err(TransactionError::LeadingBomChar)
            )
        }),
        ("replace_ranges", |b| {
            assert_eq!(
                b.replace_ranges(&[Edit::new(0..1, ""), Edit::new(5..6, "")]),
                Err(ReplaceRangesError::Invalid(
                    TransactionError::LeadingBomChar
                ))
            )
        }),
        ("inside a group", |b| {
            b.group(|group| {
                assert_eq!(
                    group.apply(&[Edit::new(0..1, "")]),
                    Err(TransactionError::LeadingBomChar)
                )
            })
        }),
    ];
    for (name, attempt) in attempts {
        attempt(&mut buffer);
        let after = (
            buffer.to_bytes(),
            buffer.revision(),
            buffer.is_dirty(),
            buffer.can_undo(),
            buffer.can_redo(),
        );
        assert_eq!(after, before, "{name}");
    }
    buffer.redo().unwrap();
    assert_eq!(buffer.text(), "x\u{feff}y134");
}

#[test]
fn transactions_may_expose_a_bom_char_in_between_edits() {
    let mut buffer = editable(b"x");
    buffer
        .apply(&[Edit::new(0..0, "\u{feff}"), Edit::new(0..0, "a")])
        .unwrap();
    assert_eq!(buffer.text(), "a\u{feff}x");
    buffer
        .apply(&[Edit::new(0..1, ""), Edit::new(0..3, "")])
        .unwrap();
    assert_eq!(buffer.text(), "x");
    buffer
        .replace_ranges(&[Edit::new(0..0, "b"), Edit::new(0..0, "\u{feff}")])
        .unwrap();
    assert_eq!(buffer.text(), "b\u{feff}x");
    buffer.insert_newline(0).unwrap();
    assert_eq!(buffer.text(), "\nb\u{feff}x");
}

#[test]
fn group_checks_each_transaction_separately() {
    let mut buffer = editable(b"y");
    buffer.group(|group| {
        group.apply(&[Edit::new(0..0, "a\u{feff}")]).unwrap();
        assert_eq!(
            group.apply(&[Edit::new(0..1, "")]),
            Err(TransactionError::LeadingBomChar)
        );
        group.apply(&[Edit::new(0..1, "b")]).unwrap();
    });
    assert_eq!(buffer.text(), "b\u{feff}y");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "y");
}

#[test]
fn double_bom_file_loads_edits_and_round_trips() {
    let file = b"\xEF\xBB\xBF\xEF\xBB\xBFx\r\n";
    let mut buffer = editable(file);
    assert_eq!(buffer.bom_len(), 3);
    assert_eq!(buffer.text(), "\u{feff}x\r\n");
    assert_eq!(buffer.to_bytes(), file);
    buffer.apply(&[Edit::new(4..4, "y")]).unwrap();
    buffer.apply(&[Edit::new(0..3, "")]).unwrap();
    buffer.apply(&[Edit::new(0..0, "\u{feff}")]).unwrap();
    assert_eq!(buffer.to_bytes(), b"\xEF\xBB\xBF\xEF\xBB\xBFxy\r\n");
    while buffer.undo().is_some() {}
    assert_eq!(buffer.to_bytes(), file);

    let mut plain = editable(b"x");
    plain.reload(file).unwrap();
    assert_eq!(plain.to_bytes(), file);
    assert_eq!(plain.bom_len(), 3);
    plain.undo().unwrap();
    assert_eq!(plain.to_bytes(), b"x");
    plain.redo().unwrap();
    assert_eq!(plain.to_bytes(), file);
    assert_eq!(
        plain.reload(b"\xEF\xBB\xBFz"),
        Ok(vec![AppliedEdit {
            replaced: 0..6,
            inserted: 0..1
        }])
    );
    assert_eq!(plain.to_bytes(), b"\xEF\xBB\xBFz");
}

#[test]
fn reload_that_only_removes_a_bom_is_an_undoable_unit() {
    let mut buffer = editable(b"\xEF\xBB\xBFtext");
    assert_eq!(buffer.reload(b"text"), Ok(vec![]));
    assert_eq!(buffer.bom_len(), 0);
    assert!(buffer.is_dirty());
    buffer.undo().unwrap();
    assert_eq!(buffer.to_bytes(), b"\xEF\xBB\xBFtext");
    assert!(!buffer.is_dirty());
}

#[test]
fn group_whose_steps_cancel_out_records_nothing_and_restores_the_style() {
    let mut buffer = editable(b"t");
    buffer.group(|group| {
        group.reload(b"\xEF\xBB\xBFt").unwrap();
        group.reload(b"t").unwrap();
    });
    assert!(!buffer.can_undo());
    assert_eq!(buffer.to_bytes(), b"t");

    buffer.group(|group| {
        group.reload(b"a\r\nb").unwrap();
        assert_eq!(group.line_ending(), LineEnding::CrLf);
        group.reload(b"t").unwrap();
    });
    assert!(!buffer.can_undo());
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    assert_eq!(buffer.revision(), 0);
}

#[test]
fn group_cancelled_by_a_plain_edit_restores_the_style_the_reload_changed() {
    let mut buffer = editable(b"a\nb");
    buffer.group(|group| {
        group.reload(b"a\r\nb").unwrap();
        assert_eq!(group.line_ending(), LineEnding::CrLf);
        group.apply(&[Edit::new(1..2, "")]).unwrap();
    });
    assert_eq!(buffer.to_bytes(), b"a\nb");
    assert!(!buffer.can_undo());
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
}

#[test]
fn reload_that_toggles_only_the_bom_keeps_a_drifted_line_ending() {
    let mut buffer = editable(b"");
    buffer.apply(&[Edit::new(0..0, "a\r\nb")]).unwrap();
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    buffer.reload(b"\xEF\xBB\xBFa\r\nb").unwrap();
    assert_eq!(buffer.bom_len(), 3);
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    buffer.reload(b"a\r\nb").unwrap();
    assert_eq!(buffer.bom_len(), 0);
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
    buffer.undo().unwrap();
    assert_eq!(buffer.line_ending(), LineEnding::Lf);
}

#[test]
fn no_op_edits_report_what_was_applied_but_record_nothing() {
    let mut buffer = editable(b"abc");
    assert_eq!(
        buffer.apply(&[Edit::new(0..1, "a")]),
        Ok(vec![AppliedEdit {
            replaced: 0..1,
            inserted: 0..1
        }])
    );
    assert_eq!(
        buffer.apply(&[Edit::new(0..0, "x"), Edit::new(0..1, "")]),
        Ok(vec![
            AppliedEdit {
                replaced: 0..0,
                inserted: 0..1
            },
            AppliedEdit {
                replaced: 0..1,
                inserted: 0..0
            },
        ])
    );
    assert!(!buffer.can_undo());
    assert_eq!(buffer.revision(), 0);
}

#[test]
fn group_queries_see_the_current_text() {
    let mut buffer = editable(b"ab");
    buffer.group(|group| {
        group.apply(&[Edit::new(2..2, "\r\ncd")]).unwrap();
        assert_eq!(group.text(), "ab\r\ncd");
        assert_eq!(group.to_bytes(), b"ab\r\ncd");
        assert_eq!(group.len_bytes(), 6);
        assert_eq!(group.line_count(), 2);
        assert_eq!(group.line_column(4), Ok((1, 0)));
    });
}

#[test]
fn insert_newline_rejects_a_position_inside_crlf() {
    let mut buffer = editable(b"a\r\nb");
    assert_eq!(
        buffer.insert_newline(2),
        Err(TransactionError::InsideLineBreak { offset: 2 })
    );
    assert_eq!(buffer.to_bytes(), b"a\r\nb");
    assert!(!buffer.can_undo());
    buffer.insert_newline(1).unwrap();
    buffer.insert_newline(5).unwrap();
    assert_eq!(buffer.to_bytes(), b"a\r\n\r\n\r\nb");
    buffer.apply(&[Edit::new(2..2, "x")]).unwrap();
    assert_eq!(buffer.to_bytes(), b"a\rx\n\r\n\r\nb");
}

#[test]
fn revisions_strictly_increase_and_follow_undo_redo() {
    let mut buffer = editable(b"");
    let mut seen = vec![buffer.revision()];
    for text in ["a", "b", "c"] {
        buffer.apply(&[Edit::new(0..0, text)]).unwrap();
        assert!(buffer.revision() > *seen.last().unwrap());
        seen.push(buffer.revision());
    }
    buffer.undo().unwrap();
    assert_eq!(buffer.revision(), seen[2]);
    buffer.undo().unwrap();
    assert_eq!(buffer.revision(), seen[1]);
    buffer.redo().unwrap();
    assert_eq!(buffer.revision(), seen[2]);
    buffer.apply(&[Edit::new(0..0, "d")]).unwrap();
    assert!(buffer.revision() > seen[3]);
}

#[test]
fn saving_then_undoing_and_editing_is_dirty() {
    let mut buffer = editable(b"");
    for text in ["a", "b", "c"] {
        buffer.apply(&[Edit::new(0..0, text)]).unwrap();
    }
    buffer.mark_saved();
    assert!(!buffer.is_dirty());
    buffer.undo().unwrap();
    assert!(buffer.is_dirty());
    buffer.apply(&[Edit::new(0..0, "x")]).unwrap();
    assert!(buffer.is_dirty());
    buffer.undo().unwrap();
    assert!(buffer.is_dirty());
    assert_eq!(buffer.redo().map(|applied| applied.len()), Some(1));
    assert!(buffer.is_dirty());
}

#[test]
fn undoing_back_to_the_saved_state_is_clean() {
    let mut buffer = editable(b"a");
    buffer.apply(&[Edit::new(1..1, "b")]).unwrap();
    assert!(buffer.is_dirty());
    buffer.undo().unwrap();
    assert!(!buffer.is_dirty());
    buffer.redo().unwrap();
    buffer.mark_saved();
    buffer.undo().unwrap();
    assert!(buffer.is_dirty());
    buffer.redo().unwrap();
    assert!(!buffer.is_dirty());
}

#[test]
fn reload_then_mark_saved_then_undo_redo_cycle() {
    let mut buffer = editable(b"mine");
    buffer.apply(&[Edit::new(4..4, "!")]).unwrap();
    let before_reload = buffer.revision();
    buffer.reload(b"theirs").unwrap();
    buffer.mark_saved();
    assert!(!buffer.is_dirty());
    buffer.undo().unwrap();
    assert_eq!(buffer.revision(), before_reload);
    assert!(buffer.is_dirty());
    buffer.redo().unwrap();
    assert!(!buffer.is_dirty());
    assert_eq!(buffer.to_bytes(), b"theirs");
}

type Operation = (&'static str, fn(&mut TextBuffer));

#[test]
fn no_op_and_rejected_operations_never_change_revision_dirty_state_or_redo() {
    let mut buffer = editable(b"ab");
    buffer.apply(&[Edit::new(2..2, "c")]).unwrap();
    buffer.mark_saved();
    buffer.apply(&[Edit::new(3..3, "d")]).unwrap();
    buffer.undo().unwrap();
    assert!(!buffer.is_dirty());
    assert!(buffer.can_redo());
    let revision = buffer.revision();

    let operations: [Operation; 14] = [
        ("empty apply", |b| assert_eq!(b.apply(&[]), Ok(vec![]))),
        ("empty insert", |b| {
            assert!(b.apply(&[Edit::new(1..1, "")]).is_ok())
        }),
        ("same-text replacement", |b| {
            assert!(b.apply(&[Edit::new(0..1, "a")]).is_ok())
        }),
        ("insert then delete in one transaction", |b| {
            assert!(
                b.apply(&[Edit::new(1..1, "zz"), Edit::new(1..3, "")])
                    .is_ok()
            )
        }),
        ("empty replace_ranges range", |b| {
            assert!(b.replace_ranges(&[Edit::new(1..1, "")]).is_ok())
        }),
        ("insert then delete across a group", |b| {
            b.group(|group| {
                group.apply(&[Edit::new(3..3, "!")]).unwrap();
                group.insert_newline(0).unwrap();
                group.apply(&[Edit::new(0..1, "")]).unwrap();
                group.apply(&[Edit::new(3..4, "")]).unwrap();
            })
        }),
        ("bom toggled twice across a group", |b| {
            b.group(|group| {
                group.reload(b"\xEF\xBB\xBFabc").unwrap();
                group.reload(b"abc").unwrap();
            })
        }),
        ("rejected apply", |b| {
            assert!(
                b.apply(&[Edit::new(0..0, "x"), Edit::new(9..9, "")])
                    .is_err()
            )
        }),
        ("rejected insert_newline", |b| {
            assert!(b.insert_newline(9).is_err())
        }),
        ("empty replace_ranges", |b| {
            assert_eq!(b.replace_ranges(&[]), Ok(vec![]))
        }),
        ("rejected replace_ranges", |b| {
            assert!(
                b.replace_ranges(&[Edit::new(1..2, "x"), Edit::new(0..1, "y")])
                    .is_err()
            )
        }),
        ("empty group", |b| {
            b.group(|group| assert!(group.apply(&[Edit::new(7..7, "")]).is_err()))
        }),
        ("identical reload", |b| {
            assert_eq!(b.reload(b"abc"), Ok(vec![]))
        }),
        ("rejected reload", |b| assert!(b.reload(b"\xFF").is_err())),
    ];
    for (name, operation) in operations {
        operation(&mut buffer);
        assert_eq!(buffer.revision(), revision, "{name}");
        assert!(!buffer.is_dirty(), "{name}");
        assert!(buffer.can_redo(), "{name}");
        assert_eq!(buffer.to_bytes(), b"abc", "{name}");
    }
}

#[test]
fn undo_and_redo_on_empty_stacks_keep_revision_and_clean_state() {
    let mut buffer = editable(b"x");
    assert_eq!(buffer.undo(), None);
    assert_eq!(buffer.redo(), None);
    assert_eq!(buffer.revision(), 0);
    assert!(!buffer.is_dirty());
}

#[test]
fn replace_ranges_uses_pre_edit_coordinates_as_one_unit() {
    let mut buffer = editable(b"one two three");
    let applied = buffer
        .replace_ranges(&[
            Edit::new(0..3, "1"),
            Edit::new(4..7, "2"),
            Edit::new(8..13, "3"),
        ])
        .unwrap();
    assert_eq!(buffer.text(), "1 2 3");
    assert_eq!(
        applied,
        vec![
            AppliedEdit {
                replaced: 8..13,
                inserted: 8..9
            },
            AppliedEdit {
                replaced: 4..7,
                inserted: 4..5
            },
            AppliedEdit {
                replaced: 0..3,
                inserted: 0..1
            },
        ]
    );
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "one two three");
    assert!(!buffer.can_undo());
}

#[test]
fn replace_ranges_allows_touching_ranges_and_keeps_inserts_in_order() {
    let mut buffer = editable(b"ab");
    buffer
        .replace_ranges(&[
            Edit::new(1..1, "x"),
            Edit::new(1..1, "y"),
            Edit::new(1..2, "B"),
            Edit::new(2..2, "z"),
        ])
        .unwrap();
    assert_eq!(buffer.text(), "axyBz");
}

#[test]
fn replace_ranges_rejects_overlapping_or_unsorted_ranges() {
    let mut buffer = editable(b"abcdef");
    assert_eq!(
        buffer.replace_ranges(&[Edit::new(0..3, ""), Edit::new(2..4, "")]),
        Err(ReplaceRangesError::Overlapping {
            index: 1,
            start: 2,
            previous_end: 3
        })
    );
    assert_eq!(
        buffer.replace_ranges(&[Edit::new(4..5, ""), Edit::new(0..1, "")]),
        Err(ReplaceRangesError::Overlapping {
            index: 1,
            start: 0,
            previous_end: 5
        })
    );
    assert_eq!(
        buffer.replace_ranges(&[Edit::new(0..1, ""), Edit::new(2..9, "")]),
        Err(ReplaceRangesError::Invalid(TransactionError::InvalidEdit {
            index: 1,
            reason: RangeError::OutOfBounds { offset: 9, len: 6 }
        }))
    );
    assert_eq!(buffer.text(), "abcdef");
    assert!(!buffer.can_undo());
}

#[test]
fn replace_ranges_error_message_names_the_overlap() {
    let overlapping = ReplaceRangesError::Overlapping {
        index: 1,
        start: 2,
        previous_end: 3,
    };
    assert_eq!(
        overlapping.to_string(),
        "range 1 starts at 2, before the previous range ends at 3"
    );
}
