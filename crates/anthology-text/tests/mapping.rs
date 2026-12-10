use anthology_text::{AppliedEdit, Bias, Edit, Loaded, TextBuffer, map_offset};
use proptest::prelude::*;

#[path = "../../../tests/support/fixed_seed.rs"]
mod fixed_seed;

const PIECES: &[&str] = &["a", "b", "é", "\u{65e5}", "\r\n", "\n", "e\u{301}"];

fn holding(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

#[test]
fn offsets_before_after_and_inside_a_replacement() {
    let edit = AppliedEdit {
        replaced: 2..5,
        inserted: 2..3,
    };
    assert_eq!(edit.map(1, Bias::Before), 1);
    assert_eq!(edit.map(1, Bias::After), 1);
    assert_eq!(edit.map(2, Bias::Before), 2);
    assert_eq!(edit.map(2, Bias::After), 3);
    assert_eq!(edit.map(4, Bias::Before), 2);
    assert_eq!(edit.map(4, Bias::After), 3);
    assert_eq!(edit.map(5, Bias::Before), 2);
    assert_eq!(edit.map(5, Bias::After), 3);
    assert_eq!(edit.map(6, Bias::Before), 4);
    assert_eq!(edit.map(6, Bias::After), 4);
}

#[test]
fn an_insertion_point_moves_only_with_after_bias() {
    let edit = AppliedEdit {
        replaced: 3..3,
        inserted: 3..7,
    };
    assert_eq!(edit.map(3, Bias::Before), 3);
    assert_eq!(edit.map(3, Bias::After), 7);
    assert_eq!(edit.map(2, Bias::After), 2);
    assert_eq!(edit.map(4, Bias::Before), 8);
}

#[test]
fn a_list_maps_through_each_edit_in_order() {
    let list = [
        AppliedEdit {
            replaced: 0..0,
            inserted: 0..2,
        },
        AppliedEdit {
            replaced: 4..6,
            inserted: 4..4,
        },
    ];
    assert_eq!(map_offset(&list, 1, Bias::Before), 3);
    assert_eq!(map_offset(&list, 3, Bias::Before), 4);
    assert_eq!(map_offset(&list, 5, Bias::After), 5);
    assert_eq!(map_offset(&[], 5, Bias::After), 5);
}

#[derive(Debug, Clone)]
enum Change {
    Apply(Vec<Edit>),
    ReplaceRanges(Vec<Edit>),
    Undo,
    Redo,
    Reload(String),
}

fn change() -> impl Strategy<Value = Change> {
    let text = prop::collection::vec(prop::sample::select(PIECES), 0..3).prop_map(|p| p.concat());
    let edit = (0usize..20, 0usize..4, text.clone())
        .prop_map(|(start, width, text)| Edit::new(start..start + width, text));
    prop_oneof![
        3 => prop::collection::vec(edit.clone(), 1..4).prop_map(Change::Apply),
        2 => prop::collection::vec(edit, 1..4).prop_map(|mut edits| {
            edits.sort_by_key(|edit| edit.range.start);
            Change::ReplaceRanges(edits)
        }),
        2 => Just(Change::Undo),
        1 => Just(Change::Redo),
        1 => prop::collection::vec(prop::sample::select(PIECES), 0..10)
            .prop_map(|p| Change::Reload(p.concat())),
    ]
}

fn run(buffer: &mut TextBuffer, change: &Change) -> Option<Vec<AppliedEdit>> {
    match change {
        Change::Apply(edits) => buffer.apply(edits).ok(),
        Change::ReplaceRanges(edits) => buffer.replace_ranges(edits).ok(),
        Change::Undo => buffer.undo(),
        Change::Redo => buffer.redo(),
        Change::Reload(text) => buffer.reload(text.as_bytes()).ok(),
    }
}

proptest! {
    #![proptest_config(fixed_seed::cases(512))]

    #[test]
    fn every_character_no_edit_touched_is_found_where_the_mapping_puts_it(
        initial in prop::collection::vec(prop::sample::select(PIECES), 0..10).prop_map(|p| p.concat()),
        changes in prop::collection::vec(change(), 1..8),
        session in any::<bool>(),
    ) {
        let mut buffer = holding(&initial);
        if session {
            buffer.open_session().unwrap();
        }
        for change in &changes {
            let before = buffer.text();
            let Some(applied) = run(&mut buffer, change) else { continue };
            let after = buffer.text();
            let mut length = before.len();
            for edit in &applied {
                prop_assert!(edit.replaced.end <= length);
                prop_assert_eq!(edit.replaced.start, edit.inserted.start);
                length = length - edit.replaced.len() + edit.inserted.len();
            }
            prop_assert_eq!(length, after.len());
            for (start, ch) in before.char_indices() {
                let end = start + ch.len_utf8();
                let mut span = Some((start, end));
                for edit in &applied {
                    span = span.and_then(|(start, end)| {
                        if end <= edit.replaced.start {
                            Some((start, end))
                        } else if start >= edit.replaced.end {
                            {
                            let shift = |at: usize| at - edit.replaced.end + edit.inserted.end;
                            Some((shift(start), shift(end)))
                        }
                        } else {
                            None
                        }
                    });
                }
                if let Some((mapped_start, mapped_end)) = span {
                    prop_assert_eq!(&after[mapped_start..mapped_end], &before[start..end]);
                    prop_assert_eq!(map_offset(&applied, start, Bias::After), mapped_start);
                    prop_assert_eq!(map_offset(&applied, end, Bias::Before), mapped_end);
                }
            }
        }
    }
}
