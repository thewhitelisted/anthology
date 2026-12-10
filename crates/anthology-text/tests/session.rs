use anthology_text::{AppliedEdit, Edit, Loaded, SessionError, TextBuffer};

fn editable(text: &str) -> TextBuffer {
    match TextBuffer::load(text.as_bytes().to_vec()) {
        Loaded::Editable(buffer) => buffer,
        Loaded::ReadOnly(read_only) => panic!("test text is valid UTF-8: {read_only:?}"),
    }
}

fn insert(buffer: &mut TextBuffer, at: usize, text: &str) -> Vec<AppliedEdit> {
    buffer
        .apply(&[Edit::new(at..at, text)])
        .expect("a valid insertion")
}

fn delete(buffer: &mut TextBuffer, range: std::ops::Range<usize>) {
    buffer
        .apply(&[Edit::new(range, "")])
        .expect("a valid deletion");
}

#[test]
fn closed_buffer_rejects_close_and_keeps_its_state() {
    let mut buffer = editable("a");
    assert!(!buffer.is_session_open());
    assert_eq!(buffer.close_session(), Err(SessionError::NotOpen));
    assert!(!buffer.is_session_open());
    assert!(!buffer.can_undo());
    assert_eq!(buffer.text(), "a");
}

#[test]
fn an_open_session_rejects_a_second_open_without_losing_its_edits() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "b");
    assert_eq!(buffer.open_session(), Err(SessionError::AlreadyOpen));
    insert(&mut buffer, 2, "c");
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(!buffer.can_undo());
}

#[test]
fn every_edit_of_a_session_reports_its_applied_edits_at_once() {
    let mut buffer = editable("ab");
    buffer.open_session().unwrap();
    assert_eq!(
        insert(&mut buffer, 1, "x"),
        [AppliedEdit {
            replaced: 1..1,
            inserted: 1..2
        }]
    );
    assert_eq!(
        insert(&mut buffer, 2, "yz"),
        [AppliedEdit {
            replaced: 2..2,
            inserted: 2..4
        }]
    );
    assert_eq!(buffer.text(), "axyzb");
}

#[test]
fn a_session_of_many_edits_is_one_undo_step_and_one_redo_step() {
    let mut buffer = editable("ab");
    insert(&mut buffer, 0, ">");
    buffer.open_session().unwrap();
    insert(&mut buffer, 2, "x");
    insert(&mut buffer, 3, "y");
    buffer.group(|group| {
        group
            .apply(&[Edit::new(4..4, "z")])
            .expect("a valid insertion");
        group
            .replace_ranges(&[Edit::new(0..1, "<")])
            .expect("a valid replacement");
    });
    buffer.insert_newline(5).unwrap();
    assert_eq!(buffer.text(), "<axyz\nb");
    buffer.close_session().unwrap();
    assert!(!buffer.is_session_open());

    let undone = buffer.undo().unwrap();
    assert_eq!(buffer.text(), ">ab");
    assert_eq!(
        undone,
        [
            AppliedEdit {
                replaced: 5..6,
                inserted: 5..5
            },
            AppliedEdit {
                replaced: 0..1,
                inserted: 0..1
            },
            AppliedEdit {
                replaced: 4..5,
                inserted: 4..4
            },
            AppliedEdit {
                replaced: 3..4,
                inserted: 3..3
            },
            AppliedEdit {
                replaced: 2..3,
                inserted: 2..2
            },
        ]
    );
    assert_eq!(buffer.redo().unwrap().len(), 5);
    assert_eq!(buffer.text(), "<axyz\nb");
    buffer.undo().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
    assert!(!buffer.can_undo());
}

#[test]
fn edits_while_closed_are_one_step_each() {
    let mut buffer = editable("");
    insert(&mut buffer, 0, "a");
    insert(&mut buffer, 1, "b");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
}

#[test]
fn a_session_that_changes_nothing_leaves_no_step_and_keeps_redo() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    buffer.undo().unwrap();
    let revision = buffer.revision();
    buffer.open_session().unwrap();
    buffer.close_session().unwrap();
    assert_eq!(buffer.revision(), revision);
    assert!(buffer.can_redo());

    buffer.open_session().unwrap();
    buffer
        .apply(&[Edit::new(0..1, "a")])
        .expect("a valid replacement");
    assert!(buffer.can_redo());
    assert_eq!(buffer.revision(), revision);
    buffer.close_session().unwrap();
    assert!(buffer.can_redo());
    assert!(!buffer.can_undo());
    buffer.redo().unwrap();
    assert_eq!(buffer.text(), "ab");
}

#[test]
fn typing_and_deleting_back_to_the_opening_text_returns_to_the_unchanged_state() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    buffer.undo().unwrap();
    buffer.mark_saved();
    let revision = buffer.revision();

    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "x");
    assert!(buffer.is_dirty());
    assert!(buffer.can_undo());
    assert!(!buffer.can_redo());
    assert_ne!(buffer.revision(), revision);

    delete(&mut buffer, 1..2);
    assert!(!buffer.is_dirty());
    assert!(!buffer.can_undo());
    assert!(buffer.can_redo());
    assert_eq!(buffer.revision(), revision);

    insert(&mut buffer, 0, "y");
    assert!(buffer.can_undo());
    buffer.close_session().unwrap();
    assert!(!buffer.can_redo());
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(!buffer.can_undo());
    assert!(!buffer.is_dirty());
}

#[test]
fn every_change_inside_a_session_gets_a_new_revision_and_close_keeps_the_last_one() {
    let mut buffer = editable("");
    buffer.open_session().unwrap();
    insert(&mut buffer, 0, "a");
    let first = buffer.revision();
    insert(&mut buffer, 1, "b");
    let second = buffer.revision();
    assert!(second > first);
    buffer.close_session().unwrap();
    assert_eq!(buffer.revision(), second);
}

#[test]
fn saving_inside_a_session_does_not_split_it_and_tracks_later_typing() {
    let mut buffer = editable("");
    buffer.open_session().unwrap();
    insert(&mut buffer, 0, "a");
    buffer.mark_saved();
    assert!(!buffer.is_dirty());
    assert!(buffer.is_session_open());
    insert(&mut buffer, 1, "b");
    assert!(buffer.is_dirty());
    delete(&mut buffer, 1..2);
    assert!(buffer.is_dirty());
    buffer.mark_saved();
    buffer.close_session().unwrap();
    assert!(!buffer.is_dirty());
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "");
    assert!(buffer.is_dirty());
    assert!(!buffer.can_undo());
    buffer.redo().unwrap();
    assert!(!buffer.is_dirty());
}

#[test]
fn saving_mid_session_then_returning_to_the_opening_text_is_dirty() {
    let mut buffer = editable("");
    buffer.open_session().unwrap();
    insert(&mut buffer, 0, "a");
    buffer.mark_saved();
    delete(&mut buffer, 0..1);
    assert!(buffer.is_dirty());
    buffer.close_session().unwrap();
    assert!(buffer.is_dirty());
}

#[test]
fn undo_inside_a_changed_session_commits_it_undoes_it_and_reopens() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    buffer.open_session().unwrap();
    insert(&mut buffer, 2, "c");
    insert(&mut buffer, 3, "d");
    let undone = buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
    assert_eq!(undone.len(), 2);
    assert!(buffer.is_session_open());
    assert!(buffer.can_redo());

    insert(&mut buffer, 2, "e");
    assert!(!buffer.can_redo());
    buffer.close_session().unwrap();
    assert!(!buffer.can_redo());
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
}

#[test]
fn undo_inside_an_unchanged_session_undoes_the_previous_step_and_reopens() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    buffer.open_session().unwrap();
    insert(&mut buffer, 2, "c");
    delete(&mut buffer, 2..3);
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(buffer.is_session_open());
    buffer.close_session().unwrap();
    buffer.redo().unwrap();
    assert_eq!(buffer.text(), "ab");
    assert!(!buffer.can_redo());
}

#[test]
fn undo_with_nothing_to_undo_inside_a_session_changes_nothing() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    assert_eq!(buffer.undo(), None);
    assert!(buffer.is_session_open());
    assert_eq!(buffer.text(), "a");
    assert_eq!(buffer.redo(), None);
    assert!(buffer.is_session_open());
}

#[test]
fn redo_inside_a_changed_session_finds_nothing_after_the_session_is_committed() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    buffer.undo().unwrap();
    buffer.open_session().unwrap();
    insert(&mut buffer, 0, "x");
    assert!(!buffer.can_redo());
    assert_eq!(buffer.redo(), None);
    assert!(buffer.is_session_open());
    assert_eq!(buffer.text(), "xa");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
}

#[test]
fn redo_inside_an_unchanged_session_redoes_and_reopens() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    buffer.undo().unwrap();
    buffer.open_session().unwrap();
    let redone = buffer.redo().unwrap();
    assert_eq!(
        redone,
        [AppliedEdit {
            replaced: 1..1,
            inserted: 1..2
        }]
    );
    assert!(buffer.is_session_open());
    insert(&mut buffer, 2, "c");
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
}

#[test]
fn reload_inside_a_session_commits_the_typing_and_records_the_reload_as_its_own_step() {
    let mut buffer = editable("a\n");
    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "b");
    let reloaded = buffer.reload(b"ab\nc\n").unwrap();
    assert_eq!(
        reloaded,
        [AppliedEdit {
            replaced: 3..3,
            inserted: 3..5
        }]
    );
    assert!(buffer.is_session_open());
    insert(&mut buffer, 0, "z");
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab\nc\n");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab\n");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a\n");
    assert!(!buffer.can_undo());
}

#[test]
fn reload_of_the_same_text_inside_a_session_still_ends_the_undo_step() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "b");
    assert_eq!(buffer.reload(b"ab"), Ok(vec![]));
    insert(&mut buffer, 2, "c");
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
}

#[test]
fn a_failed_reload_inside_a_session_changes_nothing_and_keeps_the_step_open() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "b");
    let revision = buffer.revision();
    assert!(buffer.reload(b"\xff").is_err());
    assert_eq!(buffer.revision(), revision);
    insert(&mut buffer, 2, "c");
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(!buffer.can_undo());
}

#[test]
fn a_group_reload_inside_a_session_joins_the_session() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "b");
    buffer
        .group(|group| group.reload(b"abc").map(drop))
        .unwrap();
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(!buffer.can_undo());
}

#[test]
fn a_rejected_edit_inside_a_session_changes_nothing() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    assert!(buffer.apply(&[Edit::new(5..6, "x")]).is_err());
    assert!(!buffer.can_undo());
    buffer.close_session().unwrap();
    assert!(!buffer.can_undo());
}

#[test]
fn an_unchanged_open_session_also_rejects_a_second_open() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    assert_eq!(buffer.open_session(), Err(SessionError::AlreadyOpen));
    assert!(buffer.is_session_open());
    buffer.close_session().unwrap();
    assert!(!buffer.is_session_open());
}

#[test]
fn reload_inside_an_unchanged_session_is_its_own_step_and_the_session_goes_on() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    buffer.reload(b"ab").unwrap();
    assert!(buffer.is_session_open());
    assert!(buffer.can_undo());
    insert(&mut buffer, 2, "c");
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "ab");
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(!buffer.can_undo());
}

#[test]
fn a_failed_reload_inside_an_unchanged_session_changes_nothing() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    assert!(buffer.reload(b"\xc0").is_err());
    assert!(buffer.is_session_open());
    assert!(!buffer.can_undo());
    assert_eq!(buffer.text(), "a");
}

#[test]
fn saving_inside_an_unchanged_session_marks_the_opening_revision_saved() {
    let mut buffer = editable("a");
    insert(&mut buffer, 1, "b");
    let revision = buffer.revision();
    buffer.open_session().unwrap();
    buffer.mark_saved();
    assert!(!buffer.is_dirty());
    assert_eq!(buffer.revision(), revision);
    buffer.close_session().unwrap();
    assert!(!buffer.is_dirty());
    buffer.undo().unwrap();
    assert!(buffer.is_dirty());
}

#[test]
fn edits_that_change_nothing_or_are_rejected_keep_a_changed_session_as_it_is() {
    let mut buffer = editable("a");
    buffer.open_session().unwrap();
    insert(&mut buffer, 1, "b");
    let revision = buffer.revision();
    buffer
        .apply(&[Edit::new(0..1, "a")])
        .expect("a valid replacement");
    assert_eq!(buffer.revision(), revision);
    assert!(buffer.apply(&[Edit::new(1..9, "")]).is_err());
    assert_eq!(buffer.revision(), revision);
    assert!(buffer.can_undo());
    buffer.close_session().unwrap();
    buffer.undo().unwrap();
    assert_eq!(buffer.text(), "a");
    assert!(!buffer.can_undo());
}
