use std::fs;

use anthology_app::{BufferChange, EditorState, NoteView};
use anthology_text::{AppliedEdit, Selection, SelectionKind, VisualKind};

fn caret(view: &mut NoteView) -> usize {
    view.state().selection().head
}

fn two_views(text: &str, a_at: usize, b_at: usize) -> (NoteView, NoteView) {
    let mut a = NoteView::open(EditorState::from_text(text));
    let mut b = a.another_view();
    a.state().set_caret(a_at);
    b.state().set_caret(b_at);
    (a, b)
}

#[test]
fn another_view_starts_where_the_original_was() {
    let mut a = NoteView::open(EditorState::from_text("hello world"));
    a.state().set_selection(2, 7);
    a.state().set_scroll_y(40.0);
    let mut b = a.another_view();
    let original = a.state().selection();
    assert_eq!(b.state().selection(), original);
    assert_eq!(b.state().scroll_y(), 40.0);
    assert_eq!(a.view_count(), 2);
}

#[test]
fn every_view_shows_the_same_text_and_dirty_state() {
    let (mut a, b) = two_views("hello", 5, 0);
    a.state().insert_text("!");
    assert_eq!(b.text().text(), "hello!");
    assert!(b.text().is_dirty());
    assert_eq!(a.text().edit_stamp(), b.text().edit_stamp());
}

#[test]
fn carets_and_scroll_are_kept_per_view() {
    let (mut a, mut b) = two_views("one two three", 3, 7);
    b.state().set_scroll_y(55.0);
    a.state().set_scroll_y(10.0);
    a.state().move_right(false);
    assert_eq!(caret(&mut a), 4);
    assert_eq!(caret(&mut b), 7);
    assert_eq!(b.state().scroll_y(), 55.0);
    assert_eq!(a.state().scroll_y(), 10.0);
}

#[test]
fn an_edit_before_another_views_caret_shifts_it() {
    let (mut a, mut b) = two_views("abcdef", 1, 4);
    a.state().insert_text("XYZ");
    assert_eq!(caret(&mut b), 7);
    assert_eq!(caret(&mut a), 4);
}

#[test]
fn an_edit_after_another_views_caret_leaves_it() {
    let (mut a, mut b) = two_views("abcdef", 5, 2);
    a.state().insert_text("XYZ");
    assert_eq!(caret(&mut b), 2);
}

#[test]
fn an_insert_at_another_views_caret_stays_after_that_caret() {
    let (mut a, mut b) = two_views("abcdef", 3, 3);
    a.state().insert_text("XYZ");
    assert_eq!(caret(&mut a), 6);
    assert_eq!(caret(&mut b), 3);
}

#[test]
fn a_deletion_around_another_views_caret_moves_it_to_the_deletion_start() {
    let (mut a, mut b) = two_views("abcdefgh", 0, 4);
    a.state().set_selection(2, 6);
    a.state().backspace();
    assert_eq!(a.text().text(), "abgh");
    assert_eq!(caret(&mut b), 2);
}

#[test]
fn both_ends_of_another_views_selection_move_and_its_kind_stays() {
    let (mut a, mut b) = two_views("0123456789", 0, 0);
    b.state().set_vim_selection(Selection {
        anchor: 8,
        head: 3,
        kind: SelectionKind::Visual(VisualKind::Line),
    });
    a.state().set_caret(1);
    a.state().insert_text("ab");
    a.state().set_caret(7);
    a.state().insert_text("cdef");
    let selection = b.state().selection();
    assert_eq!((selection.anchor, selection.head), (14, 5));
    assert_eq!(selection.kind, SelectionKind::Visual(VisualKind::Line));
}

#[test]
fn edits_from_several_turns_are_all_carried() {
    let (mut a, mut b) = two_views("abc", 0, 3);
    a.state().insert_text("1");
    let _ = caret(&mut b);
    a.state().insert_text("2");
    a.state().insert_text("3");
    assert_eq!(caret(&mut b), 6);
    b.state().insert_text("!");
    assert_eq!(caret(&mut a), 3);
    assert_eq!(a.text().text(), "123abc!");
}

#[test]
fn a_carried_caret_snaps_back_to_a_grapheme_boundary() {
    let (mut a, mut b) = two_views("ae", 1, 1);
    a.state().insert_text("\u{301}");
    assert_eq!(a.text().text(), "a\u{301}e");
    assert_eq!(caret(&mut b), 0);
}

#[test]
fn undo_is_shared_by_the_views_of_a_note() {
    let (mut a, mut b) = two_views("abc", 3, 0);
    a.state().insert_text("d");
    assert!(b.state().undo());
    assert_eq!(a.text().text(), "abc");
    assert!(!a.text().is_dirty());
}

#[test]
fn vim_hears_of_other_views_edits_but_not_its_own() {
    let (mut a, b) = two_views("abc", 3, 0);
    a.state().insert_text("d");
    a.state().insert_text("e");
    assert_eq!(
        b.take_unseen_changes(),
        vec![
            BufferChange::Edited(vec![AppliedEdit {
                replaced: 3..3,
                inserted: 3..4
            }]),
            BufferChange::Edited(vec![AppliedEdit {
                replaced: 4..4,
                inserted: 4..5
            }]),
        ]
    );
    assert_eq!(b.take_unseen_changes(), Vec::new());
    assert_eq!(a.take_unseen_changes(), Vec::new());
}

#[test]
fn a_reload_that_replaces_the_buffer_resets_other_views() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("note.md");
    fs::write(&path, "hello world").expect("write");
    let mut a = NoteView::open(EditorState::open_file(&path).expect("open"));
    let mut b = a.another_view();
    b.state().set_caret(8);
    b.state().set_scroll_y(30.0);
    fs::write(&path, b"bad \xFF bytes").expect("write");
    assert!(a.state().reload_from_disk().expect("reload"));
    assert!(a.state().is_read_only());
    assert_eq!(caret(&mut b), 0);
    assert_eq!(b.state().scroll_y(), 0.0);
    assert_eq!(b.take_unseen_changes(), vec![BufferChange::Replaced]);
}

#[test]
fn dropping_views_in_any_order_leaves_the_rest_working() {
    let (a, mut b) = two_views("abc", 1, 2);
    let mut c = b.another_view();
    assert_eq!(c.view_count(), 3);
    drop(a);
    assert_eq!(c.view_count(), 2);
    assert_eq!(caret(&mut c), 2);
    c.state().insert_text("x");
    drop(c);
    assert_eq!(b.view_count(), 1);
    assert_eq!(caret(&mut b), 2);
    assert_eq!(b.text().text(), "abxc");
}

#[test]
fn dropping_the_active_view_keeps_the_others_positions() {
    let (mut a, mut b) = two_views("abcdef", 1, 4);
    let _ = caret(&mut a);
    drop(a);
    assert_eq!(caret(&mut b), 4);
}
