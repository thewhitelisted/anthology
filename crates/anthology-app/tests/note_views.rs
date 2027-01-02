use std::fs;

use anthology_app::{BufferChange, EditorState, NoteView, OldText, ReloadError};
use anthology_layout::{LayoutConfig, MonospaceShaper};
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
    let refused = a.state().reload_from_disk();
    assert!(matches!(refused, Err(ReloadError::NotText)));
    assert_eq!(a.text().text(), "hello world");
    assert_eq!(caret(&mut b), 8);
    let replaced = a.state().reload_replacing(OldText::HasVersion);
    assert!(replaced.expect("reload").is_some());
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

const GOAL_TEXT: &str = "01234567890123456789\nab\n01234567890123456789";

fn shaper() -> MonospaceShaper {
    MonospaceShaper::new(10.0, 20.0)
}

fn config(viewport_height: f32) -> LayoutConfig {
    LayoutConfig {
        max_width: Some(1200.0),
        viewport_height,
    }
}

fn sixty_lines() -> String {
    (0..60).map(|i| format!("line {i}\n")).collect()
}

#[test]
fn a_view_keeps_its_goal_column_while_another_view_reads_the_note() {
    let mut a = NoteView::open(EditorState::from_text(GOAL_TEXT));
    let mut b = a.another_view();
    a.state().set_caret(5);
    let layout = a
        .state()
        .build_layout(&shaper(), config(200.0))
        .expect("layout");
    a.state().move_down_in_layout(&layout, false);
    let _ = b.state().selection();
    assert_eq!(a.state().goal_x(), Some(50.0));
}

#[test]
fn moving_down_twice_with_another_view_read_between_lands_where_one_view_would() {
    let mut solo = EditorState::from_text(GOAL_TEXT);
    solo.set_caret(5);
    let layout = solo.build_layout(&shaper(), config(200.0)).expect("layout");
    solo.move_down_in_layout(&layout, false);
    solo.move_down_in_layout(&layout, false);
    assert_eq!(solo.selection().head, 29);

    let mut a = NoteView::open(EditorState::from_text(GOAL_TEXT));
    let mut b = a.another_view();
    a.state().set_caret(5);
    let layout = a
        .state()
        .build_layout(&shaper(), config(200.0))
        .expect("layout");
    a.state().move_down_in_layout(&layout, false);
    let _ = b.state().selection();
    a.state().move_down_in_layout(&layout, false);
    assert_eq!(caret(&mut a), 29);
}

#[test]
fn an_edit_at_an_offscreen_caret_still_scrolls_back_after_another_view_reads() {
    let mut a = NoteView::open(EditorState::from_text(sixty_lines()));
    let mut b = a.another_view();
    a.state().set_caret(2);
    let mut layout = a
        .state()
        .build_layout(&shaper(), config(100.0))
        .expect("layout");
    a.state().follow_caret(&mut layout);
    a.state().set_scroll_y(600.0);
    assert!(a.state().delete_forward());
    let _ = b.state().selection();
    let mut layout = a
        .state()
        .build_layout(&shaper(), config(100.0))
        .expect("layout");
    a.state().follow_caret(&mut layout);
    assert_eq!(a.state().scroll_y(), 0.0);
}

#[test]
fn another_views_edit_does_not_scroll_a_view_scrolled_away_from_its_caret() {
    let mut a = NoteView::open(EditorState::from_text(sixty_lines()));
    let mut b = a.another_view();
    a.state().set_caret(2);
    let mut layout = a
        .state()
        .build_layout(&shaper(), config(100.0))
        .expect("layout");
    a.state().follow_caret(&mut layout);
    a.state().set_scroll_y(600.0);
    b.state().set_caret(0);
    b.state().insert_text("x");
    assert_eq!(caret(&mut a), 3);
    let mut layout = a
        .state()
        .build_layout(&shaper(), config(100.0))
        .expect("layout");
    a.state().follow_caret(&mut layout);
    assert_eq!(a.state().scroll_y(), 600.0);
}

#[test]
fn another_views_edit_leaves_an_unfollowed_caret_for_the_next_follow() {
    let mut a = NoteView::open(EditorState::from_text(sixty_lines()));
    let mut b = a.another_view();
    a.state().set_scroll_y(600.0);
    a.state().set_caret(2);
    b.state().set_caret(0);
    b.state().insert_text("x");
    let mut layout = a
        .state()
        .build_layout(&shaper(), config(100.0))
        .expect("layout");
    a.state().follow_caret(&mut layout);
    assert_eq!(a.state().scroll_y(), 0.0);
}

fn starts_a_fn(line: &str) -> Option<&str> {
    let mut rest = line.trim_start();
    if let Some(after) = rest.strip_prefix("pub") {
        rest = match after.strip_prefix('(') {
            Some(scoped) => scoped.split_once(')')?.1,
            None => after,
        }
        .trim_start();
    }
    for qualifier in ["const ", "async ", "unsafe "] {
        if let Some(after) = rest.strip_prefix(qualifier) {
            rest = after.trim_start();
        }
    }
    rest.strip_prefix("fn ")
}

fn fn_bodies(source: &str) -> Vec<(String, String)> {
    let mut bodies: Vec<(String, String)> = Vec::new();
    for line in source.lines() {
        match starts_a_fn(line) {
            Some(signature) => {
                let name = signature.split(['(', '<']).next().unwrap_or_default();
                bodies.push((name.to_owned(), String::new()));
            }
            None => {
                if let Some((_, body)) = bodies.last_mut() {
                    body.extend(line.split_whitespace());
                }
            }
        }
    }
    bodies
}

const NOTE_STATE: &str = "self.note.state()";

const TEXT_CHANGING_STATE_METHODS: [&str; 9] = [
    "insert_text",
    "replace_range",
    "insert_newline",
    "backspace",
    "delete_forward",
    "undo",
    "redo",
    "reload_from_disk",
    "reload_replacing",
];

const CALLEES_THAT_ONLY_MOVE_THE_CARET: [&str; 3] = ["set_enabled", "drag", "try_shift_tab"];

fn callee_of_argument(body: &str, at: usize) -> &str {
    let mut depth = 0usize;
    for (open, c) in body[..at].char_indices().rev() {
        match c {
            ')' => depth += 1,
            '(' if depth == 0 => {
                let before = &body[..open];
                let start = before
                    .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .map_or(0, |i| i + 1);
                return &before[start..];
            }
            '(' => depth -= 1,
            _ => {}
        }
    }
    ""
}

fn first_edit_at(body: &str) -> Option<usize> {
    let vim_edits = ["self.vim.notify_edited(", "self.vim.step("]
        .iter()
        .filter_map(|call| body.find(call));
    let state_edits = body.match_indices(NOTE_STATE).filter_map(|(at, _)| {
        let after = &body[at + NOTE_STATE.len()..];
        let method = after
            .strip_prefix('.')
            .and_then(|rest| rest.split_once('(').map(|(name, _)| name));
        let edits = match method {
            Some(name) => {
                name.ends_with("_with_edits") || TEXT_CHANGING_STATE_METHODS.contains(&name)
            }
            None => {
                body[..at].ends_with("&mut")
                    && !CALLEES_THAT_ONLY_MOVE_THE_CARET.contains(&callee_of_argument(body, at))
            }
        };
        edits.then_some(at)
    });
    vim_edits.chain(state_edits).min()
}

fn paths_that_edit_before_catching_up(source: &str) -> (Vec<String>, usize) {
    let mut checked = 0;
    let mut late = Vec::new();
    for (name, body) in fn_bodies(source) {
        if name == "catch_up_with_other_views" {
            continue;
        }
        let first_edit = first_edit_at(&body);
        let Some(at) = first_edit else {
            continue;
        };
        checked += 1;
        if !body[..at].contains("self.catch_up_with_other_views();") {
            late.push(name);
        }
    }
    (late, checked)
}

#[test]
fn every_editor_view_path_that_edits_or_tells_vim_of_an_edit_catches_up_with_other_views_first() {
    let (late, checked) = paths_that_edit_before_catching_up(concat!(
        include_str!("../src/editor_view.rs"),
        include_str!("../src/editor_view/replacing.rs"),
    ));
    assert_eq!(late, Vec::<String>::new());
    assert_eq!(checked, 35);
}

#[test]
fn the_catch_up_guard_sees_every_visibility_and_any_edit_call() {
    let source = "
impl EditorView {
    fn catch_up_with_other_views(&mut self) {
        self.vim.notify_edited(&applied);
    }

    pub fn public_edit(&mut self) {
        if let Some(applied) = self.note.state().backspace_with_edits() {
            self.vim.notify_edited(&applied);
        }
    }

    pub(crate) fn crate_edit(&mut self) {
        self.note.state().undo_with_edits();
    }

    pub(in crate::editor) async fn scoped_step(&mut self) {
        self.vim.step(input);
    }

    fn edit_without_vim(&mut self) {
        let _ = self.note.state().replace_range_with_edits(range, \"\");
    }

    pub fn caught_up(&mut self) {
        self.catch_up_with_other_views();
        self.note.state().redo_with_edits();
    }

    fn reads_only(&mut self) {
        self.note.state().text();
        let _ = self.vim.continuations(&self.note.state(), layout, &[]);
    }

    fn late_enter(&mut self) {
        let entered = enter(&mut self.note.state());
        self.catch_up_with_other_views();
    }

    fn late_command(&mut self) {
        let result = self
            .vim
            .registry()
            .execute(&invocation, &mut self.note.state());
        self.catch_up_with_other_views();
    }

    fn late_plain_backspace(&mut self) {
        self.note.state().backspace();
        self.catch_up_with_other_views();
    }

    fn moves_caret_only(&mut self) {
        self.vim.set_enabled(true, &mut self.note.state());
        self.mouse.drag(x, y, &mut self.note.state(), &self.vim, layout);
    }
}
";
    let (late, checked) = paths_that_edit_before_catching_up(source);
    assert_eq!(
        late,
        vec![
            "public_edit",
            "crate_edit",
            "scoped_step",
            "edit_without_vim",
            "late_enter",
            "late_command",
            "late_plain_backspace"
        ]
    );
    assert_eq!(checked, 8);
}

#[test]
fn views_know_whether_they_show_the_same_note() {
    let a = NoteView::open(EditorState::from_text("same"));
    let b = a.another_view();
    let c = b.another_view();
    let other = NoteView::open(EditorState::from_text("same"));
    assert!(a.shows_same_note(&b));
    assert!(c.shows_same_note(&a));
    assert!(a.shows_same_note(&a));
    assert!(!a.shows_same_note(&other));
    assert!(!other.shows_same_note(&c));
}
