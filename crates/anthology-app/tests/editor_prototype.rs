use std::fs;

use std::ops::Range;

use std::time::{Duration, Instant};

use anthology_app::pill::pill_state;
use anthology_app::{
    CommandRegistry, CommandResult, CompletionFeedback, DocumentSource, EditorSaveError,
    EditorState, EditorTheme, MOUSE_DRAG_THRESHOLD_PX, MouseDragTracker, RepeatCompletion,
    TaskCommand, TaskTone, Toast, VimLayoutAdapter, heading_hang_offset, repeat_completion_toast,
    resolve_ime_selection, utf8_offset_to_utf16, utf16_offset_to_utf8,
};
use anthology_layout::{
    BoxKind, CaretShape, Emphasis, LayoutConfig, MonospaceShaper, RunKind, RunStyle,
};
use anthology_vim::{CommandName, Invocation, check_layout};

#[test]
fn file_load_edit_save_preserves_bom_and_crlf() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("note.md");
    let initial = b"\xEF\xBB\xBF# Title\r\nHello world\r\n";
    fs::write(&path, initial).expect("write initial note");

    let mut editor = EditorState::open_file(&path).expect("open note");
    assert!(!editor.is_read_only());
    assert!(!editor.is_dirty());
    assert_eq!(editor.text(), "# Title\r\nHello world\r\n");

    editor.set_caret("# Title\r\nHello".len());
    assert!(editor.insert_text(" Anthology"));
    assert!(editor.insert_newline());
    assert!(editor.is_dirty());

    let outcome = editor.save().expect("save guarded note");
    assert!(!editor.is_dirty());
    assert_eq!(editor.disk_hash(), Some(outcome.disk_hash));

    let saved_bytes = fs::read(&path).expect("read saved note");
    assert!(saved_bytes.starts_with(b"\xEF\xBB\xBF"));
    assert_eq!(
        &saved_bytes[3..],
        b"# Title\r\nHello Anthology\r\n world\r\n"
    );
}

#[test]
fn disk_guard_detects_external_modification_and_reload_recovers() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("conflict.md");
    fs::write(&path, "Initial text\n").expect("seed file");

    let mut editor = EditorState::open_file(&path).expect("open file");
    editor.set_caret(editor.text().len());
    assert!(editor.insert_text("Local edit\n"));

    fs::write(&path, "External edit on disk\n").expect("external write");

    let err = editor.save().expect_err("save must fail on disk conflict");
    assert!(matches!(err, EditorSaveError::Conflict(_)));
    assert!(editor.conflict().is_some());
    assert_eq!(
        fs::read_to_string(&path).expect("read external"),
        "External edit on disk\n"
    );

    assert!(editor.reload_from_disk().expect("reload from disk"));
    assert!(editor.conflict().is_none());
    assert!(!editor.is_dirty());
    assert_eq!(editor.text(), "External edit on disk\n");

    assert!(editor.undo());
    assert_eq!(editor.text(), "Initial text\nLocal edit\n");
}

#[test]
fn non_utf8_file_opens_read_only_and_refuses_edits_and_saves() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("binary.md");
    fs::write(&path, [0x68, 0x69, 0xFF, 0xFE]).expect("write invalid utf8");

    let mut editor = EditorState::open_file(&path).expect("open non-utf8 file");
    assert!(editor.is_read_only());
    assert!(editor.read_only_text().is_some());
    assert!(!editor.insert_text("nope"));
    assert!(!editor.backspace());
    assert!(!editor.undo());
    assert!(matches!(editor.save(), Err(EditorSaveError::ReadOnly)));
}

#[test]
fn a_nul_byte_stays_editable_outside_launch_in_scratch_open_and_reload() {
    let scratch = EditorState::from_bytes(b"\0scratch".to_vec());
    assert!(!scratch.is_read_only());
    assert_eq!(scratch.text(), "\0scratch");

    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("nul.md");
    fs::write(&path, "\0opened").expect("seed file");
    let mut editor = EditorState::open_file(&path).expect("open file");
    assert!(!editor.is_read_only());
    assert_eq!(editor.text(), "\0opened");

    fs::write(&path, "\0reloaded").expect("external write");
    assert!(editor.reload_from_disk().expect("reload from disk"));
    assert!(!editor.is_read_only());
    assert_eq!(editor.text(), "\0reloaded");
}

#[test]
fn live_editing_undo_redo_and_parse_sync() {
    let mut editor = EditorState::from_text("Hello world");
    editor.set_caret(5);
    assert!(editor.insert_text(" `code`"));
    assert_eq!(editor.text(), "Hello `code` world");
    assert!(editor.can_undo());
    assert!(!editor.can_redo());

    editor.set_caret(editor.text().len());
    assert!(editor.backspace());
    assert_eq!(editor.text(), "Hello `code` worl");

    assert!(editor.undo());
    assert_eq!(editor.text(), "Hello `code` world");
    assert!(editor.can_redo());

    assert!(editor.undo());
    assert_eq!(editor.text(), "Hello world");
    assert!(!editor.can_undo());

    assert!(editor.redo());
    assert_eq!(editor.text(), "Hello `code` world");

    let shaper = MonospaceShaper::default();
    let layout = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("editable layout");
    let content = editor.content().expect("editable content");
    assert_eq!(
        check_layout(&VimLayoutAdapter::new(&layout), content, editor.document()),
        Ok(())
    );
}

#[test]
fn reveal_on_enter_distinguishes_bar_and_block_carets_and_selections() {
    let text = "See `code` here";
    let tick_start = text.find('`').expect("opening backtick");
    let inside = tick_start + 1;
    let shaper = MonospaceShaper::default();

    let mut editor = EditorState::from_text(text);
    editor.set_caret(tick_start);
    editor.set_caret_shape(CaretShape::Bar);
    let bar_edge = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert!(
        bar_edge.revealed().is_empty(),
        "bar caret on outer edge must not reveal inline syntax"
    );

    editor.set_caret_shape(CaretShape::Block);
    let block_edge = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(block_edge.revealed(), vec![tick_start..tick_start + 6]);

    editor.set_caret_shape(CaretShape::Bar);
    editor.set_caret(inside);
    let bar_inside = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(bar_inside.revealed(), vec![tick_start..tick_start + 6]);
    assert!(
        bar_inside.lines()[0]
            .runs
            .iter()
            .any(|run| run.kind == RunKind::Text(RunStyle::SyntaxRevealed))
    );

    editor.set_caret(0);
    editor.extend_selection_to(inside);
    let selected = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(selected.revealed(), vec![tick_start..tick_start + 6]);
}

#[test]
fn mouse_hit_testing_and_vertical_motion_preserve_goal_x() {
    let text = "01234567890123456789\nab\n01234567890123456789";
    let mut editor = EditorState::from_text(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let config = LayoutConfig {
        max_width: Some(120.0),
        viewport_height: 200.0,
    };

    let layout = editor.build_layout(&shaper, config).expect("layout");
    assert!(layout.line_count() >= 4);

    let clicked = editor.hit_test_point(&layout, 50.0, 10.0);
    assert_eq!(clicked, 5);
    editor.set_caret(clicked);

    let layout = editor.build_layout(&shaper, config).expect("layout");
    editor.move_down_in_layout(&layout, false);
    assert_eq!(editor.goal_x(), Some(50.0));
    let second_line = layout.visual_line_at(editor.selection().head);
    assert_eq!(second_line, layout.lines()[1].range);

    editor.move_down_in_layout(&layout, false);
    let short_line_head = editor.selection().head;
    assert_eq!(
        layout.visual_line_at(short_line_head),
        layout.lines()[2].range
    );

    editor.move_down_in_layout(&layout, false);
    let fourth_line_head = editor.selection().head;
    assert_eq!(
        layout.visual_line_at(fourth_line_head),
        layout.lines()[3].range
    );
    assert!((layout.x_of(fourth_line_head) - 50.0).abs() < 1e-3);
}

#[test]
fn save_as_succeeds_and_failure_preserves_prior_source_and_hash() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let original_path = dir.path().join("original.md");
    let existing_path = dir.path().join("existing.md");
    let new_path = dir.path().join("saved_copy.md");
    fs::write(&original_path, "Original content\n").expect("seed original");
    fs::write(&existing_path, "Already exists\n").expect("seed existing");

    let mut editor = EditorState::open_file(&original_path).expect("open original");
    let original_source = editor.source().clone();
    let original_hash = editor.disk_hash().expect("initial disk hash");
    editor.set_caret(editor.text().len());
    assert!(editor.insert_text("More text\n"));

    let err = editor
        .save_as(existing_path.clone())
        .expect_err("save_as to existing file must fail");
    assert!(matches!(err, EditorSaveError::Save(_)));
    assert_eq!(editor.source(), &original_source);
    assert_eq!(editor.disk_hash(), Some(original_hash));
    assert!(editor.is_dirty());
    assert_eq!(
        fs::read_to_string(&existing_path).expect("existing untouched"),
        "Already exists\n"
    );

    let outcome = editor.save_as(new_path.clone()).expect("save_as new file");
    assert!(!editor.is_dirty());
    assert_eq!(
        editor.source(),
        &DocumentSource::File {
            path: new_path.clone(),
            disk_hash: Some(outcome.disk_hash),
        }
    );
    assert_eq!(
        fs::read_to_string(&new_path).expect("read new file"),
        "Original content\nMore text\n"
    );
}

#[test]
fn reload_error_surfaces_in_status_message() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let path = dir.path().join("vanished.md");
    fs::write(&path, "hello\n").expect("seed file");

    let mut editor = EditorState::open_file(&path).expect("open file");
    fs::remove_file(&path).expect("remove file");

    let err = editor
        .reload_from_disk()
        .expect_err("reload of deleted file must fail");
    assert!(editor.status_message().contains("Reload failed:"));
    assert!(editor.status_message().contains(&err.to_string()));
}

#[test]
fn ime_utf16_conversion_and_relative_selection_handle_emoji_and_cjk() {
    let sample = "😀日本語a";
    assert_eq!(utf16_offset_to_utf8(sample, 0), 0);
    assert_eq!(utf16_offset_to_utf8(sample, 2), 4);
    assert_eq!(utf16_offset_to_utf8(sample, 3), 7);
    assert_eq!(utf16_offset_to_utf8(sample, 5), 13);
    assert_eq!(utf16_offset_to_utf8(sample, 6), 14);
    assert_eq!(utf16_offset_to_utf8(sample, 99), 14);

    assert_eq!(utf8_offset_to_utf16(sample, 0), 0);
    assert_eq!(utf8_offset_to_utf16(sample, 4), 2);
    assert_eq!(utf8_offset_to_utf16(sample, 7), 3);
    assert_eq!(utf8_offset_to_utf16(sample, 13), 5);
    assert_eq!(utf8_offset_to_utf16(sample, 14), 6);

    let insert_start = 10;
    let caret_sel = resolve_ime_selection(insert_start, sample, 3..3);
    assert_eq!(caret_sel, 17..17);

    let range_sel = resolve_ime_selection(insert_start, sample, 2..5);
    assert_eq!(range_sel, 14..23);
}

#[test]
fn click_inside_inactive_math_places_caret_inside_tex_and_reveals() {
    let text = "Intro $x^2 + y^2 = z^2$ outro\n\n$$\na + b\nc + d\n$$\n\nEnd";
    let mut editor = EditorState::from_text(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);
    editor.set_caret(text.len());

    let layout = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    let inline_line = &layout.lines()[0];
    let math_run = inline_line
        .runs
        .iter()
        .find(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::InlineMath { .. })))
        .expect("inline math run");
    let clicked = editor.hit_test_point(
        &layout,
        math_run.x + math_run.width * 0.5,
        inline_line.y + 10.0,
    );
    assert!(clicked > math_run.range.start && clicked < math_run.range.end);

    editor.set_caret(clicked);
    let revealed = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(revealed.revealed(), vec![math_run.range.clone()]);
}

#[test]
fn mouse_drag_threshold_prevents_accidental_selection_on_small_jitter() {
    let mut tracker = MouseDragTracker::default();
    assert!(!tracker.is_dragging());
    assert!(!tracker.update(10.0, 10.0));

    tracker.begin(100.0, 100.0);
    assert!(!tracker.update(102.0, 102.0));
    assert!(!tracker.update(100.0 + MOUSE_DRAG_THRESHOLD_PX - 0.1, 100.0));
    assert!(!tracker.is_dragging());

    assert!(tracker.update(100.0 + MOUSE_DRAG_THRESHOLD_PX, 100.0));
    assert!(tracker.is_dragging());
    assert!(tracker.update(101.0, 100.0));

    tracker.end();
    assert!(!tracker.is_dragging());
    assert!(!tracker.update(200.0, 200.0));
}

#[test]
fn initial_caret_skips_frontmatter_and_never_injects_frontmatter() {
    let with_fm = "---\ntags: [alpha]\n---\n# Heading\nBody\n";
    let fm_editor = EditorState::from_text(with_fm);
    let expected_body = with_fm.find("# Heading").expect("body start");
    assert_eq!(fm_editor.selection().head, expected_body);

    let shaper = MonospaceShaper::default();
    let layout = fm_editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert!(layout.lines()[0].is_collapsed);
    assert!(matches!(
        &layout.lines()[0].runs[0].kind,
        RunKind::InlineBox(BoxKind::Frontmatter { .. })
    ));

    let without_fm = "# Heading\nBody\n";
    let plain_editor = EditorState::from_text(without_fm);
    assert_eq!(plain_editor.selection().head, 0);
    assert_eq!(plain_editor.text(), without_fm);
}

#[test]
fn obsidian_ux_note_passes_vim_layout_check_and_exposes_hr_and_code_styles() {
    let note = "\
---
tags: [ux]
---
# Heading

> Blockquote line

- [ ] Task one
- Plain bullet

---

```rust
fn main() {}
```

Inline $a + b$ and display:

$$
x + y
$$
";
    let editor = EditorState::from_text(note);
    let shaper = MonospaceShaper::default();
    let layout = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    let content = editor.content().expect("content");
    assert_eq!(
        check_layout(&VimLayoutAdapter::new(&layout), content, editor.document()),
        Ok(())
    );
    assert!(
        layout
            .lines()
            .iter()
            .any(|l| l.block_style.is_thematic_break)
    );
    assert!(layout.lines().iter().any(|l| l.block_style.in_fenced_code));
    assert!(
        layout
            .lines()
            .iter()
            .any(|l| l.block_style.blockquote_depth > 0)
    );
}

#[test]
fn clicking_task_pill_lands_inside_token_and_keeps_checkbox_and_other_pills_rendered() {
    let text = "- [ ] Draft spec @due(2026-12-05) !high #work\nAfter";
    let mut editor = EditorState::from_text(text);
    let shaper = MonospaceShaper::new(10.0, 20.0);

    let title_off = text.find("Draft").expect("title") + 2;
    editor.set_caret(title_off);
    let in_title = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert!(in_title.revealed().is_empty());
    assert!(
        in_title.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    assert_eq!(
        in_title.lines()[0]
            .runs
            .iter()
            .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count(),
        3
    );

    let task_line = &in_title.lines()[0];
    let due_run = task_line
        .runs
        .iter()
        .find(|r| {
            matches!(
                &r.kind,
                RunKind::InlineBox(BoxKind::TaskPill { text }) if text.starts_with("@due")
            )
        })
        .expect("due pill");
    let clicked = editor.hit_test_point(
        &in_title,
        due_run.x + due_run.width * 0.5,
        task_line.y + 10.0,
    );
    assert!(clicked > due_run.range.start && clicked < due_run.range.end);

    editor.set_caret(clicked);
    let revealed = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    assert_eq!(revealed.revealed(), vec![due_run.range.clone()]);
    assert!(
        revealed.lines()[0]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
    );
    assert_eq!(
        revealed.lines()[0]
            .runs
            .iter()
            .filter(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::TaskPill { .. })))
            .count(),
        2
    );
}

#[test]
fn headers_h1_through_h6_and_code_heading_have_zero_displacement_when_clicked() {
    let theme = EditorTheme::default();
    let syntax_lh = theme.line_height_for_style(RunStyle::SyntaxRevealed);
    for level in 1..=6 {
        assert!(
            syntax_lh <= theme.line_height_for_style(RunStyle::Heading(level, Emphasis::NONE)),
            "revealed syntax height must never exceed H{level} line height"
        );
    }

    let text = "\
# H1 title
## H2 title
### H3 title
#### H4 title
##### H5 title
###### H6 title
# `code` heading
Body
";
    let mut editor = EditorState::from_text(text);
    let shaper = MonospaceShaper::new(8.0, 20.0);
    let body_off = text.find("Body").expect("body");
    editor.set_caret(body_off);
    let inactive = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("inactive layout");

    for (line_idx, marker) in [
        (0, "H1 title"),
        (1, "H2 title"),
        (2, "H3 title"),
        (3, "H4 title"),
        (4, "H5 title"),
        (5, "H6 title"),
        (6, "`code`"),
    ] {
        let content_off = text.find(marker).expect("heading content");
        let inactive_line = &inactive.lines()[line_idx];
        let inactive_x = inactive.x_of(content_off) - heading_hang_offset(inactive_line);

        editor.set_caret(content_off);
        let active = editor
            .build_layout(&shaper, LayoutConfig::default())
            .expect("active layout");
        let active_line = &active.lines()[line_idx];
        let active_x = active.x_of(content_off) - heading_hang_offset(active_line);

        assert!(
            (active_x - inactive_x).abs() < 1e-3,
            "heading line {line_idx} shifted horizontally: inactive={inactive_x}, active={active_x}"
        );
        assert!(
            (active_line.height - inactive_line.height).abs() < 1e-3,
            "heading line {line_idx} shifted vertically: inactive={}, active={}",
            inactive_line.height,
            active_line.height
        );
    }
}

fn task_registry() -> CommandRegistry {
    let mut registry = CommandRegistry::new();
    registry.set_today(jiff::civil::date(2026, 12, 13));
    registry
}

#[test]
fn completing_a_repeat_uses_the_date_the_registry_was_given_as_today() {
    let today = jiff::civil::date(2026, 12, 20);
    let mut registry = CommandRegistry::new();
    registry.set_today(today);

    let mut every =
        EditorState::from_text("- [ ] x @sched(2026-12-10) @due(2026-12-10) @every(1w)\n");
    assert!(run_command(&registry, "task.toggle", &mut every).mutated);
    assert_eq!(
        every.text(),
        "- [ ] x @sched(2026-12-24) @due(2026-12-24) @every(1w)\n"
    );
    for token in ["@sched(2026-12-24)", "@due(2026-12-24)"] {
        assert_eq!(
            pill_state(token, today, TaskTone::Active),
            anthology_app::pill::PillState::Rest,
            "{token} after completion on {today}"
        );
    }

    let mut after = EditorState::from_text("- [ ] y @after(1w)\n");
    assert!(run_command(&registry, "task.toggle", &mut after).mutated);
    assert_eq!(after.text(), "- [ ] y @after(1w) @sched(2026-12-27)\n");

    registry.set_today(jiff::civil::date(2026, 12, 25));
    let mut later = EditorState::from_text("- [ ] y @after(1w)\n");
    assert!(run_command(&registry, "task.toggle", &mut later).mutated);
    assert_eq!(later.text(), "- [ ] y @after(1w) @sched(2027-01-01)\n");
}

#[test]
fn completing_a_repeat_without_a_today_fails_loudly_and_edits_nothing() {
    let registry = CommandRegistry::new();
    let text = "- [ ] y @after(1w)\n- [ ] plain\n";
    let mut editor = EditorState::from_text(text);
    editor.set_selection(0, text.len());
    let result = run_command(&registry, "task.toggle", &mut editor);
    assert!(!result.mutated);
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
    assert_eq!(
        editor.status_message(),
        "Cannot complete a repeat: today's date is unknown"
    );

    let mut plain = EditorState::from_text("- [ ] plain\n");
    assert!(run_command(&registry, "task.toggle", &mut plain).mutated);
    assert_eq!(plain.text(), "- [x] plain\n");
}

fn run_command(registry: &CommandRegistry, name: &str, editor: &mut EditorState) -> CommandResult {
    let invocation = Invocation {
        name: CommandName::new(name).expect("command name"),
        count: None,
    };
    registry.execute(&invocation, editor)
}

fn checkbox_hit(editor: &EditorState, line_index: usize) -> Range<usize> {
    let shaper = MonospaceShaper::new(10.0, 20.0);
    let layout = editor
        .build_layout(&shaper, LayoutConfig::default())
        .expect("layout");
    let line = &layout.lines()[line_index];
    let checkbox = line
        .runs
        .iter()
        .find(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. })))
        .expect("checkbox run");
    editor
        .checkbox_range_at_point(&layout, checkbox.x + checkbox.width * 0.5, line.y + 10.0)
        .expect("hit checkbox")
}

fn click_checkbox(
    registry: &CommandRegistry,
    editor: &mut EditorState,
    line_index: usize,
    command: TaskCommand,
) -> CommandResult {
    let hit = checkbox_hit(editor, line_index);
    registry.execute_task_at(command, hit.start, editor)
}

fn selected_text(editor: &EditorState) -> String {
    let selection = editor.selection();
    let low = selection.anchor.min(selection.head);
    let high = selection.anchor.max(selection.head);
    editor.text()[low..high].to_owned()
}

#[test]
fn clicking_checkbox_runs_task_toggle_on_its_line_without_moving_caret_or_selection() {
    let text = "Intro line\n- [ ] Open task\n- [x] Done task @done(2026-12-12)\n- [-] Cancelled task\nTail line\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    let tail = text.find("Tail").expect("tail");
    editor.set_selection(tail, tail + 4);

    assert!(click_checkbox(&registry, &mut editor, 1, TaskCommand::Toggle).mutated);
    assert!(editor.text().contains("- [x] Open task\n"));
    assert_eq!(editor.selection().anchor, tail);
    assert_eq!(editor.selection().head, tail + 4);

    assert!(click_checkbox(&registry, &mut editor, 2, TaskCommand::Toggle).mutated);
    assert!(editor.text().contains("- [ ] Done task\n"));
    assert!(!editor.text().contains("@done"));
    assert_eq!(selected_text(&editor), "Tail");

    assert!(click_checkbox(&registry, &mut editor, 3, TaskCommand::Toggle).mutated);
    assert!(editor.text().contains("- [ ] Cancelled task\n"));
    assert_eq!(selected_text(&editor), "Tail");

    let layout = editor
        .build_layout(&MonospaceShaper::new(10.0, 20.0), LayoutConfig::default())
        .expect("layout");
    assert!(
        layout.lines()[1]
            .runs
            .iter()
            .any(|r| matches!(r.kind, RunKind::InlineBox(BoxKind::Checkbox { .. }))),
        "a clicked task line stays rendered instead of revealing raw syntax"
    );

    assert!(editor.undo());
    assert!(editor.text().contains("- [-] Cancelled task"));
    assert!(editor.undo());
    assert!(editor.text().contains("- [x] Done task @done(2026-12-12)"));
    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn clicking_repeating_task_checkbox_advances_dates_and_stays_open() {
    let text = "Intro\n- [ ] Water plants @every(1w) @sched(2026-12-13)\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_caret(2);

    assert!(click_checkbox(&registry, &mut editor, 1, TaskCommand::Toggle).mutated);
    assert_eq!(
        editor.text(),
        "Intro\n- [ ] Water plants @every(1w) @sched(2026-12-20)\n"
    );
    assert_eq!(editor.selection().head, 2);

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn clicking_repeating_task_past_max_aborts_with_toast_and_no_undo_entry() {
    let text = "Intro\n- [ ] overflow @sched(9999-12-30) @every(1w)\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_caret(2);

    let result = click_checkbox(&registry, &mut editor, 1, TaskCommand::Toggle);
    assert!(!result.mutated);
    assert!(result.applied.is_empty());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
    assert_eq!(editor.status_message(), "Repeat goes past 9999-12-31");
    assert_eq!(editor.selection().head, 2);
}

#[test]
fn clicking_non_task_line_through_task_command_is_a_no_op() {
    let text = "Plain line\n- bullet\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    for offset in [0, text.find("bullet").expect("bullet"), text.len()] {
        let result = registry.execute_task_at(TaskCommand::Toggle, offset, &mut editor);
        assert!(!result.mutated);
        let result = registry.execute_task_at(TaskCommand::Cancel, offset, &mut editor);
        assert!(!result.mutated);
    }
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn cmd_enter_task_toggle_handles_selection_and_ignores_code_and_frontmatter() {
    let text = "\
---
note: - [ ] not a task
---
Plain paragraph
- [ ] First task
- [x] Second task @done(2026-12-12)
- [-] Third task
```markdown
- [ ] Code fence fake task
```
";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);

    for needle in ["Plain", "Code fence", "note:"] {
        editor.set_caret(text.find(needle).expect("needle"));
        assert!(!run_command(&registry, "task.toggle", &mut editor).mutated);
        assert!(!editor.can_undo());
    }

    let first_off = text.find("First").expect("first");
    let third_off = text.find("Third").expect("third");
    editor.set_selection(first_off, third_off + 5);
    assert!(run_command(&registry, "task.toggle", &mut editor).mutated);
    assert!(editor.text().contains("- [x] First task\n"));
    assert!(editor.text().contains("- [ ] Second task\n"));
    assert!(editor.text().contains("- [ ] Third task\n"));
    assert!(editor.text().contains("- [ ] Code fence fake task"));
    assert!(editor.text().contains("note: - [ ] not a task"));

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn cmd_enter_batch_with_task_past_max_aborts_whole_batch_without_undo_entry() {
    let text = "- [ ] normal task\n- [ ] Water plants @every(1w) @sched(2026-12-13)\n- [ ] overflow @sched(9999-12-30) @every(1w)\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_selection(0, text.len());

    let result = run_command(&registry, "task.toggle", &mut editor);
    assert!(!result.mutated);
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
    assert_eq!(editor.status_message(), "Repeat goes past 9999-12-31");
}

#[test]
fn cmd_alt_enter_task_cancel_handles_selection_and_ignores_code_and_frontmatter() {
    let text = "\
---
note: - [ ] not a task
---
Plain paragraph
- [ ] First task
- [x] Second task
- [-] Third task
```markdown
- [ ] Code fence fake task
```
";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);

    for needle in ["Plain", "Code fence", "note:"] {
        editor.set_caret(text.find(needle).expect("needle"));
        assert!(!run_command(&registry, "task.cancel", &mut editor).mutated);
        assert!(!editor.can_undo());
    }

    let first_off = text.find("First").expect("first");
    let third_off = text.find("Third").expect("third");
    editor.set_selection(first_off, third_off + 5);
    assert!(run_command(&registry, "task.cancel", &mut editor).mutated);
    assert!(editor.text().contains("- [-] First task\n"));
    assert!(editor.text().contains("- [-] Second task\n"));
    assert!(editor.text().contains("- [ ] Third task\n"));
    assert!(editor.text().contains("- [ ] Code fence fake task"));
    assert!(editor.text().contains("note: - [ ] not a task"));

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn cmd_alt_enter_task_cancel_never_advances_repeats_and_reopen_clears_done() {
    let text = "\
- [ ] Water plants @every(1w) @sched(2026-12-13)
- [x] Filed taxes @done(2026-12-12)
- [ ] overflow @sched(9999-12-30) @every(1w)
";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_selection(0, text.len());

    assert!(run_command(&registry, "task.cancel", &mut editor).mutated);
    assert_eq!(
        editor.text(),
        "\
- [-] Water plants @every(1w) @sched(2026-12-13)
- [-] Filed taxes
- [-] overflow @sched(9999-12-30) @every(1w)
"
    );
    assert_eq!(editor.status_message(), "Scratch buffer");

    editor.set_selection(0, editor.text().len());
    assert!(run_command(&registry, "task.cancel", &mut editor).mutated);
    assert_eq!(
        editor.text(),
        "\
- [ ] Water plants @every(1w) @sched(2026-12-13)
- [ ] Filed taxes
- [ ] overflow @sched(9999-12-30) @every(1w)
"
    );

    assert!(editor.undo());
    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn alt_clicking_checkbox_runs_task_cancel_on_its_line_and_never_advances_repeats() {
    let text = "\
Top
- [ ] Open item
- [x] Done item @done(2026-12-12)
- [ ] Water plants @every(1w) @sched(2026-12-13)
- [ ] overflow @sched(9999-12-30) @every(1w)
";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_caret(1);

    let layout = editor
        .build_layout(&MonospaceShaper::new(10.0, 20.0), LayoutConfig::default())
        .expect("layout");
    assert!(!layout.lines()[1].block_style.is_cancelled_task);

    assert!(click_checkbox(&registry, &mut editor, 1, TaskCommand::Cancel).mutated);
    assert!(editor.text().contains("- [-] Open item\n"));
    assert_eq!(editor.selection().head, 1);
    let layout = editor
        .build_layout(&MonospaceShaper::new(10.0, 20.0), LayoutConfig::default())
        .expect("layout");
    assert!(layout.lines()[1].block_style.is_cancelled_task);

    assert!(click_checkbox(&registry, &mut editor, 1, TaskCommand::Cancel).mutated);
    assert!(editor.text().contains("- [ ] Open item\n"));

    assert!(click_checkbox(&registry, &mut editor, 2, TaskCommand::Cancel).mutated);
    assert!(editor.text().contains("- [-] Done item\n"));
    assert!(!editor.text().contains("@done"));

    assert!(click_checkbox(&registry, &mut editor, 3, TaskCommand::Cancel).mutated);
    assert!(
        editor
            .text()
            .contains("- [-] Water plants @every(1w) @sched(2026-12-13)\n")
    );

    assert!(click_checkbox(&registry, &mut editor, 4, TaskCommand::Cancel).mutated);
    assert!(
        editor
            .text()
            .contains("- [-] overflow @sched(9999-12-30) @every(1w)\n")
    );
    assert_eq!(editor.status_message(), "Scratch buffer");
    assert_eq!(editor.selection().head, 1);

    for _ in 0..5 {
        assert!(editor.undo());
    }
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn cmd_alt_enter_cancelling_a_done_task_removes_its_done_token_in_one_undo_step() {
    let text = "- [x] a @done(2026-12-12)\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_caret(3);

    assert!(run_command(&registry, "task.cancel", &mut editor).mutated);
    assert_eq!(editor.text(), "- [-] a\n");

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn alt_clicking_a_done_task_cancels_it_and_removes_its_done_token_in_one_undo_step() {
    let text = "Top\n- [x] a @done(2026-12-12)\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_caret(1);

    assert!(click_checkbox(&registry, &mut editor, 1, TaskCommand::Cancel).mutated);
    assert_eq!(editor.text(), "Top\n- [-] a\n");
    assert_eq!(editor.selection().head, 1);

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn cancelling_a_selection_of_open_and_done_tasks_leaves_no_done_token_in_one_undo_step() {
    let text = "- [ ] open one\n- [x] done one @done(2026-12-12) #home\n- [x] @done(2026-12-11) done two\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_selection(0, text.len());

    assert!(run_command(&registry, "task.cancel", &mut editor).mutated);
    assert_eq!(
        editor.text(),
        "- [-] open one\n- [-] done one #home\n- [-] done two\n"
    );
    assert!(!editor.text().contains("@done"));

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

fn completion_texts(editor: &EditorState, completion: &RepeatCompletion) -> (String, Vec<String>) {
    let text = editor.text();
    (
        text[completion.checkbox.clone()].to_owned(),
        completion
            .advanced
            .iter()
            .map(|r| text[r.clone()].to_owned())
            .collect(),
    )
}

#[test]
fn completing_a_repeating_task_reports_its_checkbox_and_advanced_pills_and_toasts_next_date() {
    let text = "Intro\n- [ ] Water plants @every(1w) @sched(2026-12-13) @due(2026-12-14)\n";
    let registry = task_registry();
    for via_click in [true, false] {
        let mut editor = EditorState::from_text(text);
        editor.set_caret(2);
        let result = if via_click {
            click_checkbox(&registry, &mut editor, 1, TaskCommand::Toggle)
        } else {
            editor.set_caret(text.find("Water").expect("water"));
            run_command(&registry, "task.toggle", &mut editor)
        };
        assert!(result.mutated);
        assert_eq!(
            editor.text(),
            "Intro\n- [ ] Water plants @every(1w) @sched(2026-12-20) @due(2026-12-21)\n"
        );
        assert!(!editor.text().contains("[x]"));
        assert_eq!(result.repeat_completions.len(), 1);
        let (checkbox, advanced) = completion_texts(&editor, &result.repeat_completions[0]);
        assert_eq!(checkbox, "[ ]");
        assert_eq!(advanced, ["@sched(2026-12-20)", "@due(2026-12-21)"]);
        assert_eq!(result.repeat_completions[0].next, "2026-12-20");
        assert_eq!(editor.status_message(), "Done · next 2026-12-20");

        assert!(editor.undo());
        assert_eq!(editor.text(), text);
        assert!(!editor.can_undo());
    }
}

#[test]
fn plain_completion_and_aborted_repeat_report_no_repeat_feedback() {
    let registry = task_registry();
    let mut editor = EditorState::from_text("- [ ] plain\n");
    let result = run_command(&registry, "task.toggle", &mut editor);
    assert!(result.mutated);
    assert!(result.repeat_completions.is_empty());
    assert_eq!(editor.status_message(), "Scratch buffer");

    let mut editor = EditorState::from_text("- [ ] overflow @sched(9999-12-30) @every(1w)\n");
    let result = run_command(&registry, "task.toggle", &mut editor);
    assert!(!result.mutated);
    assert!(result.repeat_completions.is_empty());
    assert_eq!(editor.status_message(), "Repeat goes past 9999-12-31");

    let mut editor = EditorState::from_text("- [x] done @every(1w) @sched(2026-12-13)\n");
    let result = run_command(&registry, "task.toggle", &mut editor);
    assert!(result.mutated);
    assert!(result.repeat_completions.is_empty());

    let mut editor = EditorState::from_text("- [ ] cancel me @every(1w) @sched(2026-12-13)\n");
    let result = run_command(&registry, "task.cancel", &mut editor);
    assert!(result.mutated);
    assert!(result.repeat_completions.is_empty());
}

#[test]
fn batch_completing_several_repeating_tasks_reports_each_with_shifted_ranges_and_one_toast() {
    let text = "\
- [ ] first @every(1w)
- [ ] plain one
- [ ] second @every(1d) @sched(2026-12-13)
- [ ] third @after(2w) @due(2026-12-01)
";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_selection(0, text.len());

    let result = run_command(&registry, "task.toggle", &mut editor);
    assert!(result.mutated);
    assert_eq!(
        editor.text(),
        "\
- [ ] first @every(1w) @sched(2026-12-20)
- [x] plain one
- [ ] second @every(1d) @sched(2026-12-14)
- [ ] third @after(2w) @due(2026-12-27)
"
    );
    let texts: Vec<_> = result
        .repeat_completions
        .iter()
        .map(|c| completion_texts(&editor, c))
        .collect();
    assert_eq!(
        texts,
        [
            ("[ ]".to_owned(), vec!["@sched(2026-12-20)".to_owned()]),
            ("[ ]".to_owned(), vec!["@sched(2026-12-14)".to_owned()]),
            ("[ ]".to_owned(), vec!["@due(2026-12-27)".to_owned()]),
        ]
    );
    let lines: Vec<usize> = result
        .repeat_completions
        .iter()
        .map(|c| editor.text()[..c.checkbox.start].matches('\n').count())
        .collect();
    assert_eq!(lines, [0, 2, 3]);
    assert_eq!(editor.status_message(), "Done · 3 tasks advanced");

    assert!(editor.undo());
    assert_eq!(editor.text(), text);
    assert!(!editor.can_undo());
}

#[test]
fn repeat_completion_toast_names_the_next_date_for_one_task_and_a_count_for_many() {
    let one = RepeatCompletion {
        checkbox: 2..5,
        advanced: std::iter::once(10..28).collect(),
        next: "2026-12-20".to_owned(),
    };
    assert_eq!(repeat_completion_toast(&[]), None);
    assert_eq!(
        repeat_completion_toast(std::slice::from_ref(&one)).as_deref(),
        Some("Done · next 2026-12-20")
    );
    assert_eq!(
        repeat_completion_toast(&[one.clone(), one]).as_deref(),
        Some("Done · 2 tasks advanced")
    );
}

#[test]
fn completion_feedback_holds_done_and_flash_for_600_ms_and_ends_on_any_later_edit() {
    let registry = task_registry();
    let text = "- [ ] Water @every(1w) @sched(2026-12-13)\n- [ ] other\n";
    let mut editor = EditorState::from_text(text);
    editor.set_caret(text.len());
    let result = registry.execute_task_at(TaskCommand::Toggle, 0, &mut editor);
    let completion = result.repeat_completions[0].clone();
    let other_checkbox = text.rfind("[ ]").expect("other");
    let t0 = Instant::now();
    let ms = Duration::from_millis;

    assert!(CompletionFeedback::start(Vec::new(), editor.edit_stamp(), t0).is_none());
    let feedback = CompletionFeedback::start(result.repeat_completions, editor.edit_stamp(), t0)
        .expect("feedback");
    let stamp = editor.edit_stamp();
    for at in [0, 300, 599] {
        assert!(feedback.shows_done(&completion.checkbox, stamp, t0 + ms(at)));
        assert!(feedback.flashes(&completion.advanced[0], stamp, t0 + ms(at)));
    }
    assert!(!feedback.shows_done(&(other_checkbox..other_checkbox + 3), stamp, t0));
    assert!(!feedback.flashes(&(0..3), stamp, t0));
    assert!(!feedback.shows_done(&completion.checkbox, stamp, t0 + ms(600)));
    assert!(!feedback.flashes(&completion.advanced[0], stamp, t0 + ms(600)));
    assert_eq!(feedback.deadline(), t0 + ms(600));

    editor.set_caret(3);
    assert_eq!(editor.edit_stamp(), stamp);
    assert!(feedback.shows_done(&completion.checkbox, editor.edit_stamp(), t0 + ms(100)));
    editor.set_caret(editor.text().len());
    assert!(editor.insert_text("x"));
    assert!(!editor.text().contains("[x]"));
    assert!(!feedback.is_live(editor.edit_stamp(), t0 + ms(100)));
}

#[test]
fn edit_stamp_differs_between_buffers_with_equal_revisions() {
    let a = EditorState::from_text("same");
    let b = EditorState::from_text("same");
    assert_ne!(a.edit_stamp(), b.edit_stamp());
    assert_eq!(a.edit_stamp(), a.edit_stamp());
}

#[test]
fn toast_restores_the_previous_status_only_after_it_expires_and_only_if_still_shown() {
    let t0 = Instant::now();
    let toast = Toast::show(
        "Done · next 2026-12-20".to_owned(),
        "Scratch buffer".to_owned(),
        t0,
    );
    assert!(!toast.is_expired(t0 + Duration::from_millis(2499)));
    assert!(toast.is_expired(t0 + Duration::from_millis(2500)));
    assert_eq!(
        toast.restore_message("Done · next 2026-12-20"),
        Some("Scratch buffer")
    );
    assert_eq!(toast.restore_message("Saved"), None);
}

struct ToastHarness {
    registry: CommandRegistry,
    editor: EditorState,
    toast: Option<Toast>,
}

impl ToastHarness {
    fn new(text: &str) -> Self {
        let mut editor = EditorState::from_text(text);
        editor.set_status_message("Scratch buffer");
        Self {
            registry: task_registry(),
            editor,
            toast: None,
        }
    }

    fn complete(&mut self, needle: &str, now: Instant) {
        let previous = self.editor.status_message().to_owned();
        let at = self.editor.text().find(needle).expect("task");
        let result = self
            .registry
            .execute_task_at(TaskCommand::Toggle, at, &mut self.editor);
        assert_eq!(result.repeat_completions.len(), 1, "{needle} repeats");
        let current = self.editor.status_message().to_owned();
        self.toast = Toast::after_completion(self.toast.take(), current, previous, now);
    }

    fn tick(&mut self, now: Instant) -> &str {
        if let Some(restore) =
            Toast::take_expired_restore(&mut self.toast, self.editor.status_message(), now)
        {
            self.editor.set_status_message(restore);
        }
        self.editor.status_message()
    }
}

#[test]
fn back_to_back_repeat_completions_keep_the_original_status_and_last_the_full_window_from_the_last()
{
    let ms = Duration::from_millis;
    let cases = [
        (
            "- [ ] Water @every(1w) @sched(2026-12-13)\n- [ ] Feed @every(2w) @sched(2026-12-13)\n",
            "Done · next 2026-12-20",
            "Done · next 2026-12-27",
        ),
        (
            "- [ ] Water @every(1w) @sched(2026-12-13)\n- [ ] Feed @every(1w) @sched(2026-12-13)\n",
            "Done · next 2026-12-20",
            "Done · next 2026-12-20",
        ),
    ];
    for (text, first, second) in cases {
        for gap in [1, 1000, 2499] {
            let t0 = Instant::now();
            let t1 = t0 + ms(gap);
            let mut h = ToastHarness::new(text);
            h.complete("Water", t0);
            assert_eq!(h.tick(t0), first);
            h.complete("Feed", t1);
            assert_eq!(h.tick(t1), second);
            assert_eq!(h.tick(t0 + ms(2500)), second, "{second} after {gap} ms");
            assert_eq!(h.tick(t1 + ms(2499)), second, "{second} after {gap} ms");
            assert_eq!(
                h.tick(t1 + ms(2500)),
                "Scratch buffer",
                "{second} after {gap} ms"
            );
            assert!(h.toast.is_none());
        }

        let t0 = Instant::now();
        let mut h = ToastHarness::new(text);
        h.complete("Water", t0);
        h.complete("Feed", t0 + ms(2600));
        assert_eq!(h.tick(t0 + ms(2600)), second);
        assert_eq!(h.tick(t0 + ms(5100)), "Scratch buffer");

        let mut h = ToastHarness::new(text);
        h.complete("Water", t0);
        assert_eq!(h.tick(t0 + ms(2500)), "Scratch buffer");
        h.complete("Feed", t0 + ms(2600));
        assert_eq!(h.tick(t0 + ms(5100)), "Scratch buffer");

        let mut h = ToastHarness::new(text);
        h.complete("Water", t0);
        h.editor.set_status_message("Saved");
        h.complete("Feed", t0 + ms(1000));
        assert_eq!(h.tick(t0 + ms(3500)), "Saved");
    }
}

fn line_tones(editor: &EditorState) -> Vec<TaskTone> {
    editor
        .build_layout(&MonospaceShaper::new(10.0, 20.0), LayoutConfig::default())
        .expect("layout")
        .lines()
        .iter()
        .map(|l| TaskTone::of(&l.block_style))
        .collect()
}

#[test]
fn done_and_cancelled_lines_are_struck_with_their_own_text_colours_and_plain_pills() {
    let text = "- [ ] open !high @due(2026-12-01)\n- [x] done !high @due(2026-12-01) #home\n- [-] gone !high #home\nPlain\n";
    let mut editor = EditorState::from_text(text);
    editor.set_caret(text.len());
    let tones = line_tones(&editor);
    assert_eq!(
        tones[..4],
        [
            TaskTone::Active,
            TaskTone::Done,
            TaskTone::Cancelled,
            TaskTone::Active
        ]
    );
    editor.set_caret(text.find("done").expect("done"));
    assert_eq!(line_tones(&editor)[1], TaskTone::Done);
    editor.set_caret(text.find("gone").expect("gone"));
    assert_eq!(line_tones(&editor)[2], TaskTone::Cancelled);

    let theme = EditorTheme::default();
    assert!(!TaskTone::Active.is_struck());
    assert!(TaskTone::Done.is_struck());
    assert!(TaskTone::Cancelled.is_struck());
    assert_eq!(theme.struck_text_color(TaskTone::Active), None);
    assert_eq!(
        theme.struck_text_color(TaskTone::Done),
        Some(theme.text_secondary)
    );
    assert_eq!(
        theme.struck_text_color(TaskTone::Cancelled),
        Some(theme.text_muted)
    );

    let today = jiff::civil::date(2026, 12, 13);
    let look = |token: &str, tone| theme.pill_look(pill_state(token, today, tone));
    assert_eq!(look("!high", TaskTone::Active).text, theme.warning);
    assert_ne!(theme.warning, theme.danger);
    assert_eq!(
        look("!high", TaskTone::Active).text,
        theme.pill_part_color(anthology_app::shaper::PillPart::HighPriority)
    );
    for tone in [TaskTone::Done, TaskTone::Cancelled] {
        assert_eq!(look("!high", tone).text, theme.pill_text);
        assert_eq!(
            look("@due(2026-12-01)", tone),
            look("@due(2026-12-20)", TaskTone::Active)
        );
        assert_eq!(look("#home", tone), look("#home", TaskTone::Active));
    }
}

#[test]
fn repeat_completion_keeps_the_task_line_unstruck() {
    let text = "- [ ] Water @every(1w) @sched(2026-12-13)\nTail\n";
    let registry = task_registry();
    let mut editor = EditorState::from_text(text);
    editor.set_caret(text.len());
    let result = registry.execute_task_at(TaskCommand::Toggle, 0, &mut editor);
    assert_eq!(result.repeat_completions.len(), 1);
    assert_eq!(line_tones(&editor)[0], TaskTone::Active);
}

struct PillTestShaper;

const PILL_TEST_RAW_W: f32 = 10.0;
const PILL_TEST_LABEL_W: f32 = 7.0;

impl anthology_layout::TextShaper for PillTestShaper {
    fn measure_grapheme(&self, cluster: &str, style: RunStyle) -> f32 {
        match (cluster, style) {
            ("" | "\n" | "\r\n", _) => 0.0,
            (_, RunStyle::PillToken) => PILL_TEST_LABEL_W,
            _ => PILL_TEST_RAW_W,
        }
    }

    fn line_metrics(&self, _style: RunStyle) -> anthology_layout::LineMetrics {
        anthology_layout::LineMetrics::new(20.0, 16.0, 4.0)
    }

    fn measure_box(&self, kind: anthology_layout::InlineBoxKind<'_>) -> anthology_layout::BoxSize {
        let size = |w: f32| anthology_layout::BoxSize::new(w, 20.0);
        match kind {
            anthology_layout::InlineBoxKind::TaskPill { text } => {
                size(anthology_app::shaper::pill_footprint_width(
                    text.chars().count() as f32 * PILL_TEST_LABEL_W,
                ))
            }
            anthology_layout::InlineBoxKind::Checkbox { .. } => size(5.0 * PILL_TEST_RAW_W),
            _ => size(100.0),
        }
    }
}

#[test]
fn adjacent_short_and_long_pills_have_uniform_padding_and_equal_gaps_in_both_states() {
    use anthology_app::shaper::{
        PILL_MARGIN_X, PILL_PADDING_X, pill_footprint_width, pill_geometry,
    };

    let text = "- [ ] x !med #a @due(2026-12-05) @every(2w) tail\nAfter\n";
    let tokens = ["!med", "#a", "@due(2026-12-05)", "@every(2w)"];
    let mut editor = EditorState::from_text(text);
    editor.set_caret(text.len());
    let inactive = editor
        .build_layout(&PillTestShaper, LayoutConfig::default())
        .expect("layout");
    let pills: Vec<_> = inactive.lines()[0]
        .runs
        .iter()
        .filter_map(|run| match &run.kind {
            RunKind::InlineBox(BoxKind::TaskPill { text }) => {
                Some((text.clone(), run.x, run.width, run.range.clone()))
            }
            _ => None,
        })
        .collect();
    let names: Vec<&str> = pills.iter().map(|p| p.0.as_str()).collect();
    assert_eq!(names, tokens);

    let boxes: Vec<_> = pills
        .iter()
        .map(|(name, x, w, _)| {
            let label_w = name.chars().count() as f32 * PILL_TEST_LABEL_W;
            assert_eq!(*w, pill_footprint_width(label_w), "{name} slot");
            let g = pill_geometry(*x, *w);
            assert_eq!(g.box_x, x + PILL_MARGIN_X, "{name} box start");
            assert_eq!(g.box_x + g.box_w, x + w - PILL_MARGIN_X, "{name} box end");
            assert_eq!(g.label_x - g.box_x, PILL_PADDING_X, "{name} left padding");
            assert_eq!(
                g.box_x + g.box_w - (g.label_x + label_w),
                PILL_PADDING_X,
                "{name} right padding"
            );
            (g.box_x, g.box_x + g.box_w, g.label_x)
        })
        .collect();
    for pair in boxes.windows(2) {
        assert_eq!(pair[1].0 - pair[0].1, 2.0 * PILL_MARGIN_X + PILL_TEST_RAW_W);
    }
    let tail = text.find(" tail").expect("tail");
    assert_eq!(inactive.x_of(tail) - boxes[3].1, PILL_MARGIN_X);

    for ((name, _, _, range), (_, _, label_x)) in pills.iter().zip(&boxes) {
        editor.set_caret(range.start + 1);
        let active = editor
            .build_layout(&PillTestShaper, LayoutConfig::default())
            .expect("layout");
        assert_eq!(
            active.x_of(range.start),
            *label_x,
            "{name} raw text starts at the label"
        );
        assert_eq!(
            active.x_of(tail + 1),
            inactive.x_of(tail + 1),
            "{name} keeps later text in place"
        );
        let tail_run = |layout: &anthology_layout::Layout| {
            layout.lines()[0]
                .runs
                .iter()
                .find(|r| r.range.start == tail)
                .map(|r| r.x)
        };
        assert_eq!(tail_run(&active), tail_run(&inactive), "{name} tail run x");
    }
    let last = &pills[3];
    editor.set_caret(last.3.start + 1);
    let active = editor
        .build_layout(&PillTestShaper, LayoutConfig::default())
        .expect("layout");
    let label_w = last.0.chars().count() as f32 * PILL_TEST_LABEL_W;
    assert_eq!(active.x_of(last.3.end), boxes[3].2 + label_w);
}

#[test]
fn wrapped_task_continuation_indents_to_task_text_start_and_hit_tests_accurately() {
    let text = "- [ ] Ship the release checklist with trailing metadata #release !high @due(2026-12-20)\nPlain\n";
    let mut editor = EditorState::from_text(text);
    let plain_off = text.find("Plain").expect("plain");
    editor.set_caret(plain_off);

    let shaper = MonospaceShaper::new(8.0, 20.0);
    let layout = editor
        .build_layout(
            &shaper,
            LayoutConfig {
                max_width: Some(260.0),
                viewport_height: 400.0,
            },
        )
        .expect("layout");

    let task_lines: Vec<_> = layout
        .lines()
        .iter()
        .filter(|line| line.logical_line == 0)
        .collect();
    assert!(
        task_lines.len() >= 2,
        "expected task line to wrap into 2+ visual lines, got {}",
        task_lines.len()
    );

    let ship_off = text.find("Ship").expect("Ship");
    let task_text_x = layout.x_of(ship_off);
    assert!(
        task_text_x >= 40.0,
        "expected task text start after checkbox + space, got {task_text_x}"
    );

    for (sub_idx, cont_line) in task_lines.iter().enumerate().skip(1) {
        let first_run = cont_line.runs.first().expect("continuation run");
        assert!(
            (first_run.x - task_text_x).abs() < 1e-3,
            "sub-line {sub_idx} run.x={} != task_text_x={task_text_x}",
            first_run.x
        );
        let first_stop = cont_line.stops.first().expect("continuation stop");
        assert!(
            (first_stop.x - task_text_x).abs() < 1e-3,
            "sub-line {sub_idx} stop.x={} != task_text_x={task_text_x}",
            first_stop.x
        );
        assert!(
            (layout.x_of(cont_line.range.start) - task_text_x).abs() < 1e-3,
            "sub-line {sub_idx} x_of(start) != task_text_x"
        );
    }

    let cont = task_lines[1];
    let cont_mid_y = cont.y + cont.height * 0.5;
    let margin_hit = editor.hit_test_point(&layout, 2.0, cont_mid_y);
    assert_eq!(margin_hit, cont.range.start);

    let target_stop = cont
        .stops
        .iter()
        .find(|s| s.offset > cont.range.start && s.x > task_text_x + 12.0)
        .expect("interior stop on continuation line");
    let hit = editor.hit_test_point(&layout, target_stop.x, cont_mid_y);
    assert_eq!(hit, target_stop.offset);
}
