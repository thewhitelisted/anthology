use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

use anthology_app::agenda_panel::AGENDA_FOOTER_HINTS;
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    CommandRegistry, DatePopoverKind, DatePopoverPreview, DatePopoverState, EditorState,
    EditorView, TaskCommand, WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys,
};
use anthology_vault::agenda_index::{Action, TaskDate, VaultPath};
use anthology_vault::dates::parse_interval;
use anthology_vault::writeback::{Request, body_of, run, stored_at};
use anthology_vim::{CommandName, Invocation};
use gpui::{
    AppContext, Entity, EntityInputHandler, Modifiers, Pixels, Point, TestAppContext,
    VisualContext, VisualTestContext, point, px, size,
};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

struct Opened<'a> {
    _dir: tempfile::TempDir,
    workspace: Entity<WorkspaceView>,
    editor: Entity<EditorView>,
    cx: &'a mut VisualTestContext,
}

fn open<'a>(cx: &'a mut TestAppContext, body: &str) -> Opened<'a> {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("note.md");
    fs::write(&path, body).expect("write note");
    let vault = DiskVault::open(dir.path()).expect("open vault");
    let initial = EditorState::open_file(&path).expect("open note");
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let mut view = WorkspaceView::new(
            Some(Box::new(vault) as Box<dyn VaultSource>),
            Some(initial),
            None,
            window,
            cx,
        );
        view.set_today(TODAY);
        view.sync_today_to_editors(cx);
        view.focus_current(window, cx);
        view
    });
    cx.update(|window, _| window.activate_window());
    cx.simulate_window_resize(cx.window_handle(), size(px(1000.0), px(800.0)));
    cx.run_until_parked();
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor");
    Opened {
        _dir: dir,
        workspace,
        editor,
        cx,
    }
}

impl Opened<'_> {
    fn text(&mut self) -> String {
        self.editor
            .read_with(self.cx, |ed, _| ed.note().text().text())
    }

    fn caret(&mut self) -> usize {
        self.editor
            .read_with(self.cx, |ed, _| ed.note().text().cursor_offset())
    }

    fn popover_open(&mut self) -> bool {
        self.editor
            .read_with(self.cx, |ed, _| ed.inline_date_popover().is_some())
    }

    fn jump_after(&mut self, needle: &str) {
        let at = self.text().find(needle).expect("needle") + needle.len();
        self.editor.update(self.cx, |ed, cx| {
            ed.jump_to_offset(at, cx);
        });
        self.cx.run_until_parked();
    }

    fn keys(&mut self, keys: &str) {
        self.cx.simulate_keystrokes(keys);
        self.cx.run_until_parked();
    }

    fn type_text(&mut self, text: &str) {
        let editor = self.editor.clone();
        for ch in text.chars() {
            let typed = ch.to_string();
            self.cx
                .update_window(self.cx.window_handle(), |_, window, app| {
                    editor.update(app, |ed, cx| {
                        ed.replace_text_in_range(None, &typed, window, cx);
                    });
                })
                .expect("window");
            self.cx.run_until_parked();
        }
    }

    fn point_at(&mut self, needle: &str) -> Point<Pixels> {
        let offset = self.text().find(needle).expect("needle");
        self.editor.read_with(self.cx, |ed, _| {
            let bounds = ed.last_bounds().expect("bounds");
            let layout = ed.last_layout().expect("layout");
            let line = layout.visual_line_layout_at(offset);
            let x = layout.x_of(offset) + ed.content_left_offset() + 6.0;
            let y = line.y - ed.note().text().scroll_y() + line.height * 0.5;
            point(bounds.left() + px(x), bounds.top() + px(y))
        })
    }

    fn click_pill(&mut self, token: &str) {
        let at = self.point_at(token);
        self.cx.simulate_click(at, Modifiers::none());
        self.cx.run_until_parked();
        assert!(self.popover_open(), "clicking {token} opens its popover");
    }

    fn set_task_date(&mut self, after: &str) {
        self.jump_after(after);
        self.editor
            .update(self.cx, |ed, cx| ed.open_date_popover(cx));
        self.cx.run_until_parked();
    }

    fn select_agenda_task(&mut self) {
        let (workspace, cx) = (self.workspace.clone(), &mut *self.cx);
        workspace.update_in(cx, |ws, window, cx| ws.toggle_agenda(window, cx));
        cx.run_until_parked();
        let found = (0..6).any(|_| {
            let on_task = workspace.read_with(cx, |ws, _| {
                ws.agenda_state()
                    .is_some_and(|a| a.selected_task().is_some())
            });
            if !on_task {
                cx.simulate_keystrokes("right down");
                cx.run_until_parked();
            }
            on_task
        });
        assert!(found);
    }

    fn toast(&mut self) -> Option<String> {
        self.workspace
            .read_with(self.cx, |ws, _| ws.toast_message().map(str::to_owned))
    }

    fn redraw(&mut self) {
        self.cx.update(|window, _| window.refresh());
        self.cx.run_until_parked();
    }

    fn click_day(&mut self, day: &'static str) {
        self.redraw();
        let at = self.cx.debug_bounds(day).expect("day").center();
        self.cx.simulate_click(at, Modifiers::none());
        self.cx.run_until_parked();
        assert!(!self.popover_open());
    }

    fn replace_query(&mut self, query: &str) {
        self.keys("cmd-a");
        self.type_text(query);
        assert_eq!(
            self.editor.read_with(self.cx, |ed, _| ed
                .inline_popover_date_query()
                .map(str::to_owned)),
            Some(query.to_owned())
        );
    }
}

fn token_state(raw: &str, sched: Option<Date>) -> DatePopoverState {
    DatePopoverState::for_token(0..raw.len(), raw, TODAY, sched)
}

#[test]
fn repeat_kind_reads_a_bare_interval_or_weekday_as_a_repeat() {
    for (query, expected) in [
        ("2w", "@every(2w) @sched(2026-12-15)"),
        ("mon", "@every(1w) @sched(2026-12-21)"),
        ("every 3d", "@every(3d) @sched(2026-12-15)"),
        ("after 1m", "@after(1m)"),
    ] {
        let mut pop = DatePopoverState::for_inline_at(0, TODAY, None);
        pop.set_kind(DatePopoverKind::Repeat);
        pop.set_query(query);
        assert_eq!(pop.canonical_token().as_deref(), Some(expected), "{query}");
    }
}

#[test]
fn repeat_kind_never_writes_a_plain_date() {
    for query in ["tomorrow", "2026-12-20", "+3d", "dec 5"] {
        let mut pop = DatePopoverState::for_inline_at(0, TODAY, None);
        pop.set_kind(DatePopoverKind::Repeat);
        pop.set_query(query);
        assert!(
            matches!(pop.preview(), DatePopoverPreview::Invalid { .. }),
            "{query}: {:?}",
            pop.preview()
        );
    }
}

#[test]
fn an_unchanged_repeat_keeps_its_exact_token() {
    for interval in ["1d", "2d", "1w", "2w", "1m", "3m", "1y", "52w", "100y"] {
        assert!(parse_interval(interval).is_ok(), "{interval}");
        for name in ["every", "after"] {
            let raw = format!("@{name}({interval})");
            for sched in [None, Some(date(2026, 12, 31)), Some(date(2028, 2, 29))] {
                assert_eq!(
                    token_state(&raw, sched).canonical_token().as_deref(),
                    Some(raw.as_str()),
                    "{raw} with {sched:?}"
                );
            }
        }
    }
}

#[test]
fn picking_a_day_keeps_the_repeat() {
    for (raw, sched) in [
        ("@every(2w)", None),
        ("@every(2w)", Some(date(2026, 12, 20))),
        ("@after(1m)", None),
    ] {
        let mut pop = token_state(raw, sched);
        pop.select_date(date(2027, 1, 31));
        assert_eq!(pop.effective_kind(), DatePopoverKind::Repeat);
        assert_eq!(pop.selected_date(), Some(date(2027, 1, 31)));
        assert_eq!(
            pop.canonical_token(),
            Some(format!("{raw} @sched(2027-01-31)"))
        );
    }
}

#[test]
fn typing_after_picking_a_day_drops_the_pick() {
    let mut pop = token_state("@every(2w)", None);
    pop.select_date(date(2027, 1, 31));
    pop.set_query("every mon");
    assert_eq!(
        pop.canonical_token().as_deref(),
        Some("@every(1w) @sched(2026-12-21)")
    );
}

#[test]
fn an_invalid_repeat_offers_no_dates() {
    for raw in ["@every(0w)", "@after(x)", "@every()"] {
        let pop = token_state(raw, None);
        assert!(matches!(pop.preview(), DatePopoverPreview::Invalid { .. }));
        assert_eq!(pop.suggestions(), Vec::new(), "{raw}");
    }
}

#[gpui::test]
fn confirming_an_unchanged_repeat_pill_leaves_the_note_alone(cx: &mut TestAppContext) {
    let body = "# Note\n\n- [ ] Café @every(1w)\n\t- [ ] 日本 @after(2m) @due(2027-01-31)\n";
    let mut note = open(cx, body);
    for token in ["@every(1w)", "@after(2m)"] {
        note.click_pill(token);
        note.keys("enter");
        assert_eq!(note.text(), body);
        assert!(!note.popover_open());
    }
}

#[gpui::test]
fn every_weekday_moves_the_existing_sched_in_one_undo_step(cx: &mut TestAppContext) {
    for (body, expected) in [
        (
            "# Note\r\n\r\n- [ ] Café @sched(2026-12-20) @every(2w) !high\r\n",
            "# Note\r\n\r\n- [ ] Café @sched(2026-12-21) @every(1w) !high\r\n",
        ),
        (
            "# Note\n\n- [ ] a\n  - [ ] 日本 @every(2w) text @sched(2026-12-20)\n",
            "# Note\n\n- [ ] a\n  - [ ] 日本 @every(1w) text @sched(2026-12-21)\n",
        ),
    ] {
        let mut note = open(cx, body);
        note.click_pill("@every(2w)");
        note.replace_query("every mon");
        note.keys("enter");
        assert_eq!(note.text(), expected);
        let after_token = expected.find("@every(1w)").expect("token") + "@every(1w)".len();
        assert_eq!(note.caret(), after_token);
        note.keys("cmd-z");
        assert_eq!(note.text(), body);
    }
}

#[gpui::test]
fn typed_every_weekday_moves_the_existing_sched(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run  @sched(2026-12-20)\n");
    note.jump_after("Run ");
    note.type_text("@every mon");
    note.keys("enter");
    assert_eq!(
        note.text(),
        "# Note\n\n- [ ] Run @every(1w) @sched(2026-12-21)\n"
    );
}

#[gpui::test]
fn turning_a_sched_pill_into_a_repeat_keeps_its_date(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run @sched(2026-12-20)\n");
    note.click_pill("@sched(2026-12-20)");
    note.replace_query("every 2w");
    note.keys("enter");
    assert_eq!(
        note.text(),
        "# Note\n\n- [ ] Run @every(2w) @sched(2026-12-20)\n"
    );
}

#[gpui::test]
fn a_popover_never_writes_over_text_that_changed_beneath_it(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run @every(2w) soon\n");
    note.jump_after("# Note");
    note.type_text(" abcdefgh");
    note.click_pill("@every(2w)");
    note.keys("cmd-z");
    let before = note.text();
    if note.popover_open() {
        note.replace_query("every 3w");
    }
    note.keys("enter");
    let after = note.text();
    assert!(
        after.contains("- [ ] Run @every("),
        "{before:?} -> {after:?}"
    );
    assert!(after.contains(") soon\n"), "{before:?} -> {after:?}");
}

#[gpui::test]
fn a_hand_typed_token_closes_the_popover(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run \n");
    note.jump_after("Run ");
    note.type_text("@every(2w)");
    assert_eq!(note.text(), "# Note\n\n- [ ] Run @every(2w)\n");
    assert!(!note.popover_open());
    note.keys("enter");
    assert!(
        note.text()
            .starts_with("# Note\n\n- [ ] Run @every(2w)\n- [ ] "),
        "{:?}",
        note.text()
    );
}

#[gpui::test]
fn setting_a_date_never_splits_a_word(cx: &mut TestAppContext) {
    for (body, after, query, expected) in [
        (
            "# Note\n\n- [ ] Run fast\n",
            "- [ ] Ru",
            "every 2w",
            "# Note\n\n- [ ] Run fast @every(2w) @sched(2026-12-15)\n",
        ),
        (
            "# Note\n\n- [ ] Run fast  \n",
            "- [ ] Ru",
            "tomorrow",
            "# Note\n\n- [ ] Run fast @sched(2026-12-16)  \n",
        ),
        (
            "# Note\n\n- [ ] 日本 `b\n  c` d\n",
            "- [ ] ",
            "tomorrow",
            "# Note\n\n- [ ] @sched(2026-12-16) 日本 `b\n  c` d\n",
        ),
        (
            "# Note\n\nplain café words\n",
            "plain ca",
            "tomorrow",
            "# Note\n\nplain café @sched(2026-12-16) words\n",
        ),
        (
            "# Note\n\nplain words\n",
            "plain ",
            "tomorrow",
            "# Note\n\nplain words @sched(2026-12-16)\n",
        ),
    ] {
        let mut note = open(cx, body);
        note.set_task_date(after);
        note.type_text(query);
        note.keys("enter");
        assert_eq!(note.text(), expected);
        note.keys("cmd-z");
        assert_eq!(note.text(), body);
    }
}

#[gpui::test]
fn setting_a_date_in_vim_normal_mode_leaves_the_word_whole(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run\n");
    note.editor
        .update(note.cx, |ed, cx| ed.set_vim_enabled(true, cx));
    note.set_task_date("- [ ] Ru");
    note.keys("t o m o r r o w enter");
    assert_eq!(note.text(), "# Note\n\n- [ ] Run @sched(2026-12-16)\n");
}

#[gpui::test]
fn setting_a_date_on_a_finished_task_says_why_not(cx: &mut TestAppContext) {
    let body = "# Note\n\n- [x] Run\n";
    let mut note = open(cx, body);
    note.set_task_date("Run");
    assert!(!note.popover_open());
    assert_eq!(note.text(), body);
    let message = note.editor.read_with(note.cx, |ed, _| {
        ed.note().text().status_message().to_owned()
    });
    assert_eq!(message, "the task is not an open task on the Agenda");
}

#[gpui::test]
fn a_typed_date_replaces_the_one_that_counts(cx: &mut TestAppContext) {
    for (body, after, typed, expected) in [
        (
            "# Note\n\n- [ ] Run @sched(2026-12-20)\n",
            "@sched(2026-12-20)",
            " @tomorrow",
            "# Note\n\n- [ ] Run @sched(2026-12-16)\n",
        ),
        (
            "# Note\r\n\r\n- [ ] 日本  end @sched(2026-12-20) !high\r\n",
            "日本 ",
            "@tomorrow",
            "# Note\r\n\r\n- [ ] 日本 end @sched(2026-12-16) !high\r\n",
        ),
    ] {
        let mut note = open(cx, body);
        note.jump_after(after);
        note.type_text(typed);
        assert!(note.popover_open());
        let typed_text = note.text();
        note.keys("enter");
        assert_eq!(note.text(), expected);
        note.keys("cmd-z");
        assert_eq!(note.text(), typed_text);
    }
}

#[gpui::test]
fn setting_a_date_replaces_the_one_that_counts(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run @sched(2026-12-20) @every(1w)\n");
    note.set_task_date("@every(1w)");
    note.type_text("tomorrow");
    note.keys("enter");
    assert_eq!(
        note.text(),
        "# Note\n\n- [ ] Run @sched(2026-12-16) @every(1w)\n"
    );
}

#[gpui::test]
fn a_day_picked_on_an_empty_repeat_replaces_the_sched(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run  @sched(2026-12-20)\n");
    note.jump_after("Run ");
    note.type_text("@");
    note.keys("tab tab");
    assert_eq!(
        note.editor
            .read_with(note.cx, |ed, _| ed.inline_popover_date_kind()),
        Some(DatePopoverKind::Repeat)
    );
    note.click_day("date-day-24");
    assert_eq!(note.text(), "# Note\n\n- [ ] Run @sched(2026-12-24)\n");
}

#[gpui::test]
fn clicking_an_invalid_token_opens_it_with_its_raw_argument(cx: &mut TestAppContext) {
    for (token, kind, query) in [
        ("@every(0w)", DatePopoverKind::Repeat, "every 0w"),
        ("@sched(fri)", DatePopoverKind::Scheduled, "fri"),
        ("@due(2026-02-30)", DatePopoverKind::Due, "2026-02-30"),
    ] {
        let mut note = open(cx, &format!("# Note\n\n- [ ] Run **{token}** soon\n"));
        note.click_pill(token);
        let (found_kind, found_query) = note.editor.read_with(note.cx, |ed, _| {
            (
                ed.inline_popover_date_kind(),
                ed.inline_popover_date_query().map(str::to_owned),
            )
        });
        assert_eq!(found_kind, Some(kind));
        assert_eq!(found_query.as_deref(), Some(query));
    }
    let mut note = open(cx, "# Note\n\n- [ ] Run @sched(fri) soon\n");
    note.click_pill("@sched(fri)");
    note.keys("enter");
    assert_eq!(note.text(), "# Note\n\n- [ ] Run @sched(2026-12-18) soon\n");
    let mut note = open(cx, "# Note\n\n- [ ] Run @done(x) soon\n");
    let at = note.point_at("@done(x)");
    note.cx.simulate_click(at, Modifiers::none());
    note.cx.run_until_parked();
    assert!(!note.popover_open());
}

#[gpui::test]
fn backspace_in_the_empty_field_removes_the_token(cx: &mut TestAppContext) {
    for (body, token, expected) in [
        (
            "# Note\r\n\r\n- [ ] Café @sched(2026-12-20) !high\r\n",
            "@sched(2026-12-20)",
            "# Note\r\n\r\n- [ ] Café !high\r\n",
        ),
        (
            "# Note\n\n- [ ] Run @every(0w)\n",
            "@every(0w)",
            "# Note\n\n- [ ] Run\n",
        ),
    ] {
        let mut note = open(cx, body);
        note.click_pill(token);
        note.keys("cmd-a backspace");
        assert_eq!(note.text(), body);
        assert!(note.popover_open());
        note.keys("backspace");
        assert_eq!(note.text(), expected);
        assert!(!note.popover_open());
        note.keys("cmd-z");
        assert_eq!(note.text(), body);
    }
    let body = "# Note\n\n- [ ] Run\n";
    let mut note = open(cx, body);
    note.set_task_date("Run");
    note.keys("backspace");
    assert!(note.popover_open());
    assert_eq!(note.text(), body);
}

#[test]
fn a_weekday_repeat_moves_the_sched_however_it_is_spaced() {
    for query in ["every mon", "every\u{00A0}mon", " EVERY  Monday "] {
        let mut pop = token_state("@every(2w)", Some(date(2026, 12, 20)));
        pop.set_query(query);
        assert_eq!(
            pop.write().and_then(|write| write.moved_sched),
            Some(date(2026, 12, 21)),
            "{query:?}"
        );
    }
}

#[test]
fn a_picked_day_replaces_an_unreadable_repeat() {
    let mut pop = token_state("@every(0w)", None);
    pop.select_date(date(2026, 12, 24));
    assert_eq!(pop.effective_kind(), DatePopoverKind::Scheduled);
    assert_eq!(pop.canonical_token().as_deref(), Some("@sched(2026-12-24)"));
}

#[test]
fn a_repeat_shows_the_sched_it_keeps() {
    let pop = token_state("@every(2w)", Some(date(2026, 12, 20)));
    assert_eq!(pop.selected_date(), Some(date(2026, 12, 20)));
}

#[gpui::test]
fn a_second_sched_turned_into_a_repeat_leaves_the_first(cx: &mut TestAppContext) {
    let mut note = open(
        cx,
        "# Note\n\n- [ ] Run @sched(2026-12-20) @sched(2026-12-22)\n",
    );
    note.click_pill("@sched(2026-12-22)");
    note.replace_query("every 2w");
    note.keys("enter");
    assert_eq!(
        note.text(),
        "# Note\n\n- [ ] Run @sched(2026-12-20) @every(2w)\n"
    );
}

#[gpui::test]
fn agenda_defer_refuses_a_deadline(cx: &mut TestAppContext) {
    for body in [
        "# Note\n\n- [ ] Run @sched(2026-12-14) @due(2026-12-20)\n",
        "# Note\n\n- [ ] Run @due(2026-12-14)\n",
    ] {
        let mut note = open(cx, body);
        note.select_agenda_task();
        note.keys("d");
        note.replace_query("due fri");
        assert_eq!(
            note.editor.read_with(note.cx, |ed, _| ed
                .inline_date_popover()
                .map(DatePopoverState::preview)),
            Some(DatePopoverPreview::Refused {
                message: "Defer can't change a due date".to_owned()
            })
        );
        note.keys("enter");
        assert_eq!(note.text(), body);
        assert!(note.popover_open());
    }
}

#[gpui::test]
fn a_refused_defer_says_why(cx: &mut TestAppContext) {
    let mut note = open(cx, "- [ ] Run @due(2026-12-14)\n");
    note.workspace.update(note.cx, |ws, cx| {
        ws.set_today(date(9999, 12, 31));
        ws.sync_today_to_editors(cx);
    });
    note.select_agenda_task();
    note.keys("d");
    assert!(!note.popover_open());
    assert_eq!(
        note.toast().as_deref(),
        Some("Can't defer: the next day would be past 9999-12-31")
    );
}

#[gpui::test]
fn a_refused_cancel_says_why(cx: &mut TestAppContext) {
    let body = "plain\n";
    let mut note = open(cx, body);
    let done = note.workspace.clone().update(note.cx, |ws, cx| {
        ws.apply_agenda_action(Path::new("note.md"), 0, Action::Cancel, cx)
    });
    assert!(!done);
    assert_eq!(note.text(), body);
    assert_eq!(
        note.toast().as_deref(),
        Some("the task was not found in the note")
    );
}

fn toggle_all(text: &str) -> String {
    let mut state = EditorState::from_text(text);
    state.select_all();
    let mut registry = CommandRegistry::new();
    registry.set_today(TODAY);
    let toggle = Invocation {
        name: CommandName::new("task.toggle").expect("command name"),
        count: None,
    };
    assert!(registry.execute(&toggle, &mut state).mutated);
    state.text()
}

fn toggle_each(text: &str) -> String {
    let mut text = text.to_owned();
    let mut starts: Vec<usize> = text
        .match_indices("- [ ]")
        .map(|(at, _)| text[..at].rfind('\n').map_or(0, |end| end + 1))
        .collect();
    starts.reverse();
    for at in starts {
        text = act_both_ways(&text, at, TaskCommand::Toggle, Action::Done).1;
    }
    text
}

#[test]
fn completing_many_repeats_matches_completing_each() {
    for text in [
        "- [ ] a @every(1w)\n- [ ] b @every(2d)  \n- [ ] c\n- [ ] d @after(1m) @sched(2026-12-01)\n",
        "- [ ] a @every(1w)\r\n- [ ] 日本 @every(2d) `x\r\n  y` z\r\n- [ ] c @after(1m)\t\r\n",
        "- [ ] a @every(1w) `x\n  y` z\n\n- [ ] b @every(1w) [q\n  r](s.md)\n- [ ] c @every(1w)\n",
        "- [ ] @every(1w)\n  - [ ] b @every(1w) @due(2026-11-30)\n  - [ ] c @every(1w) \\\n    more\n",
    ] {
        assert_eq!(toggle_all(text), toggle_each(text), "{text:?}");
    }
}

#[test]
fn completing_many_repeats_stays_quick() {
    let mut text: String = (0..800)
        .map(|n| format!("- [ ] Task {n} @every(1w)\n"))
        .collect();
    text.push_str("- [ ] Last @every(1w) `x\n  y` z\n");
    let started = Instant::now();
    act_both_ways(&text, 0, TaskCommand::Toggle, Action::Done);
    let one = started.elapsed();
    let started = Instant::now();
    let after = toggle_all(&text);
    let all = started.elapsed();
    assert_eq!(after.matches("@sched(2026-12-22)").count(), 801);
    assert!(all < one * 100, "{all:?} against {one:?} for one");
}

#[gpui::test]
fn agenda_defer_sets_the_sched_of_the_task(cx: &mut TestAppContext) {
    for (body, expected) in [
        (
            "# Note\n\n- [ ] Run @every(2w) @sched(2026-12-14)\n",
            "# Note\n\n- [ ] Run @every(2w) @sched(2026-12-16)\n",
        ),
        (
            "# Note\r\n\r\n- [ ] Run @every(2w) @due(2026-12-14)  \r\n",
            "# Note\r\n\r\n- [ ] Run @every(2w) @due(2026-12-14) @sched(2026-12-16)  \r\n",
        ),
        (
            "# Note\n\n- a\n  - [ ] 日本 @after(1w) `b\n    c` d\n",
            "# Note\n\n- a\n  - [ ] @sched(2026-12-16) 日本 @after(1w) `b\n    c` d\n",
        ),
    ] {
        let mut note = open(cx, body);
        note.select_agenda_task();
        note.keys("d");
        assert!(note.popover_open());
        note.keys("t o m o r r o w enter");
        assert_eq!(note.text(), expected);
    }
}

fn act_both_ways(
    text: &str,
    offset: usize,
    command: TaskCommand,
    action: Action,
) -> (String, String) {
    let mut state = EditorState::from_text(text);
    let mut registry = CommandRegistry::new();
    registry.set_today(TODAY);
    let _ = registry.execute_task_at(command, offset, &mut state);
    let bytes = text.as_bytes();
    let request = Request::Act {
        stored: stored_at(bytes, offset),
        today: TaskDate::new(TODAY).expect("today"),
        action,
    };
    let outcome = run(&VaultPath::new(Path::new("note.md")), bytes, &request);
    let written = String::from_utf8(body_of(&outcome.file).to_vec()).expect("utf-8");
    (state.text(), written)
}

#[test]
fn completing_a_repeat_in_the_editor_matches_the_agenda() {
    for text in [
        "- [ ] Run @every(1w)\n",
        "- [ ] Run @every(1w)  \n",
        "- [ ] Run @every(1w)\t\r\nnext\r\n",
        "- [ ] Run @after(1m) @sched(2026-01-31)\n",
        "- [ ] Run @every(1m) @due(2026-11-30)\n",
        "- [ ] Run @every(1y) @sched(2024-02-29) @due(2024-03-01)\n",
        "- [ ] Run @every(1w) `code\n  more` end\n",
        "- [ ] Run @every(1w) [link\n  more](a.md)\n",
        "- a\n  - [ ] 日本 @every(1w)   \n    wrapped @sched(2026-01-01)\n",
        "- [ ] Run @every(1w) \\\n  wrapped\n",
        "- [ ] Run @every(1w) @sched(9999-12-31)\n",
        "- [ ] @every(1w)\n",
    ] {
        let marker = text.find("- [ ]").expect("task");
        let offset = text[..marker].rfind('\n').map_or(0, |at| at + 1);
        let (editor, agenda) = act_both_ways(text, offset, TaskCommand::Toggle, Action::Done);
        assert_eq!(editor, agenda, "{text:?}");
    }
}

#[gpui::test]
fn a_refused_agenda_action_says_why_for_an_open_note(cx: &mut TestAppContext) {
    let body = "- [ ] Run @every(1w) @sched(9999-12-31)\n";
    for (action, reason) in [
        (
            Action::Done,
            "Can't advance: next date would be past 9999-12-31",
        ),
        (
            Action::DeferOneDay,
            "Can't defer: the next day would be past 9999-12-31",
        ),
    ] {
        let mut note = open(cx, body);
        let done = note.workspace.clone().update(note.cx, |ws, cx| {
            ws.apply_agenda_action(Path::new("note.md"), 0, action, cx)
        });
        assert!(!done);
        assert_eq!(note.text(), body);
        assert_eq!(
            note.workspace
                .read_with(note.cx, |ws, _| ws.toast_message().map(str::to_owned)),
            Some(reason.to_owned())
        );
    }
}

#[gpui::test]
fn undoing_the_typed_text_closes_its_popover(cx: &mut TestAppContext) {
    let body = "# Note\n\n- [ ] Run \n";
    let mut note = open(cx, body);
    note.jump_after("Run ");
    note.type_text("@every 2w");
    for _ in 0..20 {
        if note.text() == body {
            break;
        }
        note.keys("cmd-z");
    }
    assert_eq!(note.text(), body);
    assert!(!note.popover_open());
}

#[test]
fn the_agenda_footer_shows_every_action_key() {
    let keys: Vec<&str> = AGENDA_FOOTER_HINTS.iter().map(|(key, _)| *key).collect();
    assert_eq!(
        keys,
        [
            "\u{2191}\u{2193}",
            "\u{2190}\u{2192}",
            "\u{2423}",
            "D",
            "\u{21E7}D",
            "X",
            "\u{21A9}",
            "\u{2318}J"
        ]
    );
}

#[gpui::test]
fn a_long_repeat_token_stays_inside_the_popover(cx: &mut TestAppContext) {
    let mut note = open(cx, "# Note\n\n- [ ] Run @sched(2026-12-20)\n");
    note.click_pill("@sched(2026-12-20)");
    for query in ["tomorrow", "every 2w", "every 12m"] {
        note.replace_query(query);
        note.redraw();
        let header = note.cx.debug_bounds("date-popover-header").expect("header");
        let token = note.cx.debug_bounds("date-popover-token").expect("token");
        let popover = note.cx.debug_bounds("date-popover").expect("popover");
        assert!(token.right() <= popover.right() - px(12.0), "{query}");
        assert!(header.size.height < px(24.0), "{query}: {header:?}");
        assert!(token.size.height < px(24.0), "{query}: {token:?}");
        assert!(
            header.right() <= token.left() || header.bottom() <= token.top(),
            "{query}: {header:?} {token:?}"
        );
    }
}

#[test]
fn cancelling_a_repeat_in_the_editor_matches_the_agenda() {
    for text in [
        "- [ ] Run @every(1w)  \n",
        "- a\r\n  - [ ] 日本 @after(1m) @sched(2026-01-31) @due(2026-02-01)\r\n",
        "- [ ] Run @every(1w) @sched(9999-12-31)\n",
    ] {
        let marker = text.find("- [ ]").expect("task");
        let offset = text[..marker].rfind('\n').map_or(0, |at| at + 1);
        let (editor, agenda) = act_both_ways(text, offset, TaskCommand::Cancel, Action::Cancel);
        assert_eq!(editor, agenda, "{text:?}");
        assert_eq!(editor, text.replace("[ ]", "[-]"));
    }
}

#[test]
fn a_repeat_word_without_an_interval_writes_nothing() {
    for query in ["every", "every ", "after", "EVERY"] {
        for kind in [DatePopoverKind::Scheduled, DatePopoverKind::Repeat] {
            let mut pop = DatePopoverState::for_inline_at(0, TODAY, None);
            pop.set_kind(kind);
            pop.set_query(query);
            assert!(
                matches!(pop.preview(), DatePopoverPreview::Invalid { .. }),
                "{query:?}"
            );
            assert_eq!(pop.write(), None);
            assert_eq!(pop.suggestions(), Vec::new(), "{query:?} on {kind:?}");
        }
    }
}

#[gpui::test]
fn clicking_away_closes_the_popover_and_writes_nothing(cx: &mut TestAppContext) {
    let body = "# Note\n\n- [ ] Run @every(2w)\n\nlast line\n";
    let mut note = open(cx, body);
    note.click_pill("@every(2w)");
    note.replace_query("every 3w");
    let at = note.point_at("Note");
    note.cx.simulate_click(at, Modifiers::none());
    note.cx.run_until_parked();
    assert!(!note.popover_open());
    assert_eq!(note.text(), body);

    note.jump_after("@every(2w)");
    note.type_text(" @every 3w");
    assert!(note.popover_open());
    let at = note.point_at("Note");
    note.cx.simulate_click(at, Modifiers::none());
    note.cx.run_until_parked();
    assert!(!note.popover_open());
    assert_eq!(
        note.text(),
        body.replace("@every(2w)", "@every(2w) @every 3w")
    );
}

#[gpui::test]
fn clicking_a_day_dates_the_repeat(cx: &mut TestAppContext) {
    let mut note = open(
        cx,
        "# Note\n\n- [ ] Run @sched(2026-12-20) @every(2w) soon\n",
    );
    note.click_pill("@every(2w)");
    note.click_day("date-day-24");
    assert_eq!(
        note.text(),
        "# Note\n\n- [ ] Run @sched(2026-12-24) @every(2w) soon\n"
    );

    let mut note = open(cx, "# Note\n\n- [ ] Run \n");
    note.jump_after("Run ");
    note.type_text("@after 1m");
    note.click_day("date-day-31");
    assert_eq!(
        note.text(),
        "# Note\n\n- [ ] Run @after(1m) @sched(2026-12-31)\n"
    );
}
