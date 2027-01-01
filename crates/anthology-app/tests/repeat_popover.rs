use std::fs;

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    DatePopoverKind, DatePopoverPreview, DatePopoverState, EditorState, EditorView, WorkspaceView,
    bind_editor_keys, bind_quit, bind_workspace_keys,
};
use anthology_vault::dates::parse_interval;
use gpui::{Entity, Modifiers, TestAppContext, VisualContext, VisualTestContext, point, px, size};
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

    fn popover_open(&mut self) -> bool {
        self.editor
            .read_with(self.cx, |ed, _| ed.inline_date_popover().is_some())
    }

    fn keys(&mut self, keys: &str) {
        self.cx.simulate_keystrokes(keys);
        self.cx.run_until_parked();
    }

    fn click_pill(&mut self, token: &str) {
        let offset = self.text().find(token).expect("token");
        let at = self.editor.read_with(self.cx, |ed, _| {
            let bounds = ed.last_bounds().expect("bounds");
            let layout = ed.last_layout().expect("layout");
            let line = layout.visual_line_layout_at(offset);
            let x = layout.x_of(offset) + ed.content_left_offset() + 6.0;
            let y = line.y - ed.note().text().scroll_y() + line.height * 0.5;
            point(bounds.left() + px(x), bounds.top() + px(y))
        });
        self.cx.simulate_click(at, Modifiers::none());
        self.cx.run_until_parked();
        assert!(self.popover_open(), "clicking {token} opens its popover");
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
