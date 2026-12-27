use std::fs;
use std::path::{Path, PathBuf};

use anthology_app::editor_view::{
    LINE_NUMBER_GUTTER_W, ToggleSourceMode, count_words, line_number_label,
};
use anthology_app::links_ui::{
    RenameUndoError, find_external_url_at_caret, resolve_ex_edit_path, undo_rename_in_vault,
};
use anthology_app::pill::invalid_token_error_message;
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::workspace_view::{
    LIVE_PREVIEW, SOURCE_MODE, format_word_count, status_fields_full,
};
use anthology_app::{
    EditorState, WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys,
    rename_note_in_vault,
};
use anthology_layout::{CursorState, Layout, LayoutConfig, MonospaceShaper, RunKind};
use anthology_parse::parse;
use anthology_text::{Loaded, TextBuffer};
use gpui::{Entity, TestAppContext, VisualTestContext};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("projects")).expect("mkdir projects");
    fs::create_dir_all(dir.path().join("journal")).expect("mkdir journal");

    fs::write(
        dir.path().join("projects/alpha.md"),
        "# Alpha\n\nSee [Core](core.md) and [Docs](https://example.com/docs).\n- [ ] Ship feature @sched(2026-12-15)\n- [ ] Cancel me @sched(2026-12-15)\n- [ ] Defer me @sched(2026-12-15)\n",
    )
    .expect("write alpha");

    fs::write(
        dir.path().join("projects/core.md"),
        "# Core\n\nBack to [Alpha](alpha.md).\nword one two three\nword four word five\n",
    )
    .expect("write core");

    fs::write(
        dir.path().join("journal/daily.md"),
        "# Daily\n\n- [ ] Closed task @sched(2026-12-15)\n- [ ] Closed defer @sched(2026-12-15)\n- [ ] Closed cancel @sched(2026-12-15)\nInbound [Core](../projects/core.md).\n",
    )
    .expect("write daily");

    dir
}

fn open_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
    initial_rel: Option<&str>,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let vault = DiskVault::open(root).expect("open disk vault");
    let initial =
        initial_rel.map(|rel| EditorState::open_file(&root.join(rel)).expect("open initial note"));
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let mut view = WorkspaceView::new(
            Some(Box::new(vault) as Box<dyn VaultSource>),
            initial,
            None,
            window,
            cx,
        );
        view.set_today(TODAY);
        view.set_suppress_external_open(true);
        view.sync_today_to_editors(cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn enable_vim(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) {
    workspace.update(cx, |ws, cx| {
        if let Some(ed) = ws.focused_editor().cloned() {
            ed.update(cx, |ed, cx| {
                ed.set_vim_enabled(true, cx);
            });
        }
    });
    cx.run_until_parked();
}

fn send_keys(cx: &mut VisualTestContext, keys: &[&str]) {
    for key in keys {
        cx.simulate_keystrokes(key);
        cx.run_until_parked();
    }
}

#[gpui::test]
fn agenda_writeback_done_defer_cancel_and_date_popover(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));

    let daily_path = dir.path().join("journal/daily.md");
    let daily_text = fs::read_to_string(&daily_path).expect("read daily");
    let done_off = daily_text.find("- [ ] Closed task").expect("closed task");

    let ticked = workspace.update(cx, |ws, cx| {
        ws.toggle_agenda_task(Path::new("journal/daily.md"), done_off, cx)
    });
    assert!(ticked);

    let after_tick = fs::read_to_string(&daily_path).expect("read daily after tick");
    assert!(after_tick.contains("- [x] Closed task @sched(2026-12-15)"));

    let defer_off_now = after_tick.find("- [ ] Closed defer").expect("defer line");
    let deferred = workspace.update(cx, |ws, cx| {
        ws.defer_agenda_task_one_day(Path::new("journal/daily.md"), defer_off_now, cx)
    });
    assert!(deferred);

    let after_defer = fs::read_to_string(&daily_path).expect("read daily after defer");
    assert!(after_defer.contains("- [ ] Closed defer @sched(2026-12-16)"));

    let cancel_off_now = after_defer
        .find("- [ ] Closed cancel")
        .expect("cancel line");
    let cancelled = workspace.update(cx, |ws, cx| {
        ws.cancel_agenda_task(Path::new("journal/daily.md"), cancel_off_now, cx)
    });
    assert!(cancelled);

    let after_cancel = fs::read_to_string(&daily_path).expect("read daily after cancel");
    assert!(after_cancel.contains("- [-] Closed cancel"));

    workspace.update_in(cx, |ws, window, cx| {
        ws.toggle_agenda(window, cx);
    });
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));

    send_keys(cx, &["d"]);
    let has_popover = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .is_some_and(|ed| ed.read(cx).has_inline_popover())
    });
    assert!(has_popover);
}

#[gpui::test]
fn rename_toast_undo_restores_file_and_links_and_refuses_when_blocked(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));

    let outcome = workspace
        .update_in(cx, |ws, window, cx| {
            ws.rename_active_note("nucleus", window, cx)
        })
        .expect("rename active note");
    assert_eq!(outcome.new_rel, PathBuf::from("projects/nucleus.md"));
    assert!(dir.path().join("projects/nucleus.md").is_file());
    assert!(!dir.path().join("projects/core.md").exists());
    assert!(workspace.read_with(cx, |ws, _| ws.has_pending_rename_undo()));

    let alpha_after_rename =
        fs::read_to_string(dir.path().join("projects/alpha.md")).expect("read alpha");
    assert!(alpha_after_rename.contains("nucleus.md"));

    workspace
        .update_in(cx, |ws, window, cx| ws.undo_last_rename(window, cx))
        .expect("undo rename");
    assert!(dir.path().join("projects/core.md").is_file());
    assert!(!dir.path().join("projects/nucleus.md").exists());
    assert!(!workspace.read_with(cx, |ws, _| ws.has_pending_rename_undo()));

    let alpha_restored =
        fs::read_to_string(dir.path().join("projects/alpha.md")).expect("read alpha restored");
    assert!(alpha_restored.contains("core.md"));
    assert!(!alpha_restored.contains("nucleus.md"));

    let second = rename_note_in_vault(dir.path(), Path::new("projects/core.md"), "nucleus2")
        .expect("second rename");
    fs::write(dir.path().join("projects/core.md"), "# Blocker\n").expect("write blocker");
    let err = undo_rename_in_vault(dir.path(), &second).expect_err("must refuse when occupied");
    assert!(matches!(err, RenameUndoError::DestinationExists(_)));
    assert!(dir.path().join("projects/nucleus2.md").is_file());
    assert_eq!(
        fs::read_to_string(dir.path().join("projects/core.md")).expect("blocker intact"),
        "# Blocker\n"
    );
}

#[gpui::test]
fn gf_ctrl_o_ctrl_i_and_gx_wiring(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));
    enable_vim(&workspace, cx);

    let alpha_text = fs::read_to_string(dir.path().join("projects/alpha.md")).expect("read alpha");
    let link_off = alpha_text.find("[Core]").expect("core link") + 2;
    let url_off = alpha_text.find("[Docs]").expect("docs link") + 2;

    workspace.update(cx, |ws, cx| {
        if let Some(ed) = ws.focused_editor().cloned() {
            ed.update(cx, |ed, cx| ed.jump_to_offset(link_off, cx));
        }
    });
    cx.run_until_parked();

    send_keys(cx, &["g", "f"]);
    let focused_path = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    });
    assert!(focused_path.is_some_and(|p| p.ends_with("projects/core.md")));

    send_keys(cx, &["ctrl-o"]);
    let back_path = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    });
    assert!(back_path.is_some_and(|p| p.ends_with("projects/alpha.md")));

    send_keys(cx, &["ctrl-i"]);
    let fwd_path = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    });
    assert!(fwd_path.is_some_and(|p| p.ends_with("projects/core.md")));

    send_keys(cx, &["ctrl-o"]);
    workspace.update(cx, |ws, cx| {
        if let Some(ed) = ws.focused_editor().cloned() {
            ed.update(cx, |ed, cx| ed.jump_to_offset(url_off, cx));
        }
    });
    cx.run_until_parked();

    send_keys(cx, &["g", "x"]);
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.last_external_url().map(str::to_owned)),
        Some("https://example.com/docs".to_owned())
    );
}

#[gpui::test]
fn ex_edit_split_and_ctrl_w_navigation(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));
    enable_vim(&workspace, cx);

    let err_escape = resolve_ex_edit_path(
        dir.path(),
        Some(&dir.path().join("projects/alpha.md")),
        "../../outside.md",
    );
    assert!(err_escape.is_err());

    let err_hidden = resolve_ex_edit_path(dir.path(), None, ".git/config.md");
    assert!(err_hidden.is_err());

    let err_missing_parent = resolve_ex_edit_path(dir.path(), None, "missing-dir/note.md");
    assert!(err_missing_parent.is_err());

    let opened_new = workspace.update_in(cx, |ws, window, cx| {
        ws.execute_ex_open_file("projects/uncreated.md", false, window, cx)
    });
    assert!(opened_new);
    assert!(!dir.path().join("projects/uncreated.md").exists());

    send_keys(cx, &[":"]);
    cx.simulate_input("vsp");
    cx.run_until_parked();
    send_keys(cx, &["enter"]);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.pane_count()), 2);

    let before_pane = workspace.read_with(cx, |ws, _| ws.focused_pane());
    assert_eq!(before_pane, 1);

    send_keys(cx, &["ctrl-w", "h"]);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.focused_pane()), 0);

    send_keys(cx, &["ctrl-w", "l"]);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.focused_pane()), 1);
}

#[gpui::test]
fn import_vim_config_line_numbers_search_highlights_source_mode_word_count_and_tooltips(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));
    enable_vim(&workspace, cx);

    let vimrc = dir.path().join("test.vimrc");
    let cfg_out = dir.path().join("imported.toml");
    fs::write(
        &vimrc,
        "set number\nset relativenumber\nset ignorecase\nunknown_directive foo\n",
    )
    .expect("write vimrc");

    let warnings = workspace
        .update_in(cx, |ws, window, cx| {
            ws.import_vim_config_from(Some(&vimrc), Some(&cfg_out), window, cx)
        })
        .expect("import vimrc");
    assert_eq!(warnings.len(), 1);
    assert!(cfg_out.is_file());

    let (num, rel, gutter_w) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        let (n, r) = ed.line_number_mode();
        (n, r, ed.gutter_width())
    });
    assert!(num);
    assert!(rel);
    assert_eq!(gutter_w, LINE_NUMBER_GUTTER_W);
    assert_eq!(line_number_label(2, 2, true, true), Some("3".to_owned()));
    assert_eq!(line_number_label(0, 2, true, true), Some("2".to_owned()));
    assert_eq!(line_number_label(2, 2, false, true), Some("0".to_owned()));
    assert_eq!(line_number_label(0, 2, false, false), None);

    send_keys(cx, &["/"]);
    cx.simulate_input("word");
    cx.run_until_parked();
    send_keys(cx, &["enter"]);
    let (matches, status) = workspace.update(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").clone();
        let ranges = ed.read(cx).search_match_ranges();
        let st = ed.update(cx, |ed, _| ed.status());
        (ranges, st)
    });
    assert_eq!(matches.len(), 3);
    assert_eq!(status.search_match_count, Some((1, 3)));
    assert_eq!(
        status.word_count,
        count_words(&fs::read_to_string(dir.path().join("projects/core.md")).expect("read core"))
    );

    let fields = status_fields_full(
        Some("vault"),
        "No snapshots yet",
        status.line,
        status.column,
        status.word_count,
        false,
        status.search_match_count,
        "",
    );
    assert!(fields.contains(&format_word_count(status.word_count)));
    assert!(fields.contains(&"1/3".to_owned()));
    assert!(fields.contains(&LIVE_PREVIEW.to_owned()));

    cx.dispatch_action(ToggleSourceMode);
    cx.run_until_parked();
    let is_source = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .is_some_and(|ed| ed.read(cx).is_source_mode())
    });
    assert!(is_source);
    let source_fields =
        status_fields_full(Some("vault"), "No snapshots yet", 1, 1, 1, true, None, "");
    assert!(source_fields.contains(&"1 word".to_owned()));
    assert!(source_fields.contains(&SOURCE_MODE.to_owned()));

    let broken_path = dir.path().join("projects/errors.md");
    let broken_text = "- [ ] Bad date @due(2026-02-30)\n\nBroken math $\\frac{1$\n";
    fs::write(&broken_path, broken_text).expect("write broken");
    workspace.update_in(cx, |ws, window, cx| {
        ws.open_note_path(Path::new("projects/errors.md"), false, None, window, cx);
    });
    cx.run_until_parked();

    let token_off = broken_text.find("@due(2026-02-30)").expect("bad token") + 3;
    workspace.update(cx, |ws, cx| {
        if let Some(ed) = ws.focused_editor().cloned() {
            ed.update(cx, |ed, cx| ed.jump_to_offset(token_off, cx));
        }
    });
    cx.run_until_parked();
    let token_tip = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).active_error_tooltip())
    });
    assert_eq!(token_tip, invalid_token_error_message("@due(2026-02-30)"));
    assert!(token_tip.is_some());

    let math_off = broken_text.find("$\\frac{1$").expect("broken math") + 2;
    workspace.update(cx, |ws, cx| {
        if let Some(ed) = ws.focused_editor().cloned() {
            ed.update(cx, |ed, cx| ed.jump_to_offset(math_off, cx));
        }
    });
    cx.run_until_parked();
    let math_tip = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).active_error_tooltip())
    });
    assert!(math_tip.is_some());
}

#[test]
fn source_mode_layout_disables_syntax_hiding_and_math_boxes() {
    let raw = "# Heading\n\n**bold** and $x^2$ and - [ ] task @due(2026-12-15)\n";
    let Loaded::Editable(buf) = TextBuffer::load(raw.as_bytes().to_vec()) else {
        panic!("editable");
    };
    let doc = parse(raw);
    let shaper = MonospaceShaper::default();
    let layout = Layout::build_source(
        &buf,
        &doc,
        CursorState::bar(0),
        &shaper,
        LayoutConfig::default(),
    );
    for line in layout.lines() {
        for run in &line.runs {
            assert!(!matches!(run.kind, RunKind::Hidden | RunKind::InlineBox(_)));
        }
    }
}

#[test]
fn external_url_finder_detects_links_and_autolinks() {
    let text = "Visit [Site](https://example.org) or <https://rust-lang.org>.";
    let doc = parse(text);
    let link_pos = text.find("Site").expect("Site");
    assert_eq!(
        find_external_url_at_caret(text, &doc, link_pos),
        Some("https://example.org".to_owned())
    );
    let auto_pos = text.find("rust-lang").expect("rust-lang");
    assert_eq!(
        find_external_url_at_caret(text, &doc, auto_pos),
        Some("https://rust-lang.org".to_owned())
    );
}

#[gpui::test]
fn agenda_writeback_relocates_stale_offset_and_aborts_with_toast_on_ambiguity(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));

    workspace.update_in(cx, |ws, window, cx| {
        ws.toggle_agenda(window, cx);
    });
    cx.run_until_parked();

    let daily_path = dir.path().join("journal/daily.md");
    let original = fs::read_to_string(&daily_path).expect("read daily");
    let stale_done_off = original.find("- [ ] Closed task").expect("closed task");

    let prepended = format!("Inserted heading line 1\nInserted line 2\n{original}");
    fs::write(&daily_path, &prepended).expect("prepend lines externally");

    let ticked = workspace.update(cx, |ws, cx| {
        ws.toggle_agenda_task(Path::new("journal/daily.md"), stale_done_off, cx)
    });
    assert!(ticked);

    let after_tick = fs::read_to_string(&daily_path).expect("read daily after relocated tick");
    assert!(after_tick.starts_with("Inserted heading line 1\nInserted line 2\n"));
    assert!(after_tick.contains("- [x] Closed task @sched(2026-12-15)"));

    let defer_off = after_tick
        .find("- [ ] Closed defer @sched(2026-12-15)")
        .expect("closed defer");
    let duplicated = format!("{after_tick}- [ ] Closed defer @sched(2026-12-15)\n");
    fs::write(&daily_path, &duplicated).expect("add duplicate task externally");

    let deferred = workspace.update(cx, |ws, cx| {
        ws.defer_agenda_task_one_day(Path::new("journal/daily.md"), defer_off, cx)
    });
    assert!(!deferred);
    assert_eq!(
        fs::read_to_string(&daily_path).expect("unchanged on abort"),
        duplicated
    );
    let toast = workspace.read_with(cx, |ws, _| ws.toast_message().map(str::to_owned));
    assert!(toast.is_some());
}

#[cfg(unix)]
#[test]
fn ex_edit_rejects_dangling_symlink_outside_vault() {
    use std::os::unix::fs::symlink;

    let dir = seed_vault();
    let link_path = dir.path().join("projects/escape.md");
    symlink("/nonexistent-outside-vault/secret.md", &link_path).expect("create symlink");
    let err = resolve_ex_edit_path(dir.path(), None, "projects/escape.md");
    assert!(err.is_err());
}
