use std::fs;
use std::path::{Path, PathBuf};

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    ActiveModal, CommandAction, CommandRegistry, DATE_POPOVER_W, DatePopoverKind,
    DatePopoverPreview, DatePopoverState, EditorState, LINK_PICKER_MAX_ROWS, LINK_PICKER_ROW_H,
    LINK_PICKER_W, OpenCommandPalette, OpenLinkPicker, RenameError, RenameNote, WorkspaceView,
    bind_editor_keys, bind_quit, bind_workspace_keys, create_note_in_folder, detect_url,
    detect_wikilink_trigger, rank_commands, rename_note_in_vault, sanitize_note_stem,
};
use anthology_parse::parse;
use anthology_vim::{CommandName, Invocation, Mode};
use gpui::{
    AppContext, Bounds, Entity, EntityInputHandler, Pixels, TestAppContext, VisualContext,
    VisualTestContext, px, size,
};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("projects")).expect("mkdir projects");
    fs::create_dir_all(dir.path().join("journal")).expect("mkdir journal");

    fs::write(
        dir.path().join("projects/alpha.md"),
        "# Alpha\n\nSee core notes here.\n- [ ] Ship feature \n",
    )
    .expect("write alpha");

    fs::write(
        dir.path().join("projects/core.md"),
        "# Core\n\nOutbound link to [Daily](<../journal/daily.md>).\n",
    )
    .expect("write core");

    fs::write(
        dir.path().join("journal/daily.md"),
        "# Daily\n\nInbound link to [Core](<../projects/core.md>).\n",
    )
    .expect("write daily");

    fs::write(
        dir.path().join("projects/overview.md"),
        "# Overview\n\nAlso points to [Core](<core.md>) and [Core again](<core.md>).\n",
    )
    .expect("write overview");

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
        view.sync_today_to_editors(cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn focused_text(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> String {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .map(|ed| ed.read(cx).note().text().text())
            .unwrap_or_default()
    })
}

fn focused_caret(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> usize {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .map(|ed| ed.read(cx).note().text().cursor_offset())
            .unwrap_or(0)
    })
}

fn focused_path(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Option<PathBuf> {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    })
}

fn type_into_focused_editor(
    workspace: &Entity<WorkspaceView>,
    cx: &mut VisualTestContext,
    text: &str,
) {
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor");
    for ch in text.chars() {
        let s = ch.to_string();
        cx.update_window(cx.window_handle(), |_, window, app| {
            editor.update(app, |ed, cx| {
                ed.replace_text_in_range(None, &s, window, cx);
            });
        })
        .expect("update window");
        cx.run_until_parked();
    }
}

#[test]
fn popover_dimensions_match_design_tokens() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("tokens")).expect("json");
    assert_eq!(
        tokens["size"]["link_picker_w"].as_f64(),
        Some(f64::from(LINK_PICKER_W))
    );
    assert_eq!(
        tokens["size"]["link_picker_row_h"].as_f64(),
        Some(f64::from(LINK_PICKER_ROW_H))
    );
    assert_eq!(
        tokens["size"]["link_picker_max_rows"].as_u64(),
        Some(LINK_PICKER_MAX_ROWS as u64)
    );
    assert_eq!(
        tokens["size"]["date_popover_w"].as_f64(),
        Some(f64::from(DATE_POPOVER_W))
    );
}

#[test]
fn command_registry_registers_link_insert_date_popover_and_file_rename() {
    let registry = CommandRegistry::new();
    let entries = registry.entries();

    let rename_matches = rank_commands(&entries, "Rename Note");
    assert!(!rename_matches.is_empty());
    assert_eq!(rename_matches[0].info.name.as_str(), "file.rename");

    let link_matches = rank_commands(&entries, "Insert link");
    assert!(!link_matches.is_empty());
    assert_eq!(link_matches[0].info.name.as_str(), "link.insert");

    let mut state = EditorState::from_text("hello\n");
    for (cmd_name, expected) in [
        ("link.insert", CommandAction::OpenLinkPicker),
        ("task.date_popover", CommandAction::OpenDatePopover),
        ("file.rename", CommandAction::RenameNote),
    ] {
        let cmd = CommandName::new(cmd_name).expect("valid command");
        let res = registry.execute(
            &Invocation {
                name: cmd,
                count: None,
            },
            &mut state,
        );
        assert_eq!(res.action, Some(expected), "{cmd_name}");
    }
}

#[test]
fn sanitize_and_collision_follow_spec_naming_rules() {
    assert_eq!(
        sanitize_note_stem("  Risk: Q4/review.MD  ", 0),
        "Risk Q4review"
    );
    assert_eq!(sanitize_note_stem("...   ...", 0), "Untitled");
    assert_eq!(sanitize_note_stem("foo\x00bar.md", 0), "foobar");

    let dir = tempfile::tempdir().expect("tempdir");
    let first = create_note_in_folder(dir.path(), Path::new("projects"), "Risk: Q4/review")
        .expect("create first");
    assert_eq!(first.rel_path, PathBuf::from("projects/Risk Q4review.md"));
    assert_eq!(
        fs::read_to_string(&first.abs_path).expect("read first"),
        "# Risk: Q4/review\n\n"
    );

    let second = create_note_in_folder(dir.path(), Path::new("projects"), "risk: q4/review")
        .expect("create second");
    assert_eq!(
        second.rel_path,
        PathBuf::from("projects/risk q4review 2.md")
    );
}

#[test]
fn date_popover_parses_nl_dates_and_cycles_kind() {
    let mut pop = DatePopoverState::for_inline_at(0, TODAY, None);

    pop.set_query("tomorrow");
    assert_eq!(pop.canonical_token().as_deref(), Some("@sched(2026-12-16)"));

    pop.cycle_kind();
    assert_eq!(pop.kind(), DatePopoverKind::Due);
    assert_eq!(pop.canonical_token().as_deref(), Some("@due(2026-12-16)"));

    pop.set_query("+3d");
    assert_eq!(pop.canonical_token().as_deref(), Some("@due(2026-12-18)"));

    pop.set_query("every 2w");
    assert_eq!(
        pop.canonical_token().as_deref(),
        Some("@every(2w) @sched(2026-12-15)")
    );

    pop.set_query("after 1w");
    assert_eq!(pop.canonical_token().as_deref(), Some("@after(1w)"));

    pop.set_query("dec 32");
    assert!(matches!(pop.preview(), DatePopoverPreview::Invalid { .. }));
    assert_eq!(pop.canonical_token(), None);
}

#[test]
fn wikilink_trigger_ignores_code_and_math_spans() {
    let prose = "Hello [[foo";
    assert_eq!(
        detect_wikilink_trigger(prose, &parse(prose), prose.len()),
        Some(6)
    );

    let code = "Hello `[[foo`";
    assert_eq!(
        detect_wikilink_trigger(code, &parse(code), code.len() - 1),
        None
    );

    let fence = "```\n[[foo\n```";
    assert_eq!(detect_wikilink_trigger(fence, &parse(fence), 9), None);

    let math = "Inline $[[foo$";
    assert_eq!(
        detect_wikilink_trigger(math, &parse(math), math.len() - 1),
        None
    );
}

#[gpui::test]
fn cmd_k_on_selection_inserts_relative_link_and_creates_sanitized_note_with_collision(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));

    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");
    let full = focused_text(&workspace, cx);
    let sel_start = full.find("core notes").expect("core notes");
    let sel_end = sel_start + "core notes".len();
    editor.update(cx, |ed, cx| {
        ed.state().set_selection(sel_start, sel_end);
        cx.notify();
    });
    cx.run_until_parked();

    cx.dispatch_action(OpenLinkPicker);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::LinkPicker)
    );

    cx.simulate_keystrokes("d a i l y enter");
    cx.run_until_parked();

    let updated = focused_text(&workspace, cx);
    let expected_link = "[core notes](<../journal/daily.md>)";
    assert!(
        updated.contains(expected_link),
        "expected link in text: {updated:?}"
    );
    let expected_caret = sel_start + expected_link.len();
    assert_eq!(focused_caret(&workspace, cx), expected_caret);

    cx.simulate_keystrokes("cmd-z");
    cx.run_until_parked();
    assert_eq!(focused_text(&workspace, cx), full);

    fs::write(dir.path().join("projects/Risk Q4review.md"), "# Existing\n")
        .expect("seed collision");
    let caret = focused_text(&workspace, cx).find("here.").expect("here");
    editor.update(cx, |ed, cx| {
        ed.state().set_caret(caret);
        cx.notify();
    });
    cx.run_until_parked();

    cx.dispatch_action(OpenLinkPicker);
    cx.run_until_parked();
    cx.simulate_keystrokes("R i s k : space Q 4 / r e v i e w enter");
    cx.run_until_parked();

    let created_path = dir.path().join("projects/Risk Q4review 2.md");
    assert!(
        created_path.exists(),
        "expected collision-suffixed note at {}",
        created_path.display()
    );
    let after_create = focused_text(&workspace, cx);
    assert!(
        after_create.contains("[Risk Q4review 2](<Risk Q4review 2.md>)"),
        "expected link to created note in: {after_create:?}"
    );
}

#[gpui::test]
fn wikilink_popover_esc_level_3_keeps_literal_text_and_stays_in_insert_mode(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");

    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(true, cx);
        let end = ed.state().text().len();
        ed.state().set_caret(end);
    });
    cx.run_until_parked();

    cx.simulate_keystrokes("i");
    cx.run_until_parked();
    assert_eq!(editor.read_with(cx, |ed, _| ed.vim().mode()), Mode::Insert);

    type_into_focused_editor(&workspace, cx, "[[cor");
    assert!(editor.read_with(cx, |ed, _| ed.inline_link_popover().is_some()));

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(
        editor.read_with(cx, |ed, _| ed.inline_link_popover().is_none()),
        "Esc level 3 should close [[ popover"
    );
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.vim().mode()),
        Mode::Insert,
        "Esc level 3 must keep Vim in Insert mode"
    );
    assert!(
        focused_text(&workspace, cx).ends_with("[[cor"),
        "Esc level 3 must keep literal typed text"
    );

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.vim().mode()),
        Mode::Normal,
        "second Esc exits Insert to Normal"
    );

    cx.simulate_keystrokes("A");
    cx.run_until_parked();
    type_into_focused_editor(&workspace, cx, " [[daily");
    assert!(editor.read_with(cx, |ed, _| ed.inline_link_popover().is_some()));
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(editor.read_with(cx, |ed, _| ed.inline_link_popover().is_none()));
    assert!(
        focused_text(&workspace, cx).contains("[daily](<../journal/daily.md>)"),
        "confirming [[ popover should insert relative markdown link"
    );
    assert_eq!(editor.read_with(cx, |ed, _| ed.vim().mode()), Mode::Insert);

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert_eq!(editor.read_with(cx, |ed, _| ed.vim().mode()), Mode::Normal);

    cx.simulate_keystrokes("0 .");
    cx.run_until_parked();
    let after_dot = focused_text(&workspace, cx);
    assert_eq!(
        after_dot.matches("[daily](<../journal/daily.md>)").count(),
        2,
        "dot-repeat in Normal mode should replay inserted link text: {after_dot:?}"
    );

    cx.simulate_keystrokes("u");
    cx.run_until_parked();
    cx.simulate_keystrokes("u");
    cx.run_until_parked();
    assert!(
        !focused_text(&workspace, cx).contains("[daily](<../journal/daily.md>)"),
        "single Vim undo should revert the entire Insert session including popover insert"
    );

    cx.simulate_keystrokes("g l");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::LinkPicker),
        "gl in Vim Normal mode should open Link Picker"
    );
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
}

#[gpui::test]
fn at_date_popover_writes_canonical_tokens_single_undo_and_esc_level_3(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");

    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(true, cx);
        let text = ed.state().text();
        let task_end = text.find("Ship feature ").expect("task") + "Ship feature ".len();
        ed.state().set_caret(task_end);
    });
    cx.run_until_parked();

    cx.simulate_keystrokes("i");
    cx.run_until_parked();
    type_into_focused_editor(&workspace, cx, "@tomorrow");
    assert!(editor.read_with(cx, |ed, _| ed.inline_date_popover().is_some()));

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(editor.read_with(cx, |ed, _| ed.inline_date_popover().is_none()));
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.vim().mode()),
        Mode::Insert,
        "Esc level 3 on @ popover must keep Insert mode"
    );
    assert!(
        focused_text(&workspace, cx).contains("@tomorrow"),
        "Esc level 3 on @ popover must keep literal typed text"
    );

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    cx.simulate_keystrokes("u");
    cx.run_until_parked();
    assert!(!focused_text(&workspace, cx).contains("@tomorrow"));

    cx.simulate_keystrokes("a");
    cx.run_until_parked();
    type_into_focused_editor(&workspace, cx, " @tomorrow");
    assert!(editor.read_with(cx, |ed, _| ed.inline_date_popover().is_some()));
    cx.simulate_keystrokes("tab");
    cx.run_until_parked();
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(
        focused_text(&workspace, cx).contains("@due(2026-12-16)"),
        "Tab + Enter on @tomorrow should write @due(2026-12-16), got: {:?}",
        focused_text(&workspace, cx)
    );

    type_into_focused_editor(&workspace, cx, " @+3d");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(
        focused_text(&workspace, cx).contains("@sched(2026-12-18)"),
        "Enter on @+3d should write @sched(2026-12-18), got: {:?}",
        focused_text(&workspace, cx)
    );

    type_into_focused_editor(&workspace, cx, " @every 2w");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(
        focused_text(&workspace, cx).contains("@every(2w)"),
        "Enter on @every 2w should write @every(2w), got: {:?}",
        focused_text(&workspace, cx)
    );

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    cx.simulate_keystrokes("u");
    cx.run_until_parked();
    let after_undo = focused_text(&workspace, cx);
    assert!(
        !after_undo.contains("@due(2026-12-16)")
            && !after_undo.contains("@sched(2026-12-18)")
            && !after_undo.contains("@every(2w)"),
        "single undo must revert all tokens inserted in the Insert session: {after_undo:?}"
    );
}

#[gpui::test]
fn file_rename_rewrites_inbound_outbound_links_updates_tab_and_emits_toast(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));

    cx.dispatch_action(OpenCommandPalette);
    cx.run_until_parked();
    cx.simulate_keystrokes("R e n a m e space N o t e enter");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::RenameNote)
    );
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();

    cx.dispatch_action(RenameNote);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::RenameNote)
    );
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();

    let outcome = cx
        .update_window(cx.window_handle(), |_, window, app| {
            workspace.update(app, |ws, cx| {
                ws.rename_active_note("archive/deep/engine.md", window, cx)
            })
        })
        .expect("update window")
        .expect("rename succeeds");

    cx.run_until_parked();

    assert_eq!(outcome.new_rel, PathBuf::from("archive/deep/engine.md"));
    assert_eq!(outcome.links_updated, 4);
    assert_eq!(outcome.files_updated, 3);
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.toast_message().map(str::to_owned)),
        Some("Updated 4 links in 3 files".to_owned())
    );

    let expected_tab = fs::canonicalize(dir.path().join("archive/deep/engine.md")).expect("canon");
    assert_eq!(focused_path(&workspace, cx), Some(expected_tab));

    let moved_body = fs::read_to_string(dir.path().join("archive/deep/engine.md")).expect("moved");
    assert!(
        moved_body.contains("[Daily](<../../journal/daily.md>)"),
        "outbound link should be rewritten for deeper folder: {moved_body:?}"
    );
    let daily_body = fs::read_to_string(dir.path().join("journal/daily.md")).expect("daily");
    assert!(
        daily_body.contains("[Core](<../archive/deep/engine.md>)"),
        "inbound link in daily.md should be rewritten: {daily_body:?}"
    );
    let overview_body =
        fs::read_to_string(dir.path().join("projects/overview.md")).expect("overview");
    assert!(
        overview_body.contains("[Core](<../archive/deep/engine.md>)")
            && overview_body.contains("[Core again](<../archive/deep/engine.md>)"),
        "inbound links in overview.md should be rewritten: {overview_body:?}"
    );
}

#[test]
fn multibyte_unicode_does_not_panic_in_sanitize_or_detect_url() {
    assert_eq!(sanitize_note_stem("😀", 0), "😀");
    assert_eq!(sanitize_note_stem("a😀", 0), "a😀");
    assert_eq!(sanitize_note_stem("éé", 0), "éé");
    assert_eq!(sanitize_note_stem("日本", 0), "日本");
    assert_eq!(sanitize_note_stem("日本.MD", 0), "日本");

    assert_eq!(detect_url("日本"), None);
    assert_eq!(detect_url("a😀"), None);
    assert_eq!(detect_url("😀"), None);
    assert_eq!(detect_url("éé"), None);
    assert_eq!(
        detect_url("www.example.com"),
        Some("https://www.example.com".to_owned())
    );
    assert_eq!(
        detect_url("https://example.com/日本"),
        Some("https://example.com/日本".to_owned())
    );
}

#[test]
fn path_traversal_and_absolute_paths_are_rejected_for_rename_and_create() {
    let dir = seed_vault();
    for bad in [
        "/etc/passwd",
        "..",
        ".",
        "projects/..",
        "projects/.",
        ".git/config",
        "projects/.hidden",
        "projects/",
    ] {
        let res = rename_note_in_vault(dir.path(), Path::new("projects/core.md"), bad);
        assert!(
            matches!(res, Err(RenameError::InvalidPath(_))),
            "expected InvalidPath for {bad:?}, got {res:?}"
        );
    }

    for bad_folder in ["..", "/abs", ".git", ".hidden", "projects/.."] {
        let res = create_note_in_folder(dir.path(), Path::new(bad_folder), "Note");
        assert!(
            res.is_err(),
            "expected error for folder {bad_folder:?}, got {res:?}"
        );
    }
}

#[gpui::test]
fn file_rename_aborts_without_data_loss_when_dirty_tab_has_disk_conflict(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");

    editor.update(cx, |ed, cx| {
        let end = ed.state().text().len();
        ed.state()
            .replace_range_with_edits(end..end, "\nUNSAVED USER EDIT\n");
        cx.notify();
    });
    cx.run_until_parked();

    fs::write(
        dir.path().join("projects/core.md"),
        "# Core\n\nEXTERNAL CONCURRENT WRITE\n",
    )
    .expect("external write");

    let res = cx
        .update_window(cx.window_handle(), |_, window, app| {
            workspace.update(app, |ws, cx| {
                ws.rename_active_note("archive/conflict.md", window, cx)
            })
        })
        .expect("update window");

    assert!(
        matches!(res, Err(RenameError::SaveFailed(_))),
        "rename must abort on save conflict, got {res:?}"
    );
    assert!(
        dir.path().join("projects/core.md").exists(),
        "original file must remain on disk"
    );
    assert!(
        !dir.path().join("archive/conflict.md").exists(),
        "destination file must not be created"
    );
    assert!(
        focused_text(&workspace, cx).contains("UNSAVED USER EDIT"),
        "in-memory unsaved edits must not be overwritten"
    );

    let blocked = cx
        .update_window(cx.window_handle(), |_, window, app| {
            workspace.update(app, |ws, cx| {
                ws.rename_active_note("archive/conflict.md", window, cx)
            })
        })
        .expect("update window")
        .expect_err("an open conflict blocks the rename");
    assert_eq!(
        blocked.to_string(),
        "Choose a version of \"core.md\" before renaming"
    );
}

#[gpui::test]
fn a_blocked_rename_names_the_first_blocking_note_and_what_to_do(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));
    let core = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("core");
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("journal/daily.md"), false, None, window, cx));
    });
    let daily = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("daily");
    let rename = |cx: &mut VisualTestContext| {
        workspace.update_in(cx, |ws, window, cx| {
            ws.rename_note_path(Path::new("projects/alpha.md"), "beta", window, cx)
                .expect_err("blocked")
                .to_string()
        })
    };
    let deleted =
        |note: &str| format!("\"{note}\" was deleted on disk. Save or close it before renaming.");

    daily.update(cx, |ed, _| ed.state().mark_deleted_on_disk());
    assert_eq!(rename(cx), deleted("daily.md"));

    core.update(cx, |ed, _| {
        ed.state().trigger_external_conflict(b"# Other\n".to_vec());
    });
    assert_eq!(
        rename(cx),
        "Choose a version of \"core.md\" before renaming"
    );

    core.update(cx, |ed, _| ed.state().mark_deleted_on_disk());
    daily.update(cx, |ed, _| {
        ed.state().trigger_external_conflict(b"# Other\n".to_vec());
    });
    assert_eq!(rename(cx), deleted("core.md"));
    assert!(dir.path().join("projects/alpha.md").is_file());
}

fn popover_part(cx: &mut VisualTestContext, part: &'static str) -> Option<Bounds<Pixels>> {
    cx.update(|window, _| window.refresh());
    cx.run_until_parked();
    cx.debug_bounds(part)
}

#[gpui::test]
fn a_typed_at_sign_shows_date_examples_in_a_row_as_tall_as_a_parsed_date(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));
    cx.simulate_window_resize(cx.window_handle(), size(px(1000.0), px(800.0)));
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");
    let caret = focused_text(&workspace, cx)
        .find("Ship feature ")
        .expect("task")
        + "Ship feature ".len();
    editor.update(cx, |ed, cx| ed.jump_to_offset(caret, cx));

    type_into_focused_editor(&workspace, cx, "@");
    assert!(popover_part(cx, "date-popover-examples").is_some());
    let calendar = popover_part(cx, "date-popover-calendar").expect("calendar");

    type_into_focused_editor(&workspace, cx, "tomorrow");
    editor.read_with(cx, |ed, _| {
        assert_eq!(ed.inline_popover_date_query(), Some("tomorrow"));
    });
    let parsed = popover_part(cx, "date-popover-calendar").expect("calendar");
    assert_eq!(parsed.origin.y, calendar.origin.y);
}

#[gpui::test]
fn an_empty_date_field_leaves_the_examples_to_its_placeholder(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/alpha.md"));
    cx.simulate_window_resize(cx.window_handle(), size(px(1000.0), px(800.0)));
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("editor");
    editor.update(cx, |ed, cx| ed.open_date_popover(cx));

    assert!(popover_part(cx, "date-popover-calendar").is_some());
    assert!(popover_part(cx, "date-popover-examples").is_none());
}
