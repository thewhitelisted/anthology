use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anthology_app::caret_blink::{BLINK_OFF, INPUT_HOLD};
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::workspace_view::{PALETTE_W, SEARCH_W};
use anthology_app::{
    ActiveModal, CommandRegistry, EditorState, FileEntry, FullTextSearchState, IndexingProgress,
    OpenCommandPalette, OpenFileFinder, OpenFullTextSearch, QuickOpenMode, Session, SessionPane,
    SessionTab, SplitRight, VaultSearchIndex, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys, collect_vault_notes, rank_commands, rank_files,
};
use gpui::{Entity, TestAppContext, VisualTestContext};

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("projects")).expect("mkdir projects");
    fs::create_dir_all(dir.path().join("journal")).expect("mkdir journal");
    fs::create_dir_all(dir.path().join(".hidden")).expect("mkdir hidden");
    fs::write(
        dir.path().join("projects/alpha.md"),
        "# Alpha Plan\n\nFirst paragraph.\nTarget needle appears here.\n",
    )
    .expect("write alpha");
    fs::write(
        dir.path().join("projects/beta.md"),
        "# Beta Notes\n\nAnother note about Needle case.\n",
    )
    .expect("write beta");
    fs::write(
        dir.path().join("journal/2026-12-25.md"),
        "# Daily Log\n\nReviewed fuzzy finder and command palette.\n",
    )
    .expect("write journal");
    fs::write(dir.path().join("readme.txt"), "not markdown\n").expect("write txt");
    fs::write(dir.path().join(".hidden/secret.md"), "# Secret\n").expect("write hidden");
    dir
}

fn open_vault_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
    initial: Option<EditorState>,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let vault = DiskVault::open(root).expect("open disk vault");
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let view = WorkspaceView::new(
            Some(Box::new(vault) as Box<dyn VaultSource>),
            initial,
            None,
            window,
            cx,
        );
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn focused_path(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Option<PathBuf> {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    })
}

fn focused_caret(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Option<usize> {
    workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .map(|ed| ed.read(cx).note().text().cursor_offset())
    })
}

fn modal_query(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Option<String> {
    workspace.read_with(cx, |ws, _| ws.modal_query().map(str::to_owned))
}

#[test]
fn modal_widths_match_design_tokens() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("tokens")).expect("json");
    assert_eq!(
        tokens["size"]["palette_w"].as_f64(),
        Some(f64::from(PALETTE_W))
    );
    assert_eq!(
        tokens["size"]["search_w"].as_f64(),
        Some(f64::from(SEARCH_W))
    );
}

#[test]
fn fuzzy_finder_collects_only_listed_markdown_and_ranks_best_match_first() {
    let dir = seed_vault();
    let vault = DiskVault::open(dir.path()).expect("open vault");
    let entries = collect_vault_notes(&vault);
    let displays: Vec<&str> = entries.iter().map(|e| e.display.as_str()).collect();
    assert_eq!(
        displays,
        vec![
            "journal/2026-12-25.md",
            "projects/alpha.md",
            "projects/beta.md",
        ]
    );

    let ranked = rank_files(&entries, "alpha");
    assert_eq!(ranked.len(), 1);
    assert_eq!(ranked[0].entry.display, "projects/alpha.md");
    assert!(!ranked[0].indices.is_empty());

    let more = vec![
        FileEntry::from_relative(PathBuf::from("notes/deep/my_alpha_archive.md")),
        FileEntry::from_relative(PathBuf::from("alpha.md")),
    ];
    let exact_first = rank_files(&more, "alpha");
    assert_eq!(exact_first[0].entry.display, "alpha.md");
}

#[test]
fn command_palette_ranks_by_label_and_command_name() {
    let registry = CommandRegistry::new();
    let entries = registry.entries();
    let vim_matches = rank_commands(&entries, "vim");
    assert!(!vim_matches.is_empty());
    assert_eq!(vim_matches[0].info.name.as_str(), "view.toggle_vim");

    let by_name = rank_commands(&entries, "workspace.split");
    assert!(!by_name.is_empty());
    assert_eq!(by_name[0].info.name.as_str(), "workspace.split_right");
}

#[test]
fn fts5_search_returns_line_numbers_offsets_and_case_sensitivity() {
    let dir = seed_vault();
    let vault = DiskVault::open(dir.path()).expect("open vault");
    let index = VaultSearchIndex::build_for_vault(&vault).expect("build index");

    let mut state = FullTextSearchState::new();
    state.set_query("needle", Some(&index));
    assert_eq!(state.matches().len(), 2);

    let alpha_hit = state
        .matches()
        .iter()
        .find(|hit| hit.display_path == "projects/alpha.md")
        .expect("alpha hit");
    assert_eq!(alpha_hit.line, 4);
    let alpha_body = fs::read_to_string(dir.path().join("projects/alpha.md")).expect("read alpha");
    assert_eq!(
        &alpha_body[alpha_hit.byte_offset..alpha_hit.byte_offset + "needle".len()],
        "needle"
    );

    state.set_query("Needle", Some(&index));
    state.toggle_case_sensitive(Some(&index));
    assert!(state.case_sensitive());
    assert_eq!(state.matches().len(), 1);
    assert_eq!(state.matches()[0].display_path, "projects/beta.md");
}

#[test]
fn session_json_round_trips_and_rejects_corrupt_or_wrong_version() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("state/session.json");
    let session = Session {
        version: anthology_app::SESSION_VERSION,
        focused_pane: 1,
        panes: vec![
            SessionPane {
                active_tab: 0,
                tabs: vec![SessionTab {
                    path: "projects/alpha.md".to_owned(),
                    cursor_offset: 12,
                }],
            },
            SessionPane {
                active_tab: 0,
                tabs: vec![SessionTab {
                    path: "projects/beta.md".to_owned(),
                    cursor_offset: 7,
                }],
            },
        ],
        sidebar_open: false,
        sidebar_width: None,
        window_bounds: None,
    };
    session.save(&path).expect("save session");
    let loaded = Session::load(&path).expect("load session");
    assert_eq!(loaded, session);

    fs::write(&path, b"{not valid json").expect("corrupt");
    assert!(Session::load(&path).is_none());

    let wrong = Session {
        version: 999,
        ..session
    };
    wrong.save(&path).expect("save wrong version");
    assert!(Session::load(&path).is_none());
}

#[gpui::test]
fn fuzzy_finder_filters_navigates_opens_focuses_existing_and_splits(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let beta_path = fs::canonicalize(dir.path().join("projects/beta.md")).expect("canon beta");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);

    cx.dispatch_action(OpenFileFinder);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(""));
    assert_eq!(workspace.read_with(cx, |ws, _| ws.modal_result_count()), 3);

    cx.simulate_keystrokes("ctrl-n");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.modal_selected_index()),
        Some(1)
    );
    cx.simulate_keystrokes("ctrl-p");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.modal_selected_index()),
        Some(0)
    );

    cx.simulate_keystrokes("a l p h a");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.modal_result_count()), 1);
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();

    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(focused_path(&workspace, cx), Some(alpha_path.clone()));
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);

    cx.dispatch_action(OpenFileFinder);
    cx.simulate_keystrokes("b e t a enter");
    cx.run_until_parked();
    assert_eq!(focused_path(&workspace, cx), Some(beta_path));
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 2);

    cx.dispatch_action(OpenFileFinder);
    cx.simulate_keystrokes("a l p h a enter");
    cx.run_until_parked();
    assert_eq!(focused_path(&workspace, cx), Some(alpha_path));
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 2);

    cx.dispatch_action(OpenFileFinder);
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
}

#[gpui::test]
fn command_palette_filters_and_executes_registered_commands(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = dir.path().join("projects/alpha.md");
    let state = EditorState::open_file(&alpha_path).expect("open alpha");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some(state));

    let vim_before = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .expect("editor")
            .read(cx)
            .vim()
            .is_enabled()
    });
    assert!(!vim_before);

    cx.dispatch_action(OpenCommandPalette);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Commands)
    );
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(">"));

    cx.simulate_keystrokes("v i m");
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(">vim"));
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();

    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    let vim_after = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .expect("editor")
            .read(cx)
            .vim()
            .is_enabled()
    });
    assert!(vim_after);

    cx.dispatch_action(OpenFileFinder);
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    cx.simulate_keystrokes("> s p l i t");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Commands)
    );
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(">split"));
    cx.simulate_keystrokes("backspace backspace backspace backspace backspace backspace");
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(""));
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    cx.simulate_keystrokes("escape");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
}

#[gpui::test]
fn an_empty_search_has_no_results_list_until_a_query_is_typed(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (_workspace, cx) = open_vault_workspace(cx, dir.path(), None);
    cx.dispatch_action(OpenFullTextSearch);
    cx.run_until_parked();
    assert!(cx.debug_bounds("workspace-modal-card").is_some());
    assert!(cx.debug_bounds("workspace-modal-list").is_none());

    cx.simulate_keystrokes("T a r g e t");
    cx.run_until_parked();
    assert!(cx.debug_bounds("workspace-modal-list").is_some());
}

#[gpui::test]
fn an_empty_search_still_shows_indexing_progress(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);
    workspace.update(cx, |ws, cx| {
        ws.set_indexing_progress(Some(IndexingProgress::new(1, 3)), cx);
    });
    cx.dispatch_action(OpenFullTextSearch);
    cx.run_until_parked();
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(""));
    assert!(cx.debug_bounds("indexing-progress").is_some());
}

#[gpui::test]
fn full_text_search_jumps_straight_to_matching_note_and_offset(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let alpha_body = fs::read_to_string(&alpha_path).expect("read alpha");
    let expected_offset = alpha_body.find("Target needle").expect("find target");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);

    cx.dispatch_action(OpenFullTextSearch);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::FullTextSearch)
    );

    cx.simulate_keystrokes("T a r g e t space n e e d l e");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.modal_result_count()), 1);

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();

    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(focused_path(&workspace, cx), Some(alpha_path));
    assert_eq!(focused_caret(&workspace, cx), Some(expected_offset));
}

#[gpui::test]
fn session_persists_tabs_and_restores_while_skipping_deleted_files(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let session_dir = tempfile::tempdir().expect("session dir");
    let session_path = session_dir.path().join("session.json");
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let beta_path = fs::canonicalize(dir.path().join("projects/beta.md")).expect("canon beta");
    let journal_path =
        fs::canonicalize(dir.path().join("journal/2026-12-25.md")).expect("canon journal");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);
    workspace.update(cx, |ws, _| ws.set_session_path(session_path.clone()));

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(&alpha_path, false, Some(18), window, cx));
        assert!(ws.open_note_path(&beta_path, false, Some(10), window, cx));
        assert!(ws.open_note_path(&journal_path, false, Some(5), window, cx));
    });
    cx.dispatch_action(SplitRight);
    cx.run_until_parked();

    assert!(session_path.exists());
    let saved = Session::load(&session_path).expect("saved session");
    assert_eq!(saved.panes.len(), 2);
    assert_eq!(saved.panes[0].tabs.len(), 3);
    assert_eq!(saved.panes[0].tabs[0].cursor_offset, 18);

    fs::remove_file(&beta_path).expect("delete beta");

    let (restored_ws, cx2) = open_vault_workspace(cx, dir.path(), None);
    let skipped = restored_ws.update_in(cx2, |ws, window, cx| {
        ws.restore_session_file(&session_path, window, cx)
    });
    cx2.run_until_parked();

    assert_eq!(skipped, 1);
    assert_eq!(restored_ws.read_with(cx2, |ws, _| ws.pane_count()), 2);
    assert_eq!(restored_ws.read_with(cx2, |ws, _| ws.tab_count()), 3);
    assert_eq!(focused_path(&restored_ws, cx2), Some(journal_path));
    assert_eq!(focused_caret(&restored_ws, cx2), Some(5));
}

#[gpui::test]
fn keybindings_open_modals_and_cmd_enter_opens_in_split(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let state = EditorState::open_file(&alpha_path).expect("open alpha");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some(state));

    cx.simulate_keystrokes("cmd-o");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    cx.simulate_keystrokes("escape");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);

    cx.simulate_keystrokes("cmd-p b e t a cmd-enter");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.pane_count()), 2);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 2);

    cx.simulate_keystrokes("cmd-shift-p");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Commands)
    );
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(">"));
    cx.simulate_keystrokes("cmd-shift-f");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::FullTextSearch)
    );
    cx.simulate_keystrokes("escape");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
}

#[gpui::test]
fn full_text_search_sees_newly_saved_edits(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let state = EditorState::open_file(&alpha_path).expect("open alpha");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some(state));

    cx.dispatch_action(OpenFullTextSearch);
    cx.simulate_keystrokes("z e p h y r");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.modal_result_count()), 0);
    cx.simulate_keystrokes("escape");

    let editor = workspace.read_with(cx, |ws, _| ws.focused_editor().cloned().expect("editor"));
    editor.update(cx, |ed, cx| {
        ed.state().insert_text("zephyr ");
        cx.notify();
    });
    cx.simulate_keystrokes("cmd-s");
    cx.run_until_parked();

    cx.dispatch_action(OpenFullTextSearch);
    cx.simulate_keystrokes("z e p h y r");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.modal_result_count()), 1);
}

#[gpui::test]
fn session_restore_clamps_stale_cursor_offsets_on_shrunk_utf8_files(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let session_dir = tempfile::tempdir().expect("session dir");
    let session_path = session_dir.path().join("session.json");
    let alpha_path = dir.path().join("projects/alpha.md");
    fs::write(&alpha_path, "caf\u{e9}\n").expect("shrink alpha");

    let stale = Session {
        version: anthology_app::SESSION_VERSION,
        focused_pane: 0,
        panes: vec![SessionPane {
            active_tab: 0,
            tabs: vec![SessionTab {
                path: "projects/alpha.md".to_owned(),
                cursor_offset: 9999,
            }],
        }],
        sidebar_open: false,
        sidebar_width: None,
        window_bounds: None,
    };
    stale.save(&session_path).expect("save stale session");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), None);
    let skipped = workspace.update_in(cx, |ws, window, cx| {
        ws.restore_session_file(&session_path, window, cx)
    });
    cx.run_until_parked();

    assert_eq!(skipped, 0);
    assert_eq!(focused_caret(&workspace, cx), Some("caf\u{e9}\n".len()));
}

#[gpui::test]
fn repeated_modal_shortcuts_toggle_close_and_switch_modes(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let state = EditorState::open_file(&alpha_path).expect("open alpha");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some(state));

    cx.simulate_keystrokes("cmd-p");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::QuickOpen)
    );
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    cx.simulate_keystrokes("cmd-p");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);

    cx.simulate_keystrokes("cmd-o");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    cx.simulate_keystrokes("cmd-o");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);

    cx.simulate_keystrokes("cmd-p");
    cx.simulate_keystrokes("cmd-shift-p");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Commands)
    );
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(">"));
    cx.simulate_keystrokes("cmd-shift-p");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);

    cx.simulate_keystrokes("cmd-shift-p");
    cx.simulate_keystrokes("cmd-p");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.quick_open_mode()),
        Some(QuickOpenMode::Files)
    );
    assert_eq!(modal_query(&workspace, cx).as_deref(), Some(""));
    cx.simulate_keystrokes("cmd-p");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);

    cx.simulate_keystrokes("cmd-shift-f");
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::FullTextSearch)
    );
    cx.simulate_keystrokes("cmd-shift-f");
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
}

#[gpui::test]
fn modal_caret_is_visible_on_open_blinks_and_resets_on_input(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let alpha_path = fs::canonicalize(dir.path().join("projects/alpha.md")).expect("canon alpha");
    let state = EditorState::open_file(&alpha_path).expect("open alpha");
    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some(state));
    workspace.update(cx, |ws, cx| ws.set_reduced_motion(false, cx));

    assert!(!workspace.read_with(cx, |ws, _| ws.modal_caret_visible(Instant::now())));

    cx.simulate_keystrokes("cmd-p");
    let opened = Instant::now();
    assert!(workspace.read_with(cx, |ws, _| ws.modal_caret_visible(opened)));
    assert!(!workspace.read_with(cx, |ws, _| {
        ws.modal_caret_visible(opened + INPUT_HOLD + Duration::from_millis(50))
    }));
    assert!(workspace.read_with(cx, |ws, _| {
        ws.modal_caret_visible(opened + INPUT_HOLD + BLINK_OFF + Duration::from_millis(50))
    }));

    cx.simulate_keystrokes("a");
    let typed = Instant::now();
    assert!(workspace.read_with(cx, |ws, _| ws.modal_caret_visible(typed)));

    cx.simulate_keystrokes("escape");
    assert!(!workspace.read_with(cx, |ws, _| ws.modal_caret_visible(Instant::now())));

    cx.simulate_keystrokes("cmd-shift-f");
    let search_opened = Instant::now();
    assert!(workspace.read_with(cx, |ws, _| ws.modal_caret_visible(search_opened)));
    assert!(!workspace.read_with(cx, |ws, _| {
        ws.modal_caret_visible(search_opened + INPUT_HOLD + Duration::from_millis(50))
    }));
    cx.simulate_keystrokes("escape");
    assert!(!workspace.read_with(cx, |ws, _| ws.modal_caret_visible(Instant::now())));
}
