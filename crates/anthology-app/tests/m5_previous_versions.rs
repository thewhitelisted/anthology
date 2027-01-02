use std::cell::Cell;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::rc::Rc;
use std::time::Duration;

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    CommandRegistry, EditorState, PANEL_HEADER_H, SIDE_PANEL_W, SnapshotService, SplitRight,
    ToggleVersionsPanel, VERSION_ROW_H, VaultDbVersionSink, WorkspaceView, bind_editor_keys,
    bind_quit, bind_workspace_keys,
};
use anthology_git::{
    DirtyPath, SNAPSHOT_INTERVAL_MS, SnapshotEngine, SnapshotOptions, StatCache, VersionSource,
    rebuild_versions_from_ref,
};
use anthology_vault::db::VaultDb;
use anthology_vim::{CommandName, Mode};
use gpui::{Context, Entity, Focusable, TestAppContext, VisualTestContext};

const FAKE_START_MS: u64 = 4_000_000_000_000;

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("note.md"), "# Note\n\nVersion one line.\n").expect("write note");
    fs::write(dir.path().join("other.md"), "# Other\n\nSecond note.\n").expect("write other");
    dir
}

fn open_vault_with_snapshots<'a>(
    cx: &'a mut TestAppContext,
    vault_root: &Path,
    external_repo_dir: &Path,
    initial_file: &Path,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let vault = DiskVault::open(vault_root).expect("open vault");
    let state = EditorState::open_file(initial_file).expect("open initial file");
    let external = external_repo_dir.to_path_buf();
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let mut view = WorkspaceView::new(
            Some(Box::new(vault) as Box<dyn VaultSource>),
            Some(state),
            None,
            window,
            cx,
        );
        view.init_snapshots_in_memory(&external, window, cx)
            .expect("init snapshots");
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn record_now(ws: &WorkspaceView, paths: &[&str], cx: &mut Context<WorkspaceView>) {
    for path in paths {
        ws.mark_path_dirty(*path, cx);
    }
    let versions = ws.vault_versions().expect("versions").clone();
    versions.update(cx, |versions, cx| {
        versions.save_now(cx);
    });
}

fn use_fake_clock(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Rc<Cell<u64>> {
    let now = Rc::new(Cell::new(FAKE_START_MS));
    let clock = Rc::clone(&now);
    workspace.update(cx, |ws, cx| {
        ws.vault_versions()
            .expect("versions")
            .update(cx, |versions, _| {
                versions.restart_with_clock(Rc::new(move || clock.get()));
            });
    });
    now
}

fn preview_selected(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) {
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.preview_selected_version(window, cx));
    });
    cx.run_until_parked();
}

fn focused_text(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> String {
    let editor = workspace.read_with(cx, |ws, _| {
        ws.focused_editor().expect("focused editor").clone()
    });
    editor.update(cx, |ed, _| ed.state().content().expect("editable").text())
}

fn preview_text(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> String {
    let editor = workspace.read_with(cx, |ws, _| {
        ws.preview_editor().expect("preview editor").clone()
    });
    editor.update(cx, |ed, _| ed.state().content().expect("editable").text())
}

fn git_cmd(dir: &Path, args: &[&str]) {
    let status = Command::new("git")
        .current_dir(dir)
        .args(args)
        .env("GIT_AUTHOR_NAME", "Tester")
        .env("GIT_AUTHOR_EMAIL", "tester@example.com")
        .env("GIT_COMMITTER_NAME", "Tester")
        .env("GIT_COMMITTER_EMAIL", "tester@example.com")
        .status()
        .expect("run git");
    assert!(status.success(), "git {:?} failed", args);
}

#[test]
fn versions_panel_dimensions_match_design_tokens() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("tokens")).expect("json");
    assert_eq!(
        tokens["size"]["side_panel_w"].as_f64(),
        Some(f64::from(SIDE_PANEL_W))
    );
    assert_eq!(
        tokens["size"]["panel_header_h"].as_f64(),
        Some(f64::from(PANEL_HEADER_H))
    );
    assert_eq!(
        tokens["size"]["version_row_h"].as_f64(),
        Some(f64::from(VERSION_ROW_H))
    );
}

#[test]
fn version_sink_persists_and_rebuilds_from_snapshot_ref() {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let mut engine = SnapshotEngine::open_or_init(
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        StatCache::new(),
    )
    .expect("open engine");
    let (mut db, _) = VaultDb::open_in_memory().expect("open db");

    let mut sink = VaultDbVersionSink::new(&mut db);
    let first = engine
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at_seconds(1_700_000_100),
            &mut sink,
        )
        .expect("first snapshot");
    assert!(first.commit_oid.is_some());

    fs::write(
        vault_dir.path().join("note.md"),
        "# Note\n\nVersion one line.\nVersion two added.\n",
    )
    .expect("write v2");
    let second = engine
        .snapshot_dirty(
            &[DirtyPath::file("note.md")],
            &SnapshotOptions::at_seconds(1_700_000_200),
            &mut sink,
        )
        .expect("second snapshot");
    assert!(second.commit_oid.is_some());
    assert_eq!(db.list_file_versions("note.md").expect("list").len(), 2);

    db.replace_file_versions(&[], None).expect("clear");
    assert_eq!(db.count_file_versions().expect("count"), 0);

    let rebuilt = rebuild_versions_from_ref(
        engine.snapshot_repo(),
        &mut VaultDbVersionSink::new(&mut db),
    )
    .expect("rebuild");
    assert_eq!(rebuilt, 2);
    let rows = db
        .list_file_versions("note.md")
        .expect("list after rebuild");
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].timestamp, 1_700_000_200);
    assert_eq!(rows[1].timestamp, 1_700_000_100);
}

#[test]
fn snapshot_service_lists_auto_snapshots_and_git_commits_with_diff_stats() {
    let vault_dir = seed_vault();
    git_cmd(vault_dir.path(), &["init"]);
    git_cmd(vault_dir.path(), &["add", "note.md"]);
    git_cmd(vault_dir.path(), &["commit", "-m", "initial commit"]);

    fs::write(
        vault_dir.path().join("note.md"),
        "# Note\n\nVersion one line.\nGit commit line.\n",
    )
    .expect("write git v2");
    git_cmd(vault_dir.path(), &["add", "note.md"]);
    git_cmd(vault_dir.path(), &["commit", "-m", "add git line"]);

    let repo_dir = tempfile::tempdir().expect("external dir");
    let mut service =
        SnapshotService::open_in_memory_db(vault_dir.path(), &repo_dir.path().join("repo.git"))
            .expect("open service");

    service.record_paths(&["note.md"]).expect("snap 1");

    fs::write(
        vault_dir.path().join("note.md"),
        "# Note\n\nVersion one line.\nSnapshot replaced line.\nExtra line.\n",
    )
    .expect("write snap v2");
    service.record_paths(&["note.md"]).expect("snap 2");

    let (snapshots, git_commits) = service
        .load_versions_for_path("note.md", 50)
        .expect("load versions");
    assert_eq!(snapshots.len(), 2);
    assert_eq!(snapshots[0].source, VersionSource::Snapshot);
    let snap_stats = snapshots[0].stats.expect("snapshot stats");
    assert_eq!(snap_stats.added, 2);
    assert_eq!(snap_stats.removed, 1);

    assert_eq!(git_commits.len(), 2);
    assert_eq!(git_commits[0].source, VersionSource::GitCommit);
    assert_eq!(git_commits[0].summary, "add git line");
    let git_stats = git_commits[0].stats.expect("git stats");
    assert_eq!(git_stats.added, 1);
    assert_eq!(git_stats.removed, 0);
}

#[test]
fn command_registry_registers_versions_toggle() {
    let registry = CommandRegistry::new();
    let cmd = CommandName::new("versions.toggle").expect("valid command name");
    let entries = registry.entries();
    let found = entries.iter().find(|info| info.name == cmd);
    assert!(found.is_some());
    assert_eq!(registry.shortcut(&cmd), Some("\u{2325}\u{2318}H"));
}

#[gpui::test]
fn saving_gives_no_version_and_a_tab_switch_gives_one_after_five_minutes(cx: &mut TestAppContext) {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let note_path = vault_dir.path().join("note.md");
    let other_path = vault_dir.path().join("other.md");
    let (workspace, cx) = open_vault_with_snapshots(
        cx,
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        &note_path,
    );

    let clock = use_fake_clock(&workspace, cx);
    workspace.update_in(cx, |ws, _, cx| {
        record_now(ws, &["note.md"], cx);
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| {
            let len = ed.state().content().expect("c").len_bytes();
            ed.state().set_caret(len);
            ed.state().insert_text("Added on save.\n");
            let save_cmd = CommandName::new("file.save").expect("save cmd");
            ed.execute_command(&save_cmd, cx);
        });
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| {
        ws.open_note_path(&other_path, false, None, window, cx);
        ws.open_note_path(&note_path, false, None, window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        let count = ws
            .snapshot_service(cx)
            .expect("service")
            .db()
            .count_file_versions();
        assert_eq!(count.expect("count"), 1);
        assert!(ws.vault_versions().expect("versions").read(cx).is_dirty());
    });
    clock.set(clock.get() + SNAPSHOT_INTERVAL_MS);

    fs::write(
        &note_path,
        "# Note\n\nVersion one line.\nAdded on save.\nTab switch edit.\n",
    )
    .expect("write before tab switch");
    workspace.update_in(cx, |ws, window, cx| {
        ws.mark_path_dirty("note.md", cx);
        ws.open_note_path(&other_path, false, None, window, cx);
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| {
        ws.open_note_path(&note_path, false, None, window, cx);
        ws.toggle_versions_panel(window, cx);
    });
    cx.run_until_parked();

    workspace.read_with(cx, |ws, _| {
        assert!(ws.versions_panel_open());
        assert_eq!(ws.versions_panel().snapshots().len(), 2);
        let latest_stats = ws.versions_panel().snapshots()[0]
            .stats
            .expect("latest stats");
        assert_eq!(latest_stats.added, 2);
        assert_eq!(latest_stats.removed, 0);
    });
}

#[gpui::test]
fn idle_timer_snapshots_dirty_paths(cx: &mut TestAppContext) {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let note_path = vault_dir.path().join("note.md");
    let (workspace, cx) = open_vault_with_snapshots(
        cx,
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        &note_path,
    );

    workspace.update_in(cx, |ws, _, cx| {
        ws.vault_versions()
            .expect("versions")
            .update(cx, |versions, _| {
                versions.set_idle_delay(Duration::from_millis(50));
            });
        ws.mark_path_dirty("note.md", cx);
    });

    cx.background_executor
        .advance_clock(Duration::from_millis(60));
    cx.run_until_parked();

    workspace.read_with(cx, |ws, cx| {
        let service = ws.snapshot_service(cx).expect("service");
        assert!(!ws.vault_versions().expect("versions").read(cx).is_dirty());
        assert_eq!(
            service
                .db()
                .list_file_versions("note.md")
                .expect("versions")
                .len(),
            1
        );
    });
}

#[gpui::test]
fn versions_panel_keyboard_nav_preview_and_esc_level_7_in_standard_and_vim_modes(
    cx: &mut TestAppContext,
) {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let note_path = vault_dir.path().join("note.md");
    let (workspace, cx) = open_vault_with_snapshots(
        cx,
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        &note_path,
    );

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| ed.set_vim_enabled(false, cx));
        record_now(ws, &["note.md"], cx);
    });
    cx.run_until_parked();

    fs::write(&note_path, "# Note\n\nVersion two content.\n").expect("write v2");
    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, _| {
            let _ = ed.state().reload_from_disk();
        });
        record_now(ws, &["note.md"], cx);
    });
    cx.run_until_parked();
    cx.run_until_parked();

    cx.dispatch_action(ToggleVersionsPanel);
    cx.run_until_parked();

    workspace.read_with(cx, |ws, _| {
        assert!(ws.versions_panel_open());
        assert_eq!(ws.versions_panel().selected_index(), 0);
        assert_eq!(ws.versions_panel().snapshots().len(), 2);
    });

    cx.simulate_keystrokes("j");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.versions_panel().selected_index(), 1);
    });

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    let preview_ed = workspace.read_with(cx, |ws, _| {
        assert!(ws.is_previewing_version());
        ws.preview_editor().expect("preview").clone()
    });
    assert!(preview_ed.update(cx, |ed, _| ed.state().is_read_only()));
    assert_eq!(
        preview_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert!(!ws.is_previewing_version());
    });

    workspace.update_in(cx, |ws, window, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| ed.set_vim_enabled(true, cx));
        ws.toggle_versions_panel(window, cx);
    });
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.versions_panel_open()));

    cx.simulate_keystrokes(": V e r s i o n s enter");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert!(ws.versions_panel_open());
    });

    cx.simulate_keystrokes("j enter");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_previewing_version()));

    cx.simulate_keystrokes("v");
    cx.run_until_parked();
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(
        workspace.read_with(cx, |ws, _| ws.is_previewing_version()),
        "Esc level 5 should exit Visual mode without closing preview"
    );

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(
        !workspace.read_with(cx, |ws, _| ws.is_previewing_version()),
        "Esc level 7 in Normal mode should exit preview back to current"
    );
}

#[gpui::test]
fn restore_takes_pre_snapshot_and_is_undoable_as_one_transaction(cx: &mut TestAppContext) {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let note_path = vault_dir.path().join("note.md");
    let (workspace, cx) = open_vault_with_snapshots(
        cx,
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        &note_path,
    );

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| ed.set_vim_enabled(false, cx));
        record_now(ws, &["note.md"], cx);
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, _| {
            ed.state()
                .replace_all_as_transaction("# Note\n\nCurrent unsaved edits.\n");
        });
    });
    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nCurrent unsaved edits.\n"
    );

    workspace.update_in(cx, |ws, window, cx| {
        ws.toggle_versions_panel(window, cx);
    });
    preview_selected(&workspace, cx);
    assert_eq!(
        preview_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.restore_previewed_version(window, cx));
    });
    cx.run_until_parked();

    assert!(!workspace.read_with(cx, |ws, _| ws.is_previewing_version()));
    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );

    workspace.read_with(cx, |ws, cx| {
        let service = ws.snapshot_service(cx).expect("service");
        let versions = service
            .db()
            .list_file_versions("note.md")
            .expect("versions");
        assert_eq!(
            versions.len(),
            2,
            "restore must take a pre-snapshot of the current buffer before applying restored text"
        );
        let pre_snap_text = service
            .read_version_utf8(&versions[0].blob_oid)
            .expect("read pre-snapshot");
        assert_eq!(pre_snap_text, "# Note\n\nCurrent unsaved edits.\n");
    });

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| {
            let undo_cmd = CommandName::new("edit.undo").expect("undo");
            ed.execute_command(&undo_cmd, cx);
        });
    });
    cx.run_until_parked();

    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nCurrent unsaved edits.\n"
    );
}

#[gpui::test]
fn preview_clears_on_split_right_pane_focus_switch_and_refused_window_close(
    cx: &mut TestAppContext,
) {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let note_path = vault_dir.path().join("note.md");
    let other_path = vault_dir.path().join("other.md");
    let (workspace, cx) = open_vault_with_snapshots(
        cx,
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        &note_path,
    );

    let clock = use_fake_clock(&workspace, cx);
    workspace.update_in(cx, |ws, _, cx| {
        record_now(ws, &["note.md", "other.md"], cx);
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| {
        ws.toggle_versions_panel(window, cx);
    });
    preview_selected(&workspace, cx);
    assert!(workspace.read_with(cx, |ws, _| ws.is_previewing_version()));

    let first_pane_editor = workspace.read_with(cx, |ws, _| {
        ws.focused_editor().expect("focused editor").clone()
    });
    cx.dispatch_action(SplitRight);
    cx.run_until_parked();
    let (is_previewing, split_focused) = workspace.update_in(cx, |ws, window, cx| {
        let focused = ws
            .focused_editor()
            .is_some_and(|ed| ed.focus_handle(cx).is_focused(window));
        (ws.is_previewing_version(), focused)
    });
    assert!(
        !is_previewing,
        "split right must clear active version preview"
    );
    assert!(split_focused, "split right must focus the new pane editor");

    workspace.update_in(cx, |ws, window, cx| {
        ws.open_note_path(&other_path, false, None, window, cx);
        ws.refresh_versions_panel(cx);
    });
    preview_selected(&workspace, cx);
    assert!(workspace.read_with(cx, |ws, _| ws.is_previewing_version()));

    fs::write(&other_path, "# Other\n\nSecond pane switch edit.\n").expect("write other 2");
    workspace.update_in(cx, |ws, _, cx| {
        ws.mark_path_dirty("other.md", cx);
    });
    clock.set(clock.get() + SNAPSHOT_INTERVAL_MS);
    let first_focus = first_pane_editor.read_with(cx, |ed, cx| ed.focus_handle(cx));
    assert_eq!(workspace.read_with(cx, |ws, _| ws.pane_count()), 2);
    cx.update(|window, cx| {
        window.activate_window();
        window.focus(&first_focus);
        let _ = window.draw(cx);
    });
    cx.run_until_parked();
    assert!(cx.update(|window, _| first_focus.is_focused(window)));
    workspace.read_with(cx, |ws, cx| {
        assert!(
            !ws.is_previewing_version(),
            "focusing another pane must clear active version preview"
        );
        assert!(
            !ws.vault_versions().expect("versions").read(cx).is_dirty(),
            "focusing another pane must record dirty paths once five minutes have passed"
        );
        assert_eq!(ws.versions_panel().rel_path(), Some("note.md"));
    });

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, _| {
            ed.state().insert_text("dirty ");
        });
        ws.refresh_versions_panel(cx);
    });
    preview_selected(&workspace, cx);
    assert!(workspace.read_with(cx, |ws, _| ws.is_previewing_version()));

    assert!(!cx.simulate_close());
    cx.run_until_parked();
    let (still_previewing, unsaved_focused) = workspace.update_in(cx, |ws, window, cx| {
        let focused = ws
            .focused_editor()
            .is_some_and(|ed| ed.focus_handle(cx).is_focused(window));
        (ws.is_previewing_version(), focused)
    });
    assert!(
        !still_previewing,
        "refused window close must clear active version preview"
    );
    assert!(
        unsaved_focused,
        "refused window close must focus the unsaved editor"
    );
}

#[gpui::test]
fn rollback_undo_redo_typing_save_and_split_sync_work_in_normal_and_vim_mode(
    cx: &mut TestAppContext,
) {
    let vault_dir = seed_vault();
    let repo_dir = tempfile::tempdir().expect("repo dir");
    let note_path = vault_dir.path().join("note.md");

    let (workspace, cx) = open_vault_with_snapshots(
        cx,
        vault_dir.path(),
        &repo_dir.path().join("repo.git"),
        &note_path,
    );

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| ed.set_vim_enabled(false, cx));
        record_now(ws, &["note.md"], cx);
    });
    cx.run_until_parked();

    let pane0_editor = workspace.read_with(cx, |ws, _| ws.focused_editor().cloned().expect("p0"));
    cx.dispatch_action(SplitRight);
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.pane_count()), 2);

    workspace.update_in(cx, |ws, _, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, _| {
            ed.state()
                .replace_all_as_transaction("# Note\n\nEdited before rollback.\n");
        });
    });

    workspace.update_in(cx, |ws, window, cx| {
        ws.toggle_versions_panel(window, cx);
    });
    preview_selected(&workspace, cx);

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.restore_previewed_version(window, cx));
    });
    cx.run_until_parked();

    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );
    let pane0_text = pane0_editor.read_with(cx, |ed, _| ed.note().text().text());
    assert_eq!(pane0_text, "# Note\n\nVersion one line.\n");

    cx.simulate_keystrokes("cmd-z");
    cx.run_until_parked();
    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nEdited before rollback.\n"
    );

    cx.simulate_keystrokes("cmd-shift-z");
    cx.run_until_parked();
    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );

    cx.simulate_keystrokes("X");
    cx.run_until_parked();
    assert_eq!(
        focused_text(&workspace, cx),
        "X# Note\n\nVersion one line.\n"
    );

    cx.simulate_keystrokes("cmd-s");
    cx.run_until_parked();
    assert_eq!(
        fs::read_to_string(&note_path).expect("saved note"),
        "X# Note\n\nVersion one line.\n"
    );

    workspace.update_in(cx, |ws, window, cx| {
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| ed.set_vim_enabled(true, cx));
        window.focus(&editor.focus_handle(cx));
    });
    cx.run_until_parked();

    cx.simulate_keystrokes("i");
    cx.simulate_keystrokes("V");
    cx.run_until_parked();
    let vim_mode_before = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor().expect("editor").read(cx).vim().mode()
    });
    assert_eq!(vim_mode_before, Mode::Insert);
    assert_eq!(
        focused_text(&workspace, cx),
        "XV# Note\n\nVersion one line.\n"
    );

    workspace.update_in(cx, |ws, window, cx| {
        ws.refresh_versions_panel(cx);
        let oldest = ws
            .versions_panel()
            .snapshots()
            .last()
            .cloned()
            .expect("oldest snapshot");
        assert!(ws.open_version_preview(oldest, window, cx));
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.restore_previewed_version(window, cx));
    });
    cx.run_until_parked();

    let (vim_mode_after, undo_open) = workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("editor").read(cx);
        (ed.vim().mode(), ed.vim().engine().undo_session_open())
    });
    assert_eq!(vim_mode_after, Mode::Normal);
    assert!(!undo_open);
    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );

    cx.simulate_keystrokes("u");
    cx.run_until_parked();
    assert_eq!(
        focused_text(&workspace, cx),
        "XV# Note\n\nVersion one line.\n"
    );

    cx.simulate_keystrokes("cmd-shift-z");
    cx.run_until_parked();
    assert_eq!(
        focused_text(&workspace, cx),
        "# Note\n\nVersion one line.\n"
    );

    cx.simulate_keystrokes("cmd-s");
    cx.run_until_parked();
    assert_eq!(
        fs::read_to_string(&note_path).expect("saved vim note"),
        "# Note\n\nVersion one line.\n"
    );
}
