use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    BANNER_H, BYTE_MARKER_RADIUS, CONFLICT_BANNER_TEXT, CommandRegistry, ConflictDiff,
    ConflictKeepMine, ConflictTakeTheirs, DEFAULT_AUTOSAVE_DELAY, DELETED_BANNER_TEXT,
    DELETED_CLOSE, DiffItem, DiffLineKind, DownloadState, EditorState, IndexingProgress,
    NonUtf8Span, NonUtf8View, Replacement, TAB_DOWNLOAD_RING, ToggleAgenda, ToggleBacklinks,
    VaultSearchIndex, WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys,
    evicted_banner_text,
};
use anthology_vault::watcher::{Item, Kind, Meta, WatchBatch, WatchEvent};
use anthology_vim::CommandName;
use gpui::{Entity, TestAppContext, VisualTestContext};

fn seed_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join("note.md"),
        "# Note\n\nOriginal line.\n- [ ] Initial task\n",
    )
    .expect("write note");
    fs::write(
        dir.path().join("other.md"),
        "# Other\n\nSee [Note](note.md).\n",
    )
    .expect("write other");
    dir
}

fn open_workspace<'a>(
    cx: &'a mut TestAppContext,
    vault_root: &Path,
    initial_file: &Path,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let vault = DiskVault::open(vault_root).expect("open vault");
    let search_index = VaultSearchIndex::build_for_vault(&vault).expect("build search index");
    let state = EditorState::open_file(initial_file).expect("open initial file");
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let mut view = WorkspaceView::new(
            Some(Box::new(vault) as Box<dyn VaultSource>),
            Some(state),
            None,
            window,
            cx,
        );
        view.set_search_index(search_index);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn focused_editor(
    workspace: &Entity<WorkspaceView>,
    cx: &mut VisualTestContext,
) -> Entity<anthology_app::EditorView> {
    workspace.read_with(cx, |ws, _| {
        ws.focused_editor().expect("focused editor").clone()
    })
}

#[test]
fn integrity_dimensions_match_design_tokens() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("tokens")).expect("json");
    assert_eq!(
        tokens["size"]["banner_h"].as_f64(),
        Some(f64::from(BANNER_H))
    );
    assert_eq!(
        tokens["radius"]["byte_marker"].as_f64(),
        Some(f64::from(BYTE_MARKER_RADIUS))
    );
    assert_eq!(
        tokens["size"]["tab_download_ring"].as_f64(),
        Some(f64::from(TAB_DOWNLOAD_RING))
    );
    assert_eq!(DEFAULT_AUTOSAVE_DELAY, Duration::from_millis(300));
}

#[test]
fn conflict_diff_computes_disk_to_buffer_with_word_marks_and_collapsed_gaps() {
    let disk = "\
line 1
line 2
line 3
line 4
line 5
line 6
line 7
line 8
hello disk world
line 10
line 11
line 12
line 13
line 14
line 15";
    let buffer = "\
line 1
line 2
line 3
line 4
line 5
line 6
line 7
line 8
hello buffer world
added extra line
line 10
line 11
line 12
line 13
line 14
line 15";

    let diff = ConflictDiff::compute(disk, buffer);
    assert_eq!(diff.added, 2);
    assert_eq!(diff.deleted, 1);
    assert_eq!(diff.summary_badge(), "+2 /\u{2212}1");

    let has_collapsed = diff
        .items
        .iter()
        .any(|item| matches!(item, DiffItem::Collapsed { count } if *count >= 3));
    assert!(has_collapsed, "unchanged gaps should be collapsed");

    let del_line = diff.items.iter().find_map(|item| match item {
        DiffItem::Line(line) if line.kind == DiffLineKind::Deleted => Some(line),
        _ => None,
    });
    let add_line = diff.items.iter().find_map(|item| match item {
        DiffItem::Line(line) if line.kind == DiffLineKind::Added => Some(line),
        _ => None,
    });
    let del_line = del_line.expect("deleted line");
    let add_line = add_line.expect("added line");
    assert_eq!(del_line.disk_line, Some(9));
    assert_eq!(del_line.buffer_line, None);
    assert_eq!(add_line.disk_line, None);
    assert_eq!(add_line.buffer_line, Some(9));
    assert!(
        del_line
            .segments
            .iter()
            .any(|s| s.emphasized && s.text == "disk")
    );
    assert!(
        add_line
            .segments
            .iter()
            .any(|s| s.emphasized && s.text == "buffer")
    );
}

#[test]
fn non_utf8_view_boxes_invalid_bytes_with_exact_count_and_first_line() {
    let raw = b"first valid line\nsecond \xFF line \xFE end\nthird line\n";
    let view = NonUtf8View::from_bytes(raw);
    assert_eq!(view.invalid_count, 2);
    assert_eq!(view.first_invalid_line, 2);
    assert_eq!(
        view.banner_text(),
        "Read-only: this file isn't valid UTF-8. Anthology can't edit it without risking your bytes. 2 invalid bytes are boxed below; the first is on line 2."
    );
    assert_eq!(
        view.status_bar_text(),
        "Not UTF-8 \u{00B7} read-only \u{00B7} 2 invalid bytes"
    );

    let bad_bytes: Vec<(u8, usize, String)> = view
        .lines
        .iter()
        .flat_map(|line| line.spans.iter())
        .filter_map(|span| match span {
            NonUtf8Span::BadByte { byte, offset } => {
                Some((*byte, *offset, NonUtf8Span::hex_label(*byte)))
            }
            NonUtf8Span::Text(_) => None,
        })
        .collect();
    assert_eq!(
        bad_bytes,
        vec![(0xFF, 24, "0xFF".to_owned()), (0xFE, 31, "0xFE".to_owned()),]
    );
}

#[gpui::test]
fn idle_autosave_saves_dirty_buffer_and_pauses_under_integrity_states(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);
    let editor = focused_editor(&workspace, cx);

    editor.update(cx, |ed, cx| {
        ed.state().set_caret(0);
        ed.state().insert_text("Autosaved prefix ");
        ed.schedule_autosave_if_needed(cx);
        assert!(ed.state().is_dirty());
        assert!(ed.has_pending_autosave());
    });

    cx.background_executor
        .advance_clock(Duration::from_millis(150));
    cx.run_until_parked();
    let disk_before = fs::read_to_string(&note_path).expect("read before 300ms");
    assert!(
        !disk_before.starts_with("Autosaved prefix "),
        "must not save before 300ms idle"
    );

    cx.background_executor
        .advance_clock(Duration::from_millis(200));
    cx.run_until_parked();
    let disk_after = fs::read_to_string(&note_path).expect("read after 300ms");
    assert!(
        disk_after.starts_with("Autosaved prefix "),
        "must autosave after 300ms idle"
    );
    editor.update(cx, |ed, _| {
        assert!(!ed.state().is_dirty());
        assert!(!ed.has_pending_autosave());
    });

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("Paused edit ");
        ed.state()
            .trigger_external_conflict(b"external change".to_vec());
        ed.schedule_autosave_if_needed(cx);
        assert!(!ed.has_pending_autosave());
        assert!(!ed.state().should_autosave());
    });
    cx.background_executor
        .advance_clock(Duration::from_millis(500));
    cx.run_until_parked();
    assert_eq!(
        fs::read_to_string(&note_path).expect("read under conflict"),
        disk_after
    );

    let uncreated_path = dir.path().join("never-created.md");
    let mut uncreated = EditorState::open_uncreated(uncreated_path.clone());
    uncreated.insert_text("draft");
    assert!(uncreated.is_dirty());
    assert!(
        !uncreated.should_autosave(),
        "uncreated :e buffer must not autosave"
    );
    uncreated.save().expect("explicit :w creates file");
    assert!(uncreated_path.exists());
    uncreated.insert_text(" more");
    assert!(
        uncreated.should_autosave(),
        "once created by :w, autosave activates"
    );
}

#[gpui::test]
fn external_edit_on_clean_buffer_reloads_as_single_undoable_transaction(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);
    let editor = focused_editor(&workspace, cx);

    let original = editor.update(cx, |ed, _| ed.state().text());
    let external = "# Note\n\nUpdated externally!\n- [ ] External task\n";
    fs::write(&note_path, external).expect("external write");

    workspace.update(cx, |ws, cx| {
        ws.handle_watch_batch(
            WatchBatch {
                events: vec![WatchEvent::Changed {
                    now: Item::new(Path::new("note.md"), Kind::File),
                }],
                ..Default::default()
            },
            cx,
        );
    });
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert_eq!(ed.state().text(), external);
        assert!(!ed.state().is_dirty());
        assert!(ed.state().conflict().is_none());
        assert!(ed.state().undo(), "external reload must be undoable");
        assert_eq!(ed.state().text(), original);
    });
}

#[gpui::test]
fn external_edit_on_dirty_buffer_shows_conflict_and_resolves_take_theirs_and_keep_mine(
    cx: &mut TestAppContext,
) {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);
    let editor = focused_editor(&workspace, cx);

    editor.update(cx, |ed, cx| {
        ed.state().set_caret(0);
        ed.state().insert_text("Local edit\n");
        ed.schedule_autosave_if_needed(cx);
        assert!(ed.state().is_dirty());
    });

    let external_v1 = "# Note\n\nExternal v1 line.\n";
    fs::write(&note_path, external_v1).expect("write external v1");

    workspace.update(cx, |ws, cx| {
        ws.handle_watch_batch(
            WatchBatch {
                events: vec![WatchEvent::Changed {
                    now: Item::new(Path::new("note.md"), Kind::File),
                }],
                ..Default::default()
            },
            cx,
        );
    });
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert!(ed.state().conflict().is_some());
        assert!(!ed.has_pending_autosave());
        assert_eq!(ed.state().status_message(), CONFLICT_BANNER_TEXT);
        let diff = ed.state().conflict_diff().expect("conflict diff");
        assert!(diff.added > 0);
    });

    cx.dispatch_action(ConflictTakeTheirs);
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert!(ed.state().conflict().is_none());
        assert!(!ed.state().is_dirty());
        assert_eq!(ed.state().text(), external_v1);
    });

    editor.update(cx, |ed, cx| {
        ed.state().set_caret(0);
        ed.state().insert_text("My winning line\n");
        ed.schedule_autosave_if_needed(cx);
    });
    let external_v2 = "# Note\n\nExternal v2 line.\n";
    fs::write(&note_path, external_v2).expect("write external v2");

    workspace.update(cx, |ws, cx| {
        ws.handle_watch_batch(
            WatchBatch {
                events: vec![WatchEvent::Changed {
                    now: Item::new(Path::new("note.md"), Kind::File),
                }],
                ..Default::default()
            },
            cx,
        );
    });
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert!(ed.state().conflict().is_some());
    });

    let expected_mine = editor.update(cx, |ed, _| ed.state().text());
    cx.dispatch_action(ConflictKeepMine);
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert!(ed.state().conflict().is_none());
        assert!(!ed.state().is_dirty());
    });
    assert_eq!(
        fs::read_to_string(&note_path).expect("read after keep mine"),
        expected_mine
    );

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("After resolve ");
        ed.schedule_autosave_if_needed(cx);
        assert!(ed.has_pending_autosave());
    });
    cx.background_executor
        .advance_clock(Duration::from_millis(350));
    cx.run_until_parked();
    assert!(
        fs::read_to_string(&note_path)
            .expect("autosave resumed")
            .contains("After resolve ")
    );
}

#[gpui::test]
fn external_delete_shows_deleted_banner_refuses_q_and_recreates(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);
    let editor = focused_editor(&workspace, cx);

    fs::remove_file(&note_path).expect("remove note");
    workspace.update(cx, |ws, cx| {
        ws.handle_watch_batch(
            WatchBatch {
                events: vec![WatchEvent::Removed {
                    was: Item::new(Path::new("note.md"), Kind::File),
                }],
                ..Default::default()
            },
            cx,
        );
    });
    cx.run_until_parked();

    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);
    editor.update(cx, |ed, _| {
        assert!(ed.state().is_deleted_on_disk());
        assert_eq!(ed.state().status_message(), DELETED_BANNER_TEXT);
        assert!(!ed.state().should_autosave());

        let registry = CommandRegistry::new();
        let close_cmd = CommandName::new("file.close").expect("cmd");
        let result = registry.execute(
            &anthology_vim::Invocation {
                name: close_cmd,
                count: None,
            },
            &mut ed.state(),
        );
        assert!(
            result.action.is_none(),
            ":q must refuse while deleted banner is active"
        );
        assert_eq!(ed.state().status_message(), DELETED_CLOSE);
    });

    editor.update(cx, |ed, cx| {
        assert!(ed.save_to_recreate(cx));
        assert!(!ed.state().is_deleted_on_disk());
        assert!(!ed.state().is_dirty());
    });
    assert!(note_path.exists());

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("Post-recreate ");
        ed.schedule_autosave_if_needed(cx);
        assert!(ed.has_pending_autosave());
    });
    cx.background_executor
        .advance_clock(Duration::from_millis(350));
    cx.run_until_parked();
    assert!(
        fs::read_to_string(&note_path)
            .expect("autosave after recreate")
            .contains("Post-recreate ")
    );
}

#[gpui::test]
fn non_utf8_file_opens_read_only_with_boxed_hex_and_status_bar(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let bad_path = dir.path().join("broken.md");
    fs::write(&bad_path, b"alpha\nbeta \xFF gamma \xC0\nomega\n").expect("write non-utf8");
    let (workspace, cx) = open_workspace(cx, dir.path(), &bad_path);
    let editor = focused_editor(&workspace, cx);

    editor.update(cx, |ed, _| {
        let mut state = ed.state();
        assert!(state.is_read_only());
        assert!(state.is_non_utf8());
        assert!(!state.should_autosave());
        {
            let view = state.non_utf8_view().expect("non-utf8 view");
            assert_eq!(view.invalid_count, 2);
            assert_eq!(view.first_invalid_line, 2);
        }
        assert_eq!(
            state.status_message(),
            "Not UTF-8 \u{00B7} read-only \u{00B7} 2 invalid bytes"
        );
        assert!(!state.insert_text("cannot edit"));
    });
}

#[gpui::test]
fn online_only_banner_dismiss_and_cold_cache_indexing_states(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);

    let evicted_meta = Meta {
        ino: 42,
        kind: Kind::File,
        size: 128,
        mtime_ns: 0,
        ctime_ns: 0,
        online_only: true,
    };
    workspace.update(cx, |ws, cx| {
        ws.handle_watch_batch(
            WatchBatch {
                table: vec![
                    (PathBuf::from("cloud-1.md"), evicted_meta),
                    (PathBuf::from("cloud-2.md"), evicted_meta),
                ],
                ..Default::default()
            },
            cx,
        );
        assert_eq!(ws.evicted_file_count(), 2);
        assert!(ws.is_evicted_banner_visible());
        assert_eq!(ws.evicted_banner_text(), Some(evicted_banner_text(2)));
        ws.dismiss_evicted_banner(cx);
        assert!(!ws.is_evicted_banner_visible());
        assert_eq!(ws.evicted_banner_text(), None);
    });
    cx.run_until_parked();

    let editor = focused_editor(&workspace, cx);
    editor.update(cx, |ed, cx| {
        ed.state()
            .set_download_state(Some(DownloadState::Downloading { progress_pct: 40 }));
        assert!(!ed.state().should_autosave());
        cx.notify();
    });
    cx.run_until_parked();
    editor.update(cx, |ed, cx| {
        ed.state().set_download_state(Some(DownloadState::Failed {
            message: "network offline".to_owned(),
        }));
        cx.notify();
    });
    cx.run_until_parked();
    editor.update(cx, |ed, cx| {
        ed.ask_to_replace(Replacement::Reload, cx);
    });
    cx.run_until_parked();
    editor.update(cx, |ed, _| {
        assert!(ed.state().download_state().is_none());
    });

    workspace.update(cx, |ws, cx| {
        ws.set_indexing_progress(Some(IndexingProgress::new(412, 10_000)), cx);
        assert_eq!(
            ws.indexing_label().as_deref(),
            Some("Indexing\u{2026} (412 / 10000)")
        );
    });
    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    cx.dispatch_action(ToggleBacklinks);
    cx.run_until_parked();

    workspace.update(cx, |ws, cx| {
        ws.set_indexing_progress(None, cx);
        assert_eq!(ws.indexing_label(), None);
    });
    cx.run_until_parked();
}

#[test]
fn keep_mine_rewarns_when_disk_changes_again_and_recreate_transitions_on_eexist() {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let mut state = EditorState::open_file(&note_path).expect("open");
    state.insert_text("Local change\n");

    let disk_v1 = b"# Note\n\nExternal v1\n";
    fs::write(&note_path, disk_v1).expect("write v1");
    state.trigger_external_conflict(disk_v1.to_vec());
    assert!(state.conflict().is_some());

    let disk_v2 = b"# Note\n\nExternal v2\n";
    fs::write(&note_path, disk_v2).expect("write v2");
    let err = state
        .resolve_conflict_keep_mine()
        .expect_err("keep mine must abort when disk changed again");
    assert!(matches!(err, anthology_app::EditorSaveError::Conflict(_)));
    assert_eq!(fs::read(&note_path).expect("disk untouched"), disk_v2);
    assert!(state.conflict().is_some());

    state
        .resolve_conflict_keep_mine()
        .expect("second keep mine succeeds against updated banner_hash");
    assert!(state.conflict().is_none());

    fs::remove_file(&note_path).expect("delete");
    state.mark_deleted_on_disk();
    fs::write(&note_path, b"Reappeared externally\n").expect("recreate externally");
    let recreate_err = state
        .save_to_recreate()
        .expect_err("recreate must transition to conflict on EEXIST");
    assert!(matches!(
        recreate_err,
        anthology_app::EditorSaveError::Conflict(_)
    ));
    assert!(!state.is_deleted_on_disk());
    assert!(state.conflict().is_some());
}

#[gpui::test]
fn tab_close_button_refuses_clean_deleted_on_disk_tab(cx: &mut TestAppContext) {
    let dir = seed_vault();
    let note_path = dir.path().join("note.md");
    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);
    let editor = focused_editor(&workspace, cx);

    assert!(!editor.update(cx, |ed, _| ed.state().is_dirty()));
    fs::remove_file(&note_path).expect("remove note");
    workspace.update(cx, |ws, cx| {
        ws.handle_watch_batch(
            WatchBatch {
                events: vec![WatchEvent::Removed {
                    was: Item::new(Path::new("note.md"), Kind::File),
                }],
                ..Default::default()
            },
            cx,
        );
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| {
        ws.request_close_tab(0, 0, window, cx);
    });
    cx.run_until_parked();

    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);
    editor.update(cx, |ed, _| {
        assert!(ed.state().is_deleted_on_disk());
        assert_eq!(ed.state().status_message(), DELETED_CLOSE);
    });
}

#[gpui::test]
fn failed_io_autosave_does_not_rearm_until_next_edit(cx: &mut TestAppContext) {
    use std::os::unix::fs::PermissionsExt;

    let dir = seed_vault();
    let locked_dir = dir.path().join("locked");
    fs::create_dir(&locked_dir).expect("create locked dir");
    let note_path = locked_dir.join("locked.md");
    fs::write(&note_path, "# Locked\n\nInitial.\n").expect("write locked note");

    let (workspace, cx) = open_workspace(cx, dir.path(), &note_path);
    let editor = focused_editor(&workspace, cx);

    fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o555)).expect("lock dir");

    editor.update(cx, |ed, cx| {
        ed.state().set_caret(0);
        ed.state().insert_text("Edit 1 ");
        ed.schedule_autosave_if_needed(cx);
        assert!(ed.has_pending_autosave());
    });

    cx.background_executor
        .advance_clock(Duration::from_millis(350));
    cx.run_until_parked();

    editor.update(cx, |ed, cx| {
        assert!(ed.state().is_dirty());
        assert!(ed.state().should_autosave());
        assert!(
            !ed.has_pending_autosave(),
            "failed I/O save must not immediately re-arm autosave"
        );
        ed.schedule_autosave_if_needed(cx);
        assert!(
            !ed.has_pending_autosave(),
            "repeated scheduling on same edit stamp must not re-arm"
        );
        cx.notify();
    });
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert!(
            !ed.has_pending_autosave(),
            "render pass must not re-arm autosave for failed stamp"
        );
    });

    fs::set_permissions(&locked_dir, fs::Permissions::from_mode(0o755)).expect("unlock dir");

    editor.update(cx, |ed, cx| {
        ed.state().insert_text("Edit 2 ");
        ed.schedule_autosave_if_needed(cx);
        assert!(
            ed.has_pending_autosave(),
            "new edit must re-arm autosave cleanly"
        );
    });
    cx.background_executor
        .advance_clock(Duration::from_millis(350));
    cx.run_until_parked();

    editor.update(cx, |ed, _| {
        assert!(!ed.state().is_dirty());
    });
    assert!(
        fs::read_to_string(&note_path)
            .expect("read saved note")
            .contains("Edit 2 ")
    );
}
