use std::fs;
use std::path::{Path, PathBuf};

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    AGENDA_MAX_W, AGENDA_ROW_H, AGENDA_SECTION_H, AgendaNavItem, AgendaState, CommandAction,
    CommandRegistry, EditorState, OpenCommandPalette, SIDE_PANEL_W, ToggleAgenda, ToggleBacklinks,
    ToggleVersionsPanel, VaultBacklinksIndex, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys, rank_commands,
};
use anthology_vault::agenda::{Priority, SectionKind};
use anthology_vim::{CommandName, Invocation};
use gpui::{Entity, TestAppContext, VisualTestContext};
use jiff::civil::{Date, date};

const TODAY: Date = date(2026, 12, 15);

fn seed_m4_vault() -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("projects")).expect("mkdir projects");
    fs::create_dir_all(dir.path().join("journal")).expect("mkdir journal");

    fs::write(
        dir.path().join("projects/core.md"),
        "---\ntags: [inherited-secret, roadmap]\n---\n# Core Engine\n\n\
         - [ ] Ship storage engine @due(2026-12-12) !high #backend #storage\n\
         - [ ] Review roll-forward task @sched(2026-12-12) @due(2026-12-20) #ops\n\
         - [ ] Write release notes @sched(2026-12-15) !med\n\
         - [ ] Plan Q1 benchmarks @sched(2026-12-18) @due(2026-12-24) #perf\n\
         - [ ] Clean backlog !low #chore\n",
    )
    .expect("write core");

    fs::write(
        dir.path().join("journal/daily.md"),
        "# Daily Note\n\n\
         See [Core Engine](<../projects/core.md>) for storage tasks.\n\
         - [ ] Follow up with design team @sched(2026-12-15) !high #sync\n",
    )
    .expect("write daily");

    fs::write(
        dir.path().join("projects/overview.md"),
        "# Overview\n\n\
         Primary milestone lives in [the core spec](<core.md>).\n",
    )
    .expect("write overview");

    fs::write(
        dir.path().join("projects/standalone.md"),
        "# Standalone\n\nNo inbound links point here.\n",
    )
    .expect("write standalone");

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

#[test]
fn m4_panel_dimensions_match_design_tokens() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("tokens")).expect("json");
    assert_eq!(
        tokens["size"]["side_panel_w"].as_f64(),
        Some(f64::from(SIDE_PANEL_W))
    );
    assert_eq!(
        tokens["size"]["agenda_max_w"].as_f64(),
        Some(f64::from(AGENDA_MAX_W))
    );
    assert_eq!(
        tokens["size"]["agenda_row_h"].as_f64(),
        Some(f64::from(AGENDA_ROW_H))
    );
    assert_eq!(
        tokens["size"]["agenda_section_h"].as_f64(),
        Some(f64::from(AGENDA_SECTION_H))
    );
}

#[test]
fn command_registry_registers_agenda_and_backlinks_toggles() {
    let registry = CommandRegistry::new();
    let entries = registry.entries();

    let agenda_matches = rank_commands(&entries, "Agenda");
    assert!(!agenda_matches.is_empty());
    assert_eq!(agenda_matches[0].info.name.as_str(), "agenda.toggle");

    let backlinks_matches = rank_commands(&entries, "Backlinks");
    assert!(!backlinks_matches.is_empty());
    assert_eq!(backlinks_matches[0].info.name.as_str(), "backlinks.toggle");

    let mut state = EditorState::from_text("hello\n");
    let agenda_cmd = CommandName::new("agenda.toggle").expect("valid command");
    let agenda_res = registry.execute(
        &Invocation {
            name: agenda_cmd,
            count: None,
        },
        &mut state,
    );
    assert_eq!(agenda_res.action, Some(CommandAction::ToggleAgenda));

    let backlinks_cmd = CommandName::new("backlinks.toggle").expect("valid command");
    let backlinks_res = registry.execute(
        &Invocation {
            name: backlinks_cmd,
            count: None,
        },
        &mut state,
    );
    assert_eq!(backlinks_res.action, Some(CommandAction::ToggleBacklinks));
}

#[test]
fn agenda_partitions_four_sections_inline_tags_and_roll_forward_badge() {
    let dir = seed_m4_vault();
    let vault = DiskVault::open(dir.path()).expect("open vault");
    let state = AgendaState::build_for_vault(&vault, TODAY);

    let overdue = state.section_items(SectionKind::Overdue);
    assert_eq!(overdue.len(), 1);
    assert_eq!(overdue[0].title, "Ship storage engine");
    assert_eq!(overdue[0].priority, Some(Priority::High));
    assert_eq!(overdue[0].inline_tags, vec!["#backend", "#storage"]);
    assert!(
        !overdue[0]
            .inline_tags
            .iter()
            .any(|t| t.contains("inherited"))
    );
    assert_eq!(
        overdue[0].when_label.as_deref(),
        Some("Due Sat Dec 12 \u{00B7} 3d")
    );

    let today = state.section_items(SectionKind::Today);
    assert_eq!(today.len(), 3);
    assert_eq!(today[0].title, "Follow up with design team");
    assert_eq!(today[0].priority, Some(Priority::High));
    assert_eq!(today[0].inline_tags, vec!["#sync"]);

    let rolled = today
        .iter()
        .find(|item| item.title == "Review roll-forward task")
        .expect("rolled task");
    assert_eq!(rolled.scheduled_days_ago, Some(3));
    assert_eq!(rolled.when_label.as_deref(), Some("Scheduled 3d ago"));
    assert_eq!(rolled.due_badge.as_deref(), Some("Due Sun Dec 20"));
    assert_eq!(rolled.inline_tags, vec!["#ops"]);

    let upcoming = state.section_items(SectionKind::Upcoming);
    assert_eq!(upcoming.len(), 1);
    assert_eq!(upcoming[0].title, "Plan Q1 benchmarks");
    assert_eq!(upcoming[0].when_label.as_deref(), Some("Fri Dec 18"));
    assert_eq!(upcoming[0].due_badge.as_deref(), Some("Due Thu Dec 24"));
    assert_eq!(upcoming[0].inline_tags, vec!["#perf"]);

    let inbox = state.section_items(SectionKind::Inbox);
    assert_eq!(inbox.len(), 1);
    assert_eq!(inbox[0].title, "Clean backlog");
    assert_eq!(inbox[0].priority, Some(Priority::Low));
    assert_eq!(inbox[0].inline_tags, vec!["#chore"]);
    assert!(state.is_section_collapsed(SectionKind::Inbox));
}

#[test]
fn backlinks_index_resolves_relative_links_and_updates_incrementally() {
    let dir = seed_m4_vault();
    let vault = DiskVault::open(dir.path()).expect("open vault");
    let mut index = VaultBacklinksIndex::build_for_vault(&vault);

    let core_links = index.backlinks_for(Path::new("projects/core.md"));
    assert_eq!(core_links.len(), 2);
    assert_eq!(core_links[0].source_display, "journal/daily.md");
    assert_eq!(core_links[0].line, 3);
    assert!(core_links[0].snippet.contains("Core Engine"));
    assert_eq!(core_links[1].source_display, "projects/overview.md");
    assert_eq!(core_links[1].line, 3);
    assert!(core_links[1].snippet.contains("the core spec"));

    assert!(
        index
            .backlinks_for(Path::new("projects/standalone.md"))
            .is_empty()
    );

    index.upsert_file_text(
        Path::new("projects/overview.md"),
        "# Overview\n\nNow linking to [Standalone](<standalone.md>).\n",
    );
    assert_eq!(index.backlinks_for(Path::new("projects/core.md")).len(), 1);
    let standalone_links = index.backlinks_for(Path::new("projects/standalone.md"));
    assert_eq!(standalone_links.len(), 1);
    assert_eq!(standalone_links[0].source_display, "projects/overview.md");
}

#[gpui::test]
fn agenda_navigation_jump_to_offset_checkbox_toggle_and_live_refresh(cx: &mut TestAppContext) {
    let dir = seed_m4_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/standalone.md"));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));

    let first_task = workspace
        .read_with(cx, |ws, _| {
            ws.agenda_state().and_then(AgendaState::selected_task)
        })
        .expect("initial selected task");
    assert_eq!(first_task.title, "Ship storage engine");
    assert_eq!(first_task.section, SectionKind::Overdue);

    cx.simulate_keystrokes("j j");
    cx.run_until_parked();
    let second_task = workspace
        .read_with(cx, |ws, _| {
            ws.agenda_state().and_then(AgendaState::selected_task)
        })
        .expect("selected task after j j");
    assert_eq!(second_task.title, "Follow up with design team");
    let expected_offset = second_task.byte_offset;

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    let jumped_path = focused_path(&workspace, cx).expect("jumped path");
    assert!(jumped_path.ends_with("journal/daily.md"));
    assert_eq!(focused_caret(&workspace, cx), Some(expected_offset));

    let daily_body = fs::read_to_string(dir.path().join("journal/daily.md")).expect("read daily");
    assert!(daily_body[expected_offset..].starts_with("- [ ] Follow up with design team"));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    cx.simulate_keystrokes("space");
    cx.run_until_parked();

    let overdue_after = workspace.read_with(cx, |ws, _| {
        ws.agenda_state()
            .map(|a| a.count(SectionKind::Overdue))
            .unwrap_or(99)
    });
    assert_eq!(overdue_after, 0);
    let core_disk = fs::read_to_string(dir.path().join("projects/core.md")).expect("read core");
    assert!(
        core_disk.contains("- [x] Ship storage engine @due(2026-12-12) !high #backend #storage")
    );

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_agenda_open()));

    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("daily editor");
    editor.update(cx, |editor, cx| {
        let end = editor.note().text().text().len();
        editor.jump_to_offset(end, cx);
        editor
            .state()
            .insert_text("- [ ] Fresh saved task @sched(2026-12-15) #new\n");
        let save_cmd = CommandName::new("file.save").expect("save cmd");
        editor.execute_command(&save_cmd, cx);
    });
    cx.run_until_parked();

    let has_new_task = workspace.read_with(cx, |ws, _| {
        ws.agenda_state()
            .map(|a| {
                a.section_items(SectionKind::Today).iter().any(|item| {
                    item.title == "Fresh saved task" && item.inline_tags == vec!["#new"]
                })
            })
            .unwrap_or(false)
    });
    assert!(has_new_task);
}

#[gpui::test]
fn agenda_inbox_expand_with_keyboard_and_command_palette_toggle(cx: &mut TestAppContext) {
    let dir = seed_m4_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/standalone.md"));

    cx.dispatch_action(OpenCommandPalette);
    cx.run_until_parked();
    cx.simulate_keystrokes("A g e n d a enter");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));

    cx.simulate_keystrokes("G");
    cx.run_until_parked();
    let at_end = workspace.read_with(cx, |ws, _| {
        ws.agenda_state().and_then(AgendaState::selected_item)
    });
    assert!(matches!(
        at_end,
        Some(AgendaNavItem::Section {
            kind: SectionKind::Inbox,
            collapsed: true,
            ..
        })
    ));

    cx.simulate_keystrokes("l j");
    cx.run_until_parked();
    let inbox_task = workspace
        .read_with(cx, |ws, _| {
            ws.agenda_state().and_then(AgendaState::selected_task)
        })
        .expect("inbox task after expand");
    assert_eq!(inbox_task.title, "Clean backlog");
    assert_eq!(inbox_task.section, SectionKind::Inbox);
}

#[gpui::test]
fn backlinks_panel_updates_on_tab_switch_save_and_jumps_to_source(cx: &mut TestAppContext) {
    let dir = seed_m4_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));

    cx.dispatch_action(ToggleBacklinks);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_open()));

    let initial_sources: Vec<String> = workspace.read_with(cx, |ws, _| {
        ws.backlinks_state()
            .entries()
            .iter()
            .map(|entry| entry.source_display.clone())
            .collect()
    });
    assert_eq!(
        initial_sources,
        vec!["journal/daily.md", "projects/overview.md"]
    );

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("projects/standalone.md"), false, None, window, cx));
    });
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.backlinks_state().entries().len()),
        0
    );

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("projects/overview.md"), false, None, window, cx));
    });
    cx.run_until_parked();
    let overview_editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("overview editor");
    overview_editor.update(cx, |editor, cx| {
        let end = editor.note().text().text().len();
        editor.jump_to_offset(end, cx);
        editor
            .state()
            .insert_text("Added link to [Standalone](<standalone.md>).\n");
        let save_cmd = CommandName::new("file.save").expect("save cmd");
        editor.execute_command(&save_cmd, cx);
    });
    cx.run_until_parked();

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("projects/standalone.md"), false, None, window, cx));
        ws.focus_backlinks(window);
    });
    cx.run_until_parked();

    let updated_entries = workspace.read_with(cx, |ws, _| ws.backlinks_state().entries().to_vec());
    assert_eq!(updated_entries.len(), 1);
    assert_eq!(updated_entries[0].source_display, "projects/overview.md");
    let expected_offset = updated_entries[0].byte_offset;

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    let jumped = focused_path(&workspace, cx).expect("jumped backlink path");
    assert!(jumped.ends_with("projects/overview.md"));
    assert_eq!(focused_caret(&workspace, cx), Some(expected_offset));
}

#[gpui::test]
fn vim_ex_commands_toggle_agenda_and_backlinks(cx: &mut TestAppContext) {
    let dir = seed_m4_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));

    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor");
    editor.update(cx, |editor, cx| {
        let toggle_vim = CommandName::new("view.toggle_vim").expect("vim cmd");
        editor.execute_command(&toggle_vim, cx);
    });
    cx.run_until_parked();

    cx.simulate_keystrokes(": B a c k l i n k s enter");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_open()));

    workspace.update_in(cx, |ws, window, cx| {
        ws.focus_current(window, cx);
    });
    cx.run_until_parked();

    cx.simulate_keystrokes(": A g e n d a enter");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
}

#[gpui::test]
fn agenda_overlays_unsaved_open_tab_offsets_for_jump_and_toggle(cx: &mut TestAppContext) {
    let dir = seed_m4_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));

    let prefix = "Unsaved preamble line 1\nUnsaved preamble line 2\n\n";
    let editor = workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("core editor");
    let shifted_offset = editor.update(cx, |editor, cx| {
        editor.jump_to_offset(0, cx);
        editor.state().insert_text(prefix);
        assert!(editor.note().text().is_dirty());
        let body = editor.note().text().text();
        body.find("- [ ] Ship storage engine")
            .expect("shifted task line in dirty buffer")
    });
    cx.run_until_parked();

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    let selected = workspace
        .read_with(cx, |ws, _| {
            ws.agenda_state().and_then(AgendaState::selected_task)
        })
        .expect("selected overdue task");
    assert_eq!(selected.title, "Ship storage engine");
    assert_eq!(selected.byte_offset, shifted_offset);

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert_eq!(focused_caret(&workspace, cx), Some(shifted_offset));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    cx.simulate_keystrokes("space");
    cx.run_until_parked();

    let updated_buffer = editor.read_with(cx, |editor, _| editor.note().text().text());
    assert!(updated_buffer[shifted_offset..].starts_with("- [x] Ship storage engine"));
    assert_eq!(
        workspace.read_with(cx, |ws, _| {
            ws.agenda_state()
                .map(|a| a.count(SectionKind::Overdue))
                .unwrap_or(99)
        }),
        0
    );
}

#[test]
fn backlinks_index_matches_and_upserts_case_insensitively() {
    let mut index = VaultBacklinksIndex::empty();
    index.upsert_file_text(Path::new("projects/Core.md"), "# Core\n\nInitial body.\n");
    index.upsert_file_text(
        Path::new("projects/Target.md"),
        "# Target\n\nTarget body.\n",
    );
    index.upsert_file_text(
        Path::new("journal/daily.md"),
        "# Daily\n\nSee [Core](<../projects/Core.md>).\n",
    );

    let hits = index.backlinks_for(Path::new("projects/core.md"));
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0].source_display, "journal/daily.md");

    index.upsert_file_text(
        Path::new("projects/core.md"),
        "# Core\n\nNow points to [Target](<Target.md>).\n",
    );
    let hits_after_upsert = index.backlinks_for(Path::new("projects/core.md"));
    assert_eq!(hits_after_upsert.len(), 1);
    assert_eq!(hits_after_upsert[0].source_display, "journal/daily.md");

    let target_hits = index.backlinks_for(Path::new("projects/target.md"));
    assert_eq!(target_hits.len(), 1);
    assert_eq!(target_hits[0].source_display, "projects/Core.md");
}

#[gpui::test]
fn right_panel_hides_during_agenda_and_restores_on_close(cx: &mut TestAppContext) {
    let dir = seed_m4_vault();
    let (workspace, cx) = open_workspace(cx, dir.path(), Some("projects/core.md"));

    cx.dispatch_action(ToggleBacklinks);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_panel_visible()));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_open()));
    assert!(!workspace.read_with(cx, |ws, _| ws.is_backlinks_panel_visible()));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.is_backlinks_panel_visible()));

    cx.dispatch_action(ToggleVersionsPanel);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.versions_panel_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.is_versions_panel_visible()));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.versions_panel_open()));
    assert!(!workspace.read_with(cx, |ws, _| ws.is_versions_panel_visible()));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.is_versions_panel_visible()));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));

    cx.dispatch_action(ToggleBacklinks);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(!workspace.read_with(cx, |ws, _| ws.is_backlinks_panel_visible()));
    assert!(!workspace.read_with(cx, |ws, _| ws.is_versions_panel_visible()));

    cx.dispatch_action(ToggleVersionsPanel);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(!workspace.read_with(cx, |ws, _| ws.is_versions_panel_visible()));

    cx.dispatch_action(ToggleAgenda);
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_agenda_open()));
    assert!(workspace.read_with(cx, |ws, _| ws.is_versions_panel_visible()));
}
