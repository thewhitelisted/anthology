use std::fs;
use std::path::{Path, PathBuf};

use anthology_app::launch::file_url_to_path;
use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    ActiveModal, AppSettings, CommandAction, CommandRegistry, DEFAULT_BODY_FONT_SIZE, EditorState,
    EditorTheme, FileTreeState, LineNumbersMode, MAX_BODY_FONT_SIZE, MAX_CLOSED_TABS,
    MIN_BODY_FONT_SIZE, Session, SessionWindowBounds, ThemePreference, WINDOW_MIN_H, WINDOW_MIN_W,
    Workspace, WorkspaceView, bind_editor_keys, bind_quit, bind_workspace_keys,
    create_folder_in_vault, duplicate_file_in_vault, move_to_trash_in, register_app_menus,
    settings_path_for_home,
};
use anthology_layout::{Emphasis, RunStyle};
use anthology_vim::{CommandName, Invocation};
use gpui::{Entity, Focusable, TestAppContext, VisualTestContext, point, px};

fn open_vault_workspace<'a>(
    cx: &'a mut TestAppContext,
    root: &Path,
    initial_rel: Option<&str>,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
        register_app_menus(cx);
    });
    let vault = DiskVault::open(root).expect("open disk vault");
    let initial = initial_rel
        .map(|rel| EditorState::open_file(&vault.root().join(rel)).expect("open initial note"));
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

#[test]
fn create_folder_generates_unique_names_and_supports_nesting() {
    let dir = tempfile::tempdir().expect("tempdir");
    let first = create_folder_in_vault(dir.path(), Path::new("")).expect("first folder");
    let second = create_folder_in_vault(dir.path(), Path::new("")).expect("second folder");
    let third = create_folder_in_vault(dir.path(), Path::new("")).expect("third folder");
    assert_eq!(first, PathBuf::from("Untitled Folder"));
    assert_eq!(second, PathBuf::from("Untitled Folder 2"));
    assert_eq!(third, PathBuf::from("Untitled Folder 3"));
    assert!(dir.path().join(&first).is_dir());
    assert!(dir.path().join(&second).is_dir());

    let nested = create_folder_in_vault(dir.path(), &first).expect("nested folder");
    assert_eq!(nested, PathBuf::from("Untitled Folder/Untitled Folder"));
    assert!(dir.path().join(&nested).is_dir());
}

#[test]
fn move_to_trash_in_preserves_files_and_handles_collisions() {
    let dir = tempfile::tempdir().expect("tempdir");
    let trash = tempfile::tempdir().expect("trash dir");

    let file1 = dir.path().join("note.md");
    fs::write(&file1, "first").expect("write file1");
    let trashed1 = move_to_trash_in(&file1, trash.path()).expect("trash file1");
    assert!(!file1.exists());
    assert_eq!(trashed1, trash.path().join("note.md"));
    assert_eq!(fs::read_to_string(&trashed1).expect("read"), "first");

    let file2 = dir.path().join("note.md");
    fs::write(&file2, "second").expect("write file2");
    let trashed2 = move_to_trash_in(&file2, trash.path()).expect("trash file2");
    assert!(!file2.exists());
    assert_eq!(trashed2, trash.path().join("note 2.md"));
    assert_eq!(fs::read_to_string(&trashed2).expect("read"), "second");

    let folder = dir.path().join("Archive");
    fs::create_dir_all(&folder).expect("mkdir");
    fs::write(folder.join("child.md"), "child").expect("write child");
    let trashed_folder = move_to_trash_in(&folder, trash.path()).expect("trash folder");
    assert!(!folder.exists());
    assert!(trashed_folder.join("child.md").is_file());
}

#[test]
fn folder_drop_guard_blocks_self_descendant_and_same_parent() {
    assert!(!FileTreeState::can_drop_entry_on_folder(
        Path::new("Projects"),
        true,
        Path::new("Projects")
    ));
    assert!(!FileTreeState::can_drop_entry_on_folder(
        Path::new("Projects"),
        true,
        Path::new("Projects/Sub")
    ));
    assert!(!FileTreeState::can_drop_entry_on_folder(
        Path::new("Projects"),
        true,
        Path::new("Projects/Sub/Deep")
    ));
    assert!(!FileTreeState::can_drop_entry_on_folder(
        Path::new("Projects/Sub"),
        true,
        Path::new("Projects")
    ));
    assert!(FileTreeState::can_drop_entry_on_folder(
        Path::new("Projects/Sub"),
        true,
        Path::new("Archive")
    ));
    assert!(FileTreeState::can_drop_entry_on_folder(
        Path::new("Projects/Sub"),
        true,
        Path::new("")
    ));
}

#[test]
fn duplicate_file_creates_numbered_copies() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("Alpha.md"), "# Alpha\n").expect("write");
    let copy1 = duplicate_file_in_vault(dir.path(), Path::new("Alpha.md")).expect("copy1");
    let copy2 = duplicate_file_in_vault(dir.path(), Path::new("Alpha.md")).expect("copy2");
    assert_eq!(copy1, PathBuf::from("Alpha copy.md"));
    assert_eq!(copy2, PathBuf::from("Alpha copy 2.md"));
    assert_eq!(
        fs::read_to_string(dir.path().join(&copy1)).expect("read"),
        "# Alpha\n"
    );
}

#[test]
fn workspace_tab_cycling_and_drag_reorder_preserve_active_tab() {
    let mut ws = Workspace::new();
    ws.open_tab("a");
    ws.open_tab("b");
    ws.open_tab("c");
    assert_eq!(ws.focused_tab(), Some(&"c"));

    assert!(ws.next_tab());
    assert_eq!(ws.focused_tab(), Some(&"a"));
    assert!(ws.prev_tab());
    assert_eq!(ws.focused_tab(), Some(&"c"));
    assert!(ws.activate_tab_in_focused(1));
    assert_eq!(ws.focused_tab(), Some(&"b"));

    assert!(ws.move_tab(0, 1, 0));
    assert_eq!(ws.panes()[0].tabs(), &["b", "a", "c"]);
    assert_eq!(ws.panes()[0].active_index(), Some(0));
    assert_eq!(ws.focused_tab(), Some(&"b"));

    assert!(ws.move_tab(0, 2, 0));
    assert_eq!(ws.panes()[0].tabs(), &["c", "b", "a"]);
    assert_eq!(ws.panes()[0].active_index(), Some(1));
    assert_eq!(ws.focused_tab(), Some(&"b"));
}

#[test]
fn app_settings_round_trip_clamps_zoom_and_scales_theme() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = settings_path_for_home(dir.path());
    assert_eq!(AppSettings::load(&path), AppSettings::default());

    let mut settings = AppSettings {
        theme: ThemePreference::Dark,
        vim_enabled: true,
        line_numbers: LineNumbersMode::Relative,
        ..Default::default()
    };
    assert!(settings.zoom_in());
    assert!((settings.body_font_size - (DEFAULT_BODY_FONT_SIZE + 1.0)).abs() < f32::EPSILON);
    settings.save(&path).expect("save settings");

    let loaded = AppSettings::load(&path);
    assert_eq!(loaded, settings);

    assert!((AppSettings::clamp_font_size(4.0) - MIN_BODY_FONT_SIZE).abs() < f32::EPSILON);
    assert!((AppSettings::clamp_font_size(99.0) - MAX_BODY_FONT_SIZE).abs() < f32::EPSILON);
    assert!((AppSettings::clamp_font_size(f32::NAN) - DEFAULT_BODY_FONT_SIZE).abs() < f32::EPSILON);

    let default_theme = EditorTheme::light();
    let zoomed_theme = EditorTheme::light().with_body_font_size(25.5);
    assert!(
        f32::from(zoomed_theme.font_size_for_style(RunStyle::Heading(1, Emphasis::NONE)))
            > f32::from(default_theme.font_size_for_style(RunStyle::Heading(1, Emphasis::NONE)))
    );
    assert!(
        f32::from(zoomed_theme.font_size_for_style(RunStyle::Code))
            > f32::from(default_theme.font_size_for_style(RunStyle::Code))
    );
    assert!(
        zoomed_theme.line_height_for_style(RunStyle::Heading(1, Emphasis::NONE))
            > default_theme.line_height_for_style(RunStyle::Heading(1, Emphasis::NONE))
    );
}

#[test]
fn session_window_bounds_validation_and_round_trip() {
    assert!(
        SessionWindowBounds {
            x: 100,
            y: 100,
            width: 0,
            height: 700,
        }
        .validated()
        .is_none()
    );
    assert!(
        SessionWindowBounds {
            x: 50_000,
            y: 100,
            width: 900,
            height: 700,
        }
        .validated()
        .is_none()
    );
    let clamped = SessionWindowBounds {
        x: 40,
        y: 60,
        width: 200,
        height: 150,
    }
    .validated()
    .expect("clamped valid");
    assert_eq!(clamped.width, WINDOW_MIN_W);
    assert_eq!(clamped.height, WINDOW_MIN_H);

    let dir = tempfile::tempdir().expect("tempdir");
    let path = dir.path().join("session.json");
    let mut session = Session::empty();
    session.window_bounds = Some(SessionWindowBounds {
        x: 120,
        y: 80,
        width: 1280,
        height: 820,
    });
    session.save(&path).expect("save session");
    let loaded = Session::load(&path).expect("load session");
    assert_eq!(loaded.window_bounds, session.window_bounds);
}

#[test]
fn file_url_to_path_decodes_macos_file_urls() {
    assert_eq!(
        file_url_to_path("file:///Users/test/My%20Vault/Note%201.md"),
        Some(PathBuf::from("/Users/test/My Vault/Note 1.md"))
    );
    assert_eq!(
        file_url_to_path("file://localhost/tmp/hello.md"),
        Some(PathBuf::from("/tmp/hello.md"))
    );
    assert_eq!(file_url_to_path("https://example.com/a.md"), None);
    assert_eq!(file_url_to_path(""), None);
}

#[test]
fn command_registry_includes_wave_c_commands() {
    let registry = CommandRegistry::new();
    let mut state = EditorState::from_text("hello");
    let expected = [
        ("file.new_folder", CommandAction::NewFolder),
        ("file.delete", CommandAction::DeleteEntry),
        ("file.reveal_in_finder", CommandAction::RevealInFinder),
        ("file.duplicate", CommandAction::DuplicateNote),
        ("file.copy_path", CommandAction::CopyRelativePath),
        ("file.copy_link", CommandAction::CopyLink),
        ("settings.open", CommandAction::OpenSettings),
        ("view.zoom_in", CommandAction::ZoomIn),
        ("view.zoom_out", CommandAction::ZoomOut),
        ("view.zoom_reset", CommandAction::ResetZoom),
        ("tab.next", CommandAction::NextTab),
        ("tab.prev", CommandAction::PrevTab),
        ("tab.reopen_closed", CommandAction::ReopenClosedTab),
    ];
    for (name, action) in expected {
        let cmd = CommandName::new(name).expect("valid command name");
        let res = registry.execute(
            &Invocation {
                name: cmd,
                count: None,
            },
            &mut state,
        );
        assert_eq!(res.action, Some(action), "command {name}");
    }
}

#[gpui::test]
fn workspace_new_folder_starts_inline_rename_and_folder_rename_rewrites_links(
    cx: &mut TestAppContext,
) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("Projects")).expect("mkdir");
    fs::write(dir.path().join("Projects/Plan.md"), "# Plan\n").expect("write plan");
    fs::write(
        dir.path().join("Index.md"),
        "See [Plan](Projects/Plan.md)\n",
    )
    .expect("write index");

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("Projects/Plan.md"));
    ws.update_in(cx, |ws, window, cx| {
        let created = ws
            .new_folder_in_folder(Path::new(""), window, cx)
            .expect("created folder");
        assert_eq!(created, PathBuf::from("Untitled Folder"));
        assert!(ws.is_sidebar_open());
        let rename = ws
            .file_tree()
            .inline_rename()
            .expect("inline rename active");
        assert!(rename.is_folder);
        assert_eq!(rename.rel_path, PathBuf::from("Untitled Folder"));

        ws.rename_entry_inline(Path::new("Projects"), true, false, "Work", window, cx)
            .expect("rename folder");
    });

    assert!(!dir.path().join("Projects").exists());
    assert!(dir.path().join("Work/Plan.md").is_file());
    let index_text = fs::read_to_string(dir.path().join("Index.md")).expect("read index");
    assert!(
        index_text.contains("Work/Plan.md"),
        "expected rewritten link, got: {index_text}"
    );
    ws.read_with(cx, |ws, cx| {
        let active_path = ws
            .focused_editor()
            .expect("focused editor")
            .read(cx)
            .note()
            .text()
            .file_path()
            .expect("file path")
            .to_path_buf();
        assert!(active_path.ends_with("Work/Plan.md"));
    });
}

fn trash_sheet_shows(cx: &mut TestAppContext, entry: &str, is_folder: bool) -> bool {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("Docs")).expect("mkdir");
    fs::write(dir.path().join("Keep.md"), "# Keep\n").expect("write keep");
    let (ws, cx) = open_vault_workspace(cx, dir.path(), None);
    ws.update_in(cx, |ws, window, cx| {
        ws.request_trash_entry(PathBuf::from(entry), is_folder, window, cx);
    });
    cx.run_until_parked();
    assert!(cx.debug_bounds("confirm-trash-sheet").is_some());
    cx.debug_bounds("Everything inside goes too.").is_some()
}

#[gpui::test]
fn only_a_folder_trash_sheet_says_its_contents_go_too(
    folder: &mut TestAppContext,
    file: &mut TestAppContext,
) {
    assert!(trash_sheet_shows(folder, "Docs", true));
    assert!(!trash_sheet_shows(file, "Keep.md", false));
}

#[gpui::test]
fn workspace_trash_confirmation_moves_to_trash_and_closes_tabs(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let trash = tempfile::tempdir().expect("trash");
    fs::create_dir_all(dir.path().join("Docs")).expect("mkdir");
    fs::write(dir.path().join("Docs/One.md"), "# One\n").expect("write one");
    fs::write(dir.path().join("Keep.md"), "# Keep\n").expect("write keep");

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("Keep.md"));
    ws.update_in(cx, |ws, window, cx| {
        ws.set_trash_dir_override(Some(trash.path().to_path_buf()));
        assert!(ws.open_note_path(Path::new("Docs/One.md"), false, None, window, cx));
        assert_eq!(ws.tab_count(), 2);

        ws.request_trash_entry(PathBuf::from("Docs"), true, window, cx);
        assert_eq!(ws.active_modal(), Some(ActiveModal::ConfirmTrash));
        assert!(ws.confirm_trash_cancel(window, cx));
        assert_eq!(ws.active_modal(), None);
        assert!(dir.path().join("Docs/One.md").is_file());

        ws.request_trash_entry(PathBuf::from("Docs"), true, window, cx);
        let trashed = ws.confirm_trash_execute(window, cx).expect("trash folder");
        assert!(trashed.join("One.md").is_file());
        assert!(!dir.path().join("Docs").exists());
        assert_eq!(ws.tab_count(), 1);
        assert_eq!(ws.toast_message(), Some("Moved 'Docs' to Trash"));
    });
}

#[gpui::test]
fn workspace_reopen_closed_tab_and_tab_shortcuts(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    for i in 1..=3 {
        fs::write(dir.path().join(format!("Note{i}.md")), format!("# {i}\n")).expect("write");
    }

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("Note1.md"));
    ws.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("Note2.md"), false, None, window, cx));
        assert!(ws.open_note_path(Path::new("Note3.md"), false, None, window, cx));
        assert_eq!(ws.tab_count(), 3);

        assert!(ws.switch_to_tab(0, window, cx));
        assert_eq!(ws.active_note_rel_path(cx), Some(PathBuf::from("Note1.md")));
        assert!(ws.next_tab(window, cx));
        assert_eq!(ws.active_note_rel_path(cx), Some(PathBuf::from("Note2.md")));
        assert!(ws.prev_tab(window, cx));
        assert_eq!(ws.active_note_rel_path(cx), Some(PathBuf::from("Note1.md")));

        assert!(ws.reorder_tab(0, 0, 2, cx));
        ws.request_close_tab(0, 2, window, cx);
        assert_eq!(ws.tab_count(), 2);
        assert_eq!(ws.closed_tabs_len(), 1);

        assert!(ws.reopen_closed_tab(window, cx));
        assert_eq!(ws.tab_count(), 3);
        assert_eq!(ws.active_note_rel_path(cx), Some(PathBuf::from("Note1.md")));
        assert_eq!(ws.closed_tabs_len(), 0);
    });

    assert_eq!(MAX_CLOSED_TABS, 20);
}

#[gpui::test]
fn workspace_settings_persist_theme_zoom_global_vim_and_line_numbers(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let settings_dir = tempfile::tempdir().expect("settings dir");
    let settings_path = settings_dir.path().join("settings.json");
    fs::write(dir.path().join("A.md"), "# A\n").expect("write A");
    fs::write(dir.path().join("B.md"), "# B\n").expect("write B");

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("A.md"));
    ws.update_in(cx, |ws, window, cx| {
        ws.load_settings_from(&settings_path, window, cx);
        assert!(ws.open_note_path(Path::new("B.md"), false, None, window, cx));

        ws.set_theme_preference(ThemePreference::Dark, window, cx);
        assert!(ws.theme().is_dark);
        assert!(ws.zoom_in(window, cx));
        ws.set_global_vim_enabled(true, window, cx);
        ws.set_line_numbers_mode(LineNumbersMode::Absolute, window, cx);

        assert_eq!(ws.settings().theme, ThemePreference::Dark);
        assert!(ws.settings().vim_enabled);
        assert_eq!(ws.settings().line_numbers, LineNumbersMode::Absolute);
    });

    let reloaded_settings = AppSettings::load(&settings_path);
    assert_eq!(reloaded_settings.theme, ThemePreference::Dark);
    assert!(reloaded_settings.vim_enabled);
    assert_eq!(reloaded_settings.line_numbers, LineNumbersMode::Absolute);
    assert!(
        (reloaded_settings.body_font_size - (DEFAULT_BODY_FONT_SIZE + 1.0)).abs() < f32::EPSILON
    );

    ws.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("focused editor").read(cx);
        assert!(ed.vim().is_enabled());
        assert_eq!(ed.line_number_mode(), (true, false));
        assert!(ed.theme().is_dark);
    });

    ws.update_in(cx, |ws, window, cx| {
        ws.set_theme_preference(ThemePreference::System, window, cx);
        assert_eq!(ws.settings().theme, ThemePreference::System);
        assert!(ws.reset_zoom(window, cx));
        assert!((ws.settings().body_font_size - DEFAULT_BODY_FONT_SIZE).abs() < f32::EPSILON);
    });
}

#[gpui::test]
fn folder_rename_undo_reverts_descendant_links_and_rebinds_open_tab(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("Projects/Sub")).expect("mkdir");
    fs::write(
        dir.path().join("Projects/Sub/Plan.md"),
        "Back to [Index](../../Index.md)\n",
    )
    .expect("write plan");
    fs::write(
        dir.path().join("Index.md"),
        "See [Plan](Projects/Sub/Plan.md)\n",
    )
    .expect("write index");

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("Projects/Sub/Plan.md"));
    ws.update_in(cx, |ws, window, cx| {
        ws.toggle_sidebar(window, cx);
        let vault = ws.vault().map(|v| v.root().to_path_buf());
        assert!(vault.is_some());
        let disk = DiskVault::open(dir.path()).expect("open vault");
        ws.file_tree_mut()
            .expand_folder(Path::new("Projects"), Some(&disk));
        ws.rename_entry_inline(Path::new("Projects"), true, false, "Work", window, cx)
            .expect("rename folder");
        assert!(ws.file_tree().is_expanded(Path::new("Work")));
    });

    assert!(dir.path().join("Work/Sub/Plan.md").is_file());
    assert!(
        fs::read_to_string(dir.path().join("Index.md"))
            .expect("read index")
            .contains("Work/Sub/Plan.md")
    );

    ws.update_in(cx, |ws, window, cx| {
        ws.undo_last_rename(window, cx).expect("undo folder rename");
        assert!(ws.file_tree().is_expanded(Path::new("Projects")));
    });

    assert!(dir.path().join("Projects/Sub/Plan.md").is_file());
    assert!(!dir.path().join("Work").exists());
    assert!(
        fs::read_to_string(dir.path().join("Index.md"))
            .expect("read index")
            .contains("Projects/Sub/Plan.md")
    );
    ws.read_with(cx, |ws, cx| {
        let active_path = ws
            .focused_editor()
            .expect("focused editor")
            .read(cx)
            .note()
            .text()
            .file_path()
            .expect("file path")
            .to_path_buf();
        assert!(active_path.ends_with("Projects/Sub/Plan.md"));
    });
}

#[gpui::test]
fn failed_new_folder_and_failed_trash_surface_errors_and_restore_focus(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let trash = tempfile::tempdir().expect("trash");
    fs::write(dir.path().join("Keep.md"), "# Keep\n").expect("write keep");

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("Keep.md"));
    ws.update_in(cx, |ws, window, cx| {
        ws.set_trash_dir_override(Some(trash.path().to_path_buf()));
        let created = ws.new_folder_in_folder(Path::new(".hidden"), window, cx);
        assert!(created.is_none());
        assert!(
            ws.toast_message()
                .is_some_and(|msg| msg.starts_with("Failed to create folder:"))
        );

        ws.request_trash_entry(PathBuf::from("DoesNotExist.md"), false, window, cx);
        assert_eq!(ws.active_modal(), Some(ActiveModal::ConfirmTrash));
        assert!(ws.confirm_trash_execute(window, cx).is_err());
        assert_eq!(ws.active_modal(), None);
        let editor_focused = ws
            .focused_editor()
            .is_some_and(|ed| ed.read(cx).focus_handle(cx).is_focused(window));
        assert!(editor_focused);
    });
}

#[gpui::test]
fn context_menu_dismisses_on_escape_keystroke(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("Keep.md"), "# Keep\n").expect("write keep");

    let (ws, cx) = open_vault_workspace(cx, dir.path(), Some("Keep.md"));
    ws.update_in(cx, |ws, window, cx| {
        ws.open_file_tree_empty_context_menu(point(px(40.0), px(40.0)), window, cx);
        assert!(ws.has_context_menu());
    });
    cx.run_until_parked();
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    ws.read_with(cx, |ws, _| {
        assert!(!ws.has_context_menu());
    });
}
