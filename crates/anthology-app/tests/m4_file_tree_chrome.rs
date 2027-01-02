use std::cell::RefCell;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use anthology_app::vault::{DiskVault, Entry, EntryKind, VaultError, VaultSource};
use anthology_app::workspace_view::UNSAVED_CLOSE_VIM;
use anthology_app::{
    ActiveModal, CloseActiveTab, CommandAction, CommandRegistry, EditorState, EditorTheme,
    EditorView, FileTreeRow, FileTreeState, RevealCurrentNote, SIDEBAR_W_DEFAULT, SIDEBAR_W_MAX,
    SIDEBAR_W_MIN, Session, ToggleSidebar, ToggleTheme, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys, clamp_sidebar_width, natural_cmp, prepare_app_quit, register_app_menus,
    sort_entries_natural,
};
use anthology_vim::{CommandName, Invocation};
use gpui::{Entity, Focusable, Hsla, TestAppContext, VisualTestContext, WindowAppearance, rgb};

struct CountingVault {
    inner: DiskVault,
    listed: Rc<RefCell<Vec<PathBuf>>>,
}

impl CountingVault {
    fn new(root: &Path) -> (Self, Rc<RefCell<Vec<PathBuf>>>) {
        let listed = Rc::new(RefCell::new(Vec::new()));
        (
            Self {
                inner: DiskVault::open(root).expect("open vault"),
                listed: listed.clone(),
            },
            listed,
        )
    }
}

impl VaultSource for CountingVault {
    fn root(&self) -> &Path {
        self.inner.root()
    }

    fn name(&self) -> &str {
        self.inner.name()
    }

    fn list(&self, folder: &Path) -> Result<Vec<Entry>, VaultError> {
        self.listed.borrow_mut().push(folder.to_path_buf());
        self.inner.list(folder)
    }
}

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
    if let Some(editor) = workspace.read_with(cx, |ws, _| ws.focused_editor().cloned()) {
        editor.update(cx, |ed, cx| ed.set_vim_enabled(false, cx));
    }
    cx.run_until_parked();
    (workspace, cx)
}

fn focused_editor(
    workspace: &Entity<WorkspaceView>,
    cx: &mut VisualTestContext,
) -> Entity<EditorView> {
    workspace.read_with(cx, |ws, _| {
        ws.focused_editor().cloned().expect("focused editor")
    })
}

fn hex_to_hsla(hex: &str) -> Hsla {
    let trimmed = hex.trim_start_matches('#');
    let value = u32::from_str_radix(trimmed, 16).expect("valid hex color");
    rgb(value).into()
}

#[test]
fn natural_sort_orders_folders_first_and_numbers_naturally() {
    let mut entries = vec![
        Entry {
            path: PathBuf::from("Lecture 10.md"),
            kind: EntryKind::File,
        },
        Entry {
            path: PathBuf::from("Lecture 2.md"),
            kind: EntryKind::File,
        },
        Entry {
            path: PathBuf::from("lecture 1.md"),
            kind: EntryKind::File,
        },
        Entry {
            path: PathBuf::from("Week 10"),
            kind: EntryKind::Folder,
        },
        Entry {
            path: PathBuf::from("Week 2"),
            kind: EntryKind::Folder,
        },
    ];
    sort_entries_natural(&mut entries);
    let names: Vec<String> = entries
        .iter()
        .map(|e| e.name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(
        names,
        vec![
            "Week 2",
            "Week 10",
            "lecture 1.md",
            "Lecture 2.md",
            "Lecture 10.md",
        ]
    );
    assert!(natural_cmp("Lecture 2", "Lecture 10").is_lt());
}

#[test]
fn file_tree_lazy_expands_and_handles_empty_folders_and_filter() {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("alpha/nested")).expect("mkdir alpha");
    fs::create_dir_all(dir.path().join("empty")).expect("mkdir empty");
    fs::create_dir_all(dir.path().join("assets")).expect("mkdir assets");
    fs::create_dir_all(dir.path().join(".git")).expect("mkdir .git");
    fs::write(dir.path().join(".hidden.md"), "secret").expect("write hidden");
    fs::write(dir.path().join("alpha/note.md"), "# Note\n").expect("write note");
    fs::write(dir.path().join("assets/diagram.png"), b"png").expect("write png");
    fs::write(dir.path().join("assets/spec.pdf"), b"pdf").expect("write pdf");

    let (vault, listed) = CountingVault::new(dir.path());
    let mut tree = FileTreeState::new();
    tree.refresh(Some(&vault));

    assert_eq!(listed.borrow().as_slice(), &[PathBuf::new()]);
    assert!(!tree.rows().iter().any(|r| {
        r.rel_path().is_some_and(|p| {
            p.to_string_lossy().contains(".git") || p.to_string_lossy().contains(".hidden")
        })
    }));

    tree.expand_folder(Path::new("empty"), Some(&vault));
    assert!(tree.rows().iter().any(|r| matches!(
        r,
        FileTreeRow::EmptyFolder { label, .. } if label == "No notes"
    )));

    tree.expand_folder(Path::new("assets"), Some(&vault));
    assert!(tree.rows().iter().any(|r| matches!(
        r,
        FileTreeRow::EmptyFolder { label, .. } if label == "No notes \u{00B7} 2 other files"
    )));

    tree.toggle_show_all_files(Some(&vault));
    assert!(tree.rows().iter().any(|r| matches!(
        r,
        FileTreeRow::File { rel_path, is_markdown: false, .. } if rel_path == Path::new("assets/diagram.png")
    )));
}

#[test]
fn empty_vault_shows_empty_message_and_new_note_row() {
    let dir = tempfile::tempdir().expect("tempdir");
    let vault = DiskVault::open(dir.path()).expect("open empty vault");
    let mut tree = FileTreeState::new();
    tree.refresh(Some(&vault));
    assert_eq!(
        tree.rows(),
        &[
            FileTreeRow::EmptyVaultMessage,
            FileTreeRow::EmptyVaultNewNote
        ]
    );
}

#[test]
fn theme_tokens_match_tokens_json_light_and_dark() {
    let tokens_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(tokens_path).expect("read tokens.json"))
            .expect("parse tokens.json");
    let colors = &tokens["color"];
    let light = EditorTheme::light();
    let dark = EditorTheme::dark();

    assert!(!light.is_dark);
    assert!(dark.is_dark);
    assert_eq!(
        light.bg,
        hex_to_hsla(colors["bg"]["light"].as_str().unwrap())
    );
    assert_eq!(dark.bg, hex_to_hsla(colors["bg"]["dark"].as_str().unwrap()));
    assert_eq!(
        light.chrome,
        hex_to_hsla(colors["chrome"]["light"].as_str().unwrap())
    );
    assert_eq!(
        dark.chrome,
        hex_to_hsla(colors["chrome"]["dark"].as_str().unwrap())
    );
    assert_eq!(
        light.surface,
        hex_to_hsla(colors["surface"]["light"].as_str().unwrap())
    );
    assert_eq!(
        dark.surface,
        hex_to_hsla(colors["surface"]["dark"].as_str().unwrap())
    );
    assert_eq!(
        light.text,
        hex_to_hsla(colors["text"]["light"].as_str().unwrap())
    );
    assert_eq!(
        dark.text,
        hex_to_hsla(colors["text"]["dark"].as_str().unwrap())
    );
    assert_eq!(
        light.accent,
        hex_to_hsla(colors["accent"]["light"].as_str().unwrap())
    );
    assert_eq!(
        dark.accent,
        hex_to_hsla(colors["accent"]["dark"].as_str().unwrap())
    );
    assert_eq!(
        light.code_bg,
        hex_to_hsla(colors["code-bg"]["light"].as_str().unwrap())
    );
    assert_eq!(
        dark.code_bg,
        hex_to_hsla(colors["code-bg"]["dark"].as_str().unwrap())
    );

    assert!(EditorTheme::for_appearance(WindowAppearance::Dark).is_dark);
    assert!(EditorTheme::for_appearance(WindowAppearance::VibrantDark).is_dark);
    assert!(!EditorTheme::for_appearance(WindowAppearance::Light).is_dark);
    assert!(!EditorTheme::for_appearance(WindowAppearance::VibrantLight).is_dark);

    let size = &tokens["size"];
    assert_eq!(
        size["sidebar_w_default"].as_f64(),
        Some(f64::from(SIDEBAR_W_DEFAULT))
    );
    assert_eq!(
        size["sidebar_w_min"].as_f64(),
        Some(f64::from(SIDEBAR_W_MIN))
    );
    assert_eq!(
        size["sidebar_w_max"].as_f64(),
        Some(f64::from(SIDEBAR_W_MAX))
    );
    assert_eq!(clamp_sidebar_width(50.0), SIDEBAR_W_MIN);
    assert_eq!(clamp_sidebar_width(999.0), SIDEBAR_W_MAX);
}

#[test]
fn command_registry_registers_sidebar_and_theme_commands() {
    let registry = CommandRegistry::new();
    let mut state = EditorState::from_text("hello\n");
    assert_eq!(
        registry
            .execute(
                &Invocation {
                    name: CommandName::new("sidebar.toggle").unwrap(),
                    count: None,
                },
                &mut state,
            )
            .action,
        Some(CommandAction::ToggleSidebar)
    );
    assert_eq!(
        registry
            .execute(
                &Invocation {
                    name: CommandName::new("sidebar.reveal").unwrap(),
                    count: None,
                },
                &mut state,
            )
            .action,
        Some(CommandAction::RevealCurrentNote)
    );
    assert_eq!(
        registry
            .execute(
                &Invocation {
                    name: CommandName::new("theme.toggle").unwrap(),
                    count: None,
                },
                &mut state,
            )
            .action,
        Some(CommandAction::ToggleTheme)
    );
}

#[gpui::test]
fn sidebar_reveal_keyboard_navigation_inline_rename_and_drag_move(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("courses/math")).expect("mkdir courses/math");
    fs::create_dir_all(dir.path().join("archive")).expect("mkdir archive");
    fs::write(
        dir.path().join("courses/math/Lecture 2.md"),
        "# Lecture 2\n",
    )
    .expect("write L2");
    fs::write(
        dir.path().join("courses/math/Lecture 10.md"),
        "# Lecture 10\nSee [L2](<Lecture 2.md>).\n",
    )
    .expect("write L10");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("courses/math/Lecture 2.md"));

    assert!(!workspace.read_with(cx, |ws, _| ws.is_sidebar_open()));

    cx.dispatch_action(RevealCurrentNote);
    cx.run_until_parked();

    assert!(workspace.read_with(cx, |ws, _| ws.is_sidebar_open()));
    assert!(workspace.read_with(cx, |ws, _| {
        ws.file_tree().is_expanded(Path::new("courses"))
            && ws.file_tree().is_expanded(Path::new("courses/math"))
            && ws
                .file_tree()
                .selected_row()
                .and_then(FileTreeRow::rel_path)
                == Some(Path::new("courses/math/Lecture 2.md"))
    }));

    cx.simulate_keystrokes("down");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| {
            ws.file_tree()
                .selected_row()
                .and_then(FileTreeRow::rel_path)
                .map(Path::to_path_buf)
        }),
        Some(PathBuf::from("courses/math/Lecture 10.md"))
    );

    cx.simulate_keystrokes("cmd-enter");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.pane_count()), 2);

    workspace.update_in(cx, |ws, window, _| ws.focus_file_tree(window));
    cx.run_until_parked();

    cx.simulate_keystrokes("up");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| {
            ws.file_tree()
                .selected_row()
                .and_then(FileTreeRow::rel_path)
                .map(Path::to_path_buf)
        }),
        Some(PathBuf::from("courses/math/Lecture 2.md"))
    );

    cx.simulate_keystrokes("f2");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.file_tree().inline_rename().is_some()));

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.file_tree().inline_rename().is_none()));

    cx.simulate_keystrokes("f2");
    cx.simulate_keystrokes("L e c t u r e space 3 enter");
    cx.run_until_parked();

    assert!(dir.path().join("courses/math/Lecture 3.md").exists());
    assert!(!dir.path().join("courses/math/Lecture 2.md").exists());
    let l10_body = fs::read_to_string(dir.path().join("courses/math/Lecture 10.md")).expect("read");
    assert!(l10_body.contains("Lecture 3.md"));
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.toast_message().map(str::to_owned)),
        Some("Updated 1 links in 1 files".to_owned())
    );

    let noop = workspace
        .update_in(cx, |ws, window, cx| {
            ws.move_note_to_folder(
                Path::new("courses/math/Lecture 3.md"),
                Path::new("courses/math"),
                window,
                cx,
            )
        })
        .expect("noop move");
    assert!(noop.is_none());

    let moved = workspace
        .update_in(cx, |ws, window, cx| {
            ws.move_note_to_folder(
                Path::new("courses/math/Lecture 3.md"),
                Path::new("archive"),
                window,
                cx,
            )
        })
        .expect("move to archive")
        .expect("move outcome");
    assert_eq!(moved.new_rel, PathBuf::from("archive/Lecture 3.md"));
    assert!(dir.path().join("archive/Lecture 3.md").exists());
    let l10_after_move =
        fs::read_to_string(dir.path().join("courses/math/Lecture 10.md")).expect("read");
    assert!(l10_after_move.contains("../../archive/Lecture 3.md"));
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.toast_message().map(str::to_owned)),
        Some("Updated 1 links in 1 files".to_owned())
    );

    let moved_root = workspace
        .update_in(cx, |ws, window, cx| {
            ws.move_note_to_folder(Path::new("archive/Lecture 3.md"), Path::new(""), window, cx)
        })
        .expect("move to vault root")
        .expect("root move outcome");
    assert_eq!(moved_root.new_rel, PathBuf::from("Lecture 3.md"));
    assert!(dir.path().join("Lecture 3.md").exists());
    assert!(!dir.path().join("archive/Lecture 3.md").exists());
    let l10_after_root_move =
        fs::read_to_string(dir.path().join("courses/math/Lecture 10.md")).expect("read");
    assert!(l10_after_root_move.contains("../../Lecture 3.md"));
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.toast_message().map(str::to_owned)),
        Some("Updated 1 links in 1 files".to_owned())
    );

    let moved_back = workspace
        .update_in(cx, |ws, window, cx| {
            ws.move_note_to_folder(Path::new("Lecture 3.md"), Path::new("archive"), window, cx)
        })
        .expect("move back to archive")
        .expect("move back outcome");
    assert_eq!(moved_back.new_rel, PathBuf::from("archive/Lecture 3.md"));

    workspace.update_in(cx, |ws, window, _| ws.focus_file_tree(window));
    cx.simulate_keystrokes("left");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| {
            ws.file_tree()
                .selected_row()
                .and_then(FileTreeRow::rel_path)
                .map(Path::to_path_buf)
        }),
        Some(PathBuf::from("archive"))
    );
    cx.simulate_keystrokes("left");
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.file_tree().is_expanded(Path::new("archive"))));
    cx.simulate_keystrokes("right");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.file_tree().is_expanded(Path::new("archive"))));

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(!workspace.update_in(cx, |ws, window, _| ws.is_file_tree_focused(window)));
}

#[gpui::test]
fn sidebar_state_and_width_persist_in_session(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let session_path = dir.path().join("session.json");
    fs::write(dir.path().join("a.md"), "# A\n").expect("write a");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("a.md"));
    workspace.update_in(cx, |ws, window, cx| {
        ws.set_session_path(session_path.clone());
        ws.toggle_sidebar(window, cx);
        ws.set_sidebar_width(312.0, cx);
    });
    cx.run_until_parked();

    let saved = Session::load(&session_path).expect("load session");
    assert!(saved.sidebar_open);
    assert_eq!(saved.sidebar_width, Some(312));

    let (restored_ws, restored_cx) = open_vault_workspace(&mut cx.cx, dir.path(), None);
    restored_ws.update_in(restored_cx, |ws, window, cx| {
        ws.restore_session_file(&session_path, window, cx);
    });
    restored_cx.run_until_parked();

    assert!(restored_ws.read_with(restored_cx, |ws, _| ws.is_sidebar_open()));
    assert_eq!(
        restored_ws.read_with(restored_cx, |ws, _| ws.sidebar_width()),
        312.0
    );
}

#[gpui::test]
fn non_vim_unsaved_close_sheet_supports_cancel_discard_and_save(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let note_a = dir.path().join("a.md");
    let note_b = dir.path().join("b.md");
    fs::write(&note_a, "original A\n").expect("write a");
    fs::write(&note_b, "original B\n").expect("write b");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("a.md"));
    let editor_a = focused_editor(&workspace, cx);
    editor_a.update(cx, |ed, _| ed.state().insert_text("edited "));

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::ConfirmCloseTab)
    );

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.confirm_close_cancel(window, cx));
    });
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 1);

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.confirm_close_discard(window, cx));
    });
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 0);
    assert_eq!(fs::read_to_string(&note_a).expect("read a"), "original A\n");

    workspace.update_in(cx, |ws, window, cx| {
        ws.open_note_path(Path::new("b.md"), false, None, window, cx);
    });
    cx.run_until_parked();
    let editor_b = focused_editor(&workspace, cx);
    editor_b.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        ed.state().insert_text("saved ");
    });
    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.confirm_close_save(window, cx));
    });
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.tab_count()), 0);
    assert_eq!(
        fs::read_to_string(&note_b).expect("read b"),
        "saved original B\n"
    );
}

#[gpui::test]
fn vim_unsaved_close_keeps_refusal_instead_of_sheet(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("v.md"), "vim\n").expect("write v");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("v.md"));
    let editor = focused_editor(&workspace, cx);
    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(true, cx);
        ed.state().insert_text("x");
    });

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.note().text().status_message().to_owned()),
        UNSAVED_CLOSE_VIM
    );
}

#[gpui::test]
fn theme_toggle_and_app_quit_flush_work_end_to_end(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    let note_path = dir.path().join("theme.md");
    fs::write(&note_path, "hello\n").expect("write theme");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("theme.md"));
    let editor = focused_editor(&workspace, cx);

    let initially_dark = workspace.read_with(cx, |ws, _| ws.theme().is_dark);
    cx.dispatch_action(ToggleTheme);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.theme().is_dark),
        !initially_dark
    );
    assert_eq!(
        editor.read_with(cx, |ed, _| ed.theme().is_dark),
        !initially_dark
    );

    cx.dispatch_action(ToggleSidebar);
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_sidebar_open()));

    editor.update(cx, |ed, _| ed.state().insert_text("flushed "));
    assert!(cx.cx.update(prepare_app_quit));
    assert_eq!(
        fs::read_to_string(&note_path).expect("read flushed"),
        "flushed hello\n"
    );
}

#[gpui::test]
fn file_tree_enter_opens_note_and_cmd_n_creates_in_selected_folder(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::create_dir_all(dir.path().join("inbox")).expect("mkdir inbox");
    fs::write(dir.path().join("alpha.md"), "# Alpha\n").expect("write alpha");
    fs::write(dir.path().join("beta.md"), "# Beta\n").expect("write beta");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("alpha.md"));
    cx.dispatch_action(ToggleSidebar);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, _| ws.focus_file_tree(window));
    cx.run_until_parked();

    assert_eq!(
        workspace.read_with(cx, |ws, _| {
            ws.file_tree()
                .selected_row()
                .and_then(FileTreeRow::rel_path)
                .map(Path::to_path_buf)
        }),
        Some(PathBuf::from("inbox"))
    );

    cx.simulate_keystrokes("cmd-n");
    cx.run_until_parked();
    assert!(!dir.path().join("inbox/Untitled.md").exists());
    workspace.read_with(cx, |ws, cx| {
        let ed = ws.focused_editor().expect("draft editor").read(cx);
        let text = ed.note().text();
        assert!(text.is_draft());
        assert_eq!(
            text.draft_target_dir().and_then(Path::file_name),
            Some(std::ffi::OsStr::new("inbox"))
        );
    });

    cx.simulate_keystrokes("cmd-s");
    cx.run_until_parked();
    assert!(dir.path().join("inbox/Untitled.md").exists());
    assert_eq!(
        workspace.read_with(cx, |ws, _| {
            ws.file_tree()
                .selected_row()
                .and_then(FileTreeRow::rel_path)
                .map(Path::to_path_buf)
        }),
        Some(PathBuf::from("inbox/Untitled.md"))
    );

    workspace.update_in(cx, |ws, window, _| ws.focus_file_tree(window));
    workspace.update(cx, |ws, _| {
        ws.file_tree_mut().select_path(Path::new("beta.md"));
    });
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();

    let active_path = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor()
            .and_then(|ed| ed.read(cx).note().text().file_path().map(Path::to_path_buf))
    });
    assert!(
        active_path
            .as_deref()
            .and_then(Path::file_name)
            .is_some_and(|n| n == "beta.md")
    );
}

#[gpui::test]
fn file_tree_inline_rename_f2_cancel_unchanged_blur_case_only_and_undo(cx: &mut TestAppContext) {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(dir.path().join("alpha.md"), "# Alpha\n").expect("write alpha");
    fs::write(dir.path().join("hub.md"), "Link to [Alpha](alpha.md)\n").expect("write hub");

    let (workspace, cx) = open_vault_workspace(cx, dir.path(), Some("alpha.md"));
    cx.dispatch_action(ToggleSidebar);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, _| ws.focus_file_tree(window));
    workspace.update(cx, |ws, _| {
        ws.file_tree_mut().select_path(Path::new("alpha.md"));
    });
    cx.run_until_parked();

    cx.simulate_keystrokes("f2");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws
            .file_tree()
            .inline_rename()
            .map(|r| r.text.clone())),
        Some("alpha".to_owned())
    );

    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.file_tree().inline_rename().is_none()));
    assert!(workspace.read_with(cx, |ws, _| ws.toast_message().is_none()));

    cx.simulate_keystrokes("f2");
    cx.run_until_parked();
    cx.simulate_keystrokes("temp");
    cx.simulate_keystrokes("f2");
    cx.run_until_parked();
    assert_eq!(workspace.read_with(cx, |ws, _| ws.active_modal()), None);
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws
            .file_tree()
            .inline_rename()
            .map(|r| r.text.clone())),
        Some("temp".to_owned())
    );
    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.file_tree().inline_rename().is_none()));
    assert!(dir.path().join("alpha.md").exists());

    cx.simulate_keystrokes("f2");
    cx.run_until_parked();
    cx.simulate_keystrokes("renamed");
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();

    assert!(!dir.path().join("alpha.md").exists());
    assert!(dir.path().join("renamed.md").exists());
    let active_name = workspace.read_with(cx, |ws, cx| {
        ws.focused_editor().and_then(|ed| {
            ed.read(cx)
                .note()
                .text()
                .file_path()
                .and_then(Path::file_name)
                .map(|n| n.to_string_lossy().into_owned())
        })
    });
    assert_eq!(active_name.as_deref(), Some("renamed.md"));
    assert_eq!(
        fs::read_to_string(dir.path().join("hub.md")).expect("hub"),
        "Link to [Alpha](<renamed.md>)\n"
    );

    workspace.update_in(cx, |ws, window, cx| {
        ws.undo_last_rename(window, cx).expect("undo rename");
    });
    cx.run_until_parked();
    assert!(dir.path().join("alpha.md").exists());
    assert!(!dir.path().join("renamed.md").exists());
    assert_eq!(
        fs::read_to_string(dir.path().join("hub.md")).expect("hub reverted"),
        "Link to [Alpha](alpha.md)\n"
    );

    workspace.update_in(cx, |ws, window, cx| {
        window.activate_window();
        assert!(
            ws.file_tree_mut()
                .start_inline_rename_for_path(Path::new("alpha.md"))
        );
        ws.focus_file_tree(window);
        cx.notify();
    });
    cx.update(|window, cx| {
        let _ = window.draw(cx);
    });
    cx.run_until_parked();
    cx.simulate_keystrokes("blurred");
    cx.run_until_parked();
    let editor_focus = focused_editor(&workspace, cx).read_with(cx, |ed, cx| ed.focus_handle(cx));
    cx.update(|window, cx| {
        window.focus(&editor_focus);
        let _ = window.draw(cx);
    });
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.file_tree().inline_rename().is_none()));
    assert!(dir.path().join("blurred.md").exists());

    workspace.update_in(cx, |ws, window, cx| {
        ws.rename_entry_inline(Path::new("blurred.md"), false, true, "Blurred", window, cx)
            .expect("case-only rename");
    });
    cx.run_until_parked();
    let names: Vec<String> = fs::read_dir(dir.path())
        .expect("read dir")
        .filter_map(|e| e.ok().map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect();
    assert!(names.iter().any(|n| n == "Blurred.md"));

    workspace.update_in(cx, |ws, window, cx| {
        ws.undo_last_rename(window, cx)
            .expect("undo case-only rename");
    });
    cx.run_until_parked();
    let names_after: Vec<String> = fs::read_dir(dir.path())
        .expect("read dir")
        .filter_map(|e| e.ok().map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect();
    assert!(names_after.iter().any(|n| n == "blurred.md"));
}
