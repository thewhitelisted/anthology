use std::collections::HashMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    CloseActiveTab, CommandAction, CommandRegistry, DiskSnapshotInspector, EditorState,
    FolderPickOrigin, NewNote, OpenVaultPicker, PICKER_HEADER, RefusalKind, SHEET_W,
    SnapshotInspector, VaultPickerWindow, VaultRegistryController, VaultSheet, WorkspaceView,
    bind_editor_keys, bind_quit, bind_workspace_keys, shorten_path_with_home,
};
use anthology_vault::registry::Dirs;
use anthology_vault::registry::store::VaultId;
use anthology_vault::registry::system::{PathBookmarks, SystemVolume, Volume};
use anthology_vim::{CommandName, Invocation};
use gpui::{Entity, TestAppContext, VisualTestContext, WindowHandle};

struct FakeVolume {
    local: bool,
    case_sensitive: bool,
}

impl Volume for FakeVolume {
    fn is_local(&self, _folder: &Path) -> io::Result<bool> {
        Ok(self.local)
    }

    fn is_case_sensitive(&self, _folder: &Path) -> io::Result<bool> {
        Ok(self.case_sensitive)
    }
}

struct MockSnapshotInspector {
    counts: HashMap<VaultId, usize>,
    paths: HashMap<VaultId, Vec<String>>,
}

impl MockSnapshotInspector {
    fn new() -> Self {
        Self {
            counts: HashMap::new(),
            paths: HashMap::new(),
        }
    }

    fn with_count(mut self, id: VaultId, count: usize) -> Self {
        self.counts.insert(id, count);
        self
    }

    fn with_paths(mut self, id: VaultId, paths: Vec<&str>) -> Self {
        self.paths
            .insert(id, paths.into_iter().map(str::to_owned).collect());
        self
    }
}

impl SnapshotInspector for MockSnapshotInspector {
    fn snapshot_count(&self, _dirs: &Dirs, id: VaultId, _vault_path: Option<&Path>) -> usize {
        self.counts.get(&id).copied().unwrap_or(0)
    }

    fn last_snapshot_paths(
        &self,
        _dirs: &Dirs,
        id: VaultId,
        _vault_path: Option<&Path>,
    ) -> Vec<String> {
        self.paths.get(&id).cloned().unwrap_or_default()
    }
}

fn temp_dirs(root: &Path) -> Dirs {
    Dirs {
        app_support: root.join("app_support"),
        caches: root.join("caches"),
    }
}

fn make_controller(dirs: Dirs) -> VaultRegistryController {
    VaultRegistryController::load_default(dirs).expect("load default registry")
}

fn bind_keys(cx: &mut TestAppContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
}

fn open_picker_window(
    cx: &mut TestAppContext,
    controller: VaultRegistryController,
    can_dismiss: bool,
) -> (Entity<VaultPickerWindow>, &mut VisualTestContext) {
    bind_keys(cx);
    let mut controller_opt = Some(controller);
    let (picker, cx) = cx.add_window_view(|window, cx| {
        VaultPickerWindow::new(controller_opt.take(), can_dismiss, window, cx)
    });
    cx.run_until_parked();
    (picker, cx)
}

fn open_workspace_with_registry(
    cx: &mut TestAppContext,
    vault: Option<(VaultId, PathBuf)>,
    controller: VaultRegistryController,
) -> (Entity<WorkspaceView>, &mut VisualTestContext) {
    bind_keys(cx);
    let mut controller_opt = Some(controller);
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let (vault_id, vault_source) = match vault {
            Some((id, path)) => {
                let disk = DiskVault::open(&path).expect("open disk vault");
                (Some(id), Some(Box::new(disk) as Box<dyn VaultSource>))
            }
            None => (None, None),
        };
        let mut view = WorkspaceView::new(vault_source, None, None, window, cx);
        if let Some(id) = vault_id {
            view.set_vault_id(id);
        }
        if let Some(ctrl) = controller_opt.take() {
            view.set_vault_registry(ctrl);
        }
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn picker_windows(cx: &mut TestAppContext) -> Vec<WindowHandle<VaultPickerWindow>> {
    cx.update(|cx| {
        cx.windows()
            .into_iter()
            .filter_map(|w| w.downcast::<VaultPickerWindow>())
            .collect()
    })
}

fn workspace_windows(cx: &mut TestAppContext) -> Vec<WindowHandle<WorkspaceView>> {
    cx.update(|cx| {
        cx.windows()
            .into_iter()
            .filter_map(|w| w.downcast::<WorkspaceView>())
            .collect()
    })
}

fn vcx_picker_windows(cx: &mut VisualTestContext) -> Vec<WindowHandle<VaultPickerWindow>> {
    cx.update(|_, cx| {
        cx.windows()
            .into_iter()
            .filter_map(|w| w.downcast::<VaultPickerWindow>())
            .collect()
    })
}

fn vcx_workspace_windows(cx: &mut VisualTestContext) -> Vec<WindowHandle<WorkspaceView>> {
    cx.update(|_, cx| {
        cx.windows()
            .into_iter()
            .filter_map(|w| w.downcast::<WorkspaceView>())
            .collect()
    })
}

#[test]
fn sheet_width_and_commands_match_design_tokens() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tokens.json");
    let tokens: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(path).expect("tokens")).expect("json");
    assert_eq!(tokens["size"]["sheet_w"].as_f64(), Some(f64::from(SHEET_W)));
    assert_eq!(PICKER_HEADER, "Open a vault \u{00B7} One vault per window");

    let registry = CommandRegistry::new();
    let picker_cmd = CommandName::new("vault.picker").expect("valid command");
    assert_eq!(registry.shortcut(&picker_cmd), Some("\u{21E7}\u{2318}O"));
    let mut state = EditorState::from_text("");
    let res = registry.execute(
        &Invocation {
            name: picker_cmd,
            count: None,
        },
        &mut state,
    );
    assert_eq!(res.action, Some(CommandAction::OpenVaultPicker));

    let new_cmd = CommandName::new("file.new").expect("valid command");
    assert_eq!(registry.shortcut(&new_cmd), Some("\u{2318}N"));
    let res = registry.execute(
        &Invocation {
            name: new_cmd,
            count: None,
        },
        &mut state,
    );
    assert_eq!(res.action, Some(CommandAction::NewNote));
}

#[test]
fn shorten_path_replaces_home_prefix_with_tilde() {
    let home = Path::new("/Users/alice");
    assert_eq!(
        shorten_path_with_home(Path::new("/Users/alice"), Some(home)),
        "~"
    );
    assert_eq!(
        shorten_path_with_home(Path::new("/Users/alice/Documents/notes"), Some(home)),
        "~/Documents/notes"
    );
    assert_eq!(
        shorten_path_with_home(Path::new("/tmp/other"), Some(home)),
        "/tmp/other"
    );
    assert_eq!(
        shorten_path_with_home(Path::new("/Users/alice/notes"), None),
        "/Users/alice/notes"
    );
}

#[gpui::test]
fn vault_picker_lists_recent_and_missing_vaults_and_opens_via_keyboard(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let notes_dir = tmp.path().join("Notes");
    let research_dir = tmp.path().join("Research");
    let archive_dir = tmp.path().join("Archive 2025");
    fs::create_dir_all(&notes_dir).expect("mkdir notes");
    fs::create_dir_all(&research_dir).expect("mkdir research");
    fs::create_dir_all(&archive_dir).expect("mkdir archive");
    fs::write(notes_dir.join("one.md"), "# One\n").expect("write");
    fs::write(notes_dir.join("two.md"), "# Two\n").expect("write");
    fs::write(research_dir.join("paper.md"), "# Paper\n").expect("write");

    let mut ctrl = make_controller(dirs.clone());
    let (notes_id, _, _) = ctrl
        .open_folder(&notes_dir, 100)
        .expect("open notes")
        .expect("not refused");
    let (research_id, _, _) = ctrl
        .open_folder(&research_dir, 200)
        .expect("open research")
        .expect("not refused");
    let (archive_id, _, _) = ctrl
        .open_folder(&archive_dir, 150)
        .expect("open archive")
        .expect("not refused");
    fs::remove_dir_all(&archive_dir).expect("remove archive dir");

    let (picker, vcx) = open_picker_window(cx, ctrl, false);

    picker.read_with(vcx, |win, _| {
        let state = win.state();
        assert!(!state.can_dismiss);
        assert_eq!(state.recent.len(), 2);
        assert_eq!(state.recent[0].id, research_id);
        assert_eq!(state.recent[0].note_count, 1);
        assert_eq!(state.recent[1].id, notes_id);
        assert_eq!(state.recent[1].note_count, 2);
        assert_eq!(state.missing.len(), 1);
        assert_eq!(state.missing[0].id, archive_id);
        assert_eq!(state.missing[0].name, "Archive 2025");
        assert_eq!(state.selected_recent, 0);
        assert_eq!(state.primary_open_label(), "Open Research");
    });

    vcx.simulate_keystrokes("escape");
    vcx.run_until_parked();
    assert_eq!(vcx_picker_windows(vcx).len(), 1);

    vcx.simulate_keystrokes("down");
    vcx.run_until_parked();
    picker.read_with(vcx, |win, _| {
        assert_eq!(win.state().selected_recent, 1);
        assert_eq!(win.state().primary_open_label(), "Open Notes");
    });

    vcx.simulate_keystrokes("up");
    vcx.run_until_parked();
    assert_eq!(
        picker.read_with(vcx, |win, _| win.state().selected_recent),
        0
    );

    vcx.simulate_keystrokes("down enter");
    vcx.run_until_parked();

    assert_eq!(picker_windows(cx).len(), 0);
    let workspaces = workspace_windows(cx);
    assert_eq!(workspaces.len(), 1);
    let notes_ws = workspaces[0];
    cx.update(|cx| {
        let ws = notes_ws.read(cx).expect("notes ws");
        assert_eq!(ws.vault_id(), Some(notes_id));
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&notes_dir).expect("canon"))
        );
    });

    let _ = notes_ws.update(cx, |ws, window, cx| {
        ws.open_vault_picker(window, cx);
    });
    cx.run_until_parked();
    let pickers = picker_windows(cx);
    assert_eq!(pickers.len(), 1);
    let picker_handle = pickers[0];
    cx.update(|cx| {
        assert!(picker_handle.read(cx).expect("picker").state().can_dismiss);
    });

    let _ = picker_handle.update(cx, |_, window, cx| {
        window.dispatch_action(Box::new(CloseActiveTab), cx);
    });
    cx.run_until_parked();
    assert_eq!(picker_windows(cx).len(), 0);

    let _ = notes_ws.update(cx, |ws, window, cx| {
        ws.open_vault_picker(window, cx);
    });
    cx.run_until_parked();
    let picker_handle = picker_windows(cx)[0];
    let _ = picker_handle.update(cx, |view, window, cx| {
        view.open_vault_in_new_window(research_id, &research_dir, window, cx);
    });
    cx.run_until_parked();
    assert_eq!(picker_windows(cx).len(), 0);
    assert_eq!(workspace_windows(cx).len(), 2);
}

#[gpui::test]
fn new_vault_creates_missing_directory_and_opens_workspace_window(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());
    let new_vault_dir = tmp.path().join("BrandNewVault");
    assert!(!new_vault_dir.exists());

    let ctrl = make_controller(dirs);
    let (picker, vcx) = open_picker_window(cx, ctrl, false);

    picker.update_in(vcx, |win, window, cx| {
        win.submit_new_vault_folder(&new_vault_dir, window, cx);
    });
    vcx.run_until_parked();

    assert!(new_vault_dir.is_dir());
    assert_eq!(picker_windows(cx).len(), 0);
    let workspaces = workspace_windows(cx);
    assert_eq!(workspaces.len(), 1);
    cx.update(|cx| {
        let ws = workspaces[0].read(cx).expect("ws");
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&new_vault_dir).expect("canon"))
        );
    });
}

#[gpui::test]
fn prompt_for_new_vault_creates_directory_and_opens_workspace_window(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());
    let chosen_vault_dir = tmp.path().join("PromptedVault");
    assert!(!chosen_vault_dir.exists());

    let ctrl = make_controller(dirs);
    let (picker, vcx) = open_picker_window(cx, ctrl, false);

    picker.update_in(vcx, |win, window, cx| {
        win.prompt_for_vault_folder(FolderPickOrigin::NewVault, window, cx);
    });
    vcx.run_until_parked();

    assert!(cx.did_prompt_for_new_path());
    let chosen_clone = chosen_vault_dir.clone();
    cx.simulate_new_path_selection(move |_| Some(chosen_clone));
    cx.run_until_parked();

    assert!(chosen_vault_dir.is_dir());
    assert_eq!(picker_windows(cx).len(), 0);
    let workspaces = workspace_windows(cx);
    assert_eq!(workspaces.len(), 1);
    cx.update(|cx| {
        let ws = workspaces[0].read(cx).expect("ws");
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&chosen_vault_dir).expect("canon"))
        );
    });
}

#[gpui::test]
fn new_vault_without_registry_surfaces_error_and_cleans_up_dir(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let missing_dir = tmp.path().join("OrphanVault");
    bind_keys(cx);
    let (picker, vcx) =
        cx.add_window_view(|window, cx| VaultPickerWindow::new(None, false, window, cx));
    vcx.run_until_parked();

    picker.update_in(vcx, |win, window, cx| {
        win.submit_new_vault_folder(&missing_dir, window, cx);
    });
    vcx.run_until_parked();

    assert!(!missing_dir.exists());
    picker.read_with(vcx, |win, _| {
        assert_eq!(
            win.state().error.as_deref(),
            Some("Vault registry is unavailable.")
        );
    });
}

#[gpui::test]
fn refusal_sheets_block_nested_network_and_linked_worktree_with_no_override(
    cx: &mut TestAppContext,
) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let parent_dir = tmp.path().join("WorkspaceRoot");
    let notes_dir = parent_dir.join("Notes");
    let child_dir = notes_dir.join("Subfolder");
    fs::create_dir_all(&child_dir).expect("mkdir child");

    let mut ctrl = make_controller(dirs.clone());
    ctrl.open_folder(&notes_dir, 100)
        .expect("open notes")
        .expect("not refused");

    let (picker, cx) = open_picker_window(cx, ctrl, false);

    picker.update_in(cx, |win, window, cx| {
        win.submit_open_folder(&child_dir, window, cx);
    });
    cx.run_until_parked();
    picker.read_with(cx, |win, _| {
        let sheet = win.active_sheet().expect("nested refusal sheet");
        assert!(matches!(
            sheet,
            VaultSheet::Refusal {
                kind: RefusalKind::Nested { other_name },
                ..
            } if other_name == "Notes"
        ));
        assert_eq!(
            sheet.title(),
            "This folder is inside, or contains, the vault 'Notes'."
        );
        assert_eq!(
            sheet.body(),
            "Vaults can't overlap, because both would track the same files."
        );
        assert_eq!(sheet.folder_path(), child_dir.as_path());
    });
    assert_eq!(vcx_workspace_windows(cx).len(), 0);

    let nested_new = notes_dir.join("FreshNested");
    picker.update_in(cx, |win, window, cx| {
        win.submit_new_vault_folder(&nested_new, window, cx);
    });
    cx.run_until_parked();
    assert!(!nested_new.exists());
    picker.read_with(cx, |win, _| {
        let sheet = win.active_sheet().expect("nested new refusal");
        assert_eq!(
            sheet.title(),
            "This folder is inside, or contains, the vault 'Notes'."
        );
    });

    picker.update_in(cx, |win, window, cx| {
        win.submit_new_vault_folder(&parent_dir, window, cx);
    });
    cx.run_until_parked();
    picker.read_with(cx, |win, _| {
        let sheet = win.active_sheet().expect("parent nested refusal");
        assert_eq!(
            sheet.title(),
            "This folder is inside, or contains, the vault 'Notes'."
        );
    });

    let main_repo = tmp.path().join("MainRepo");
    let main_git = main_repo.join(".git");
    let wt_git_dir = main_git.join("worktrees/feature");
    let linked_wt = tmp.path().join("LinkedWorktree");
    fs::create_dir_all(&wt_git_dir).expect("mkdir wt git");
    fs::create_dir_all(&linked_wt).expect("mkdir linked wt");
    fs::write(wt_git_dir.join("commondir"), "../..\n").expect("write commondir");
    let canon_wt_git_dir = fs::canonicalize(&wt_git_dir).expect("canon wt git");
    fs::write(
        linked_wt.join(".git"),
        format!("gitdir: {}\n", canon_wt_git_dir.display()),
    )
    .expect("write .git file");

    picker.update_in(cx, |win, window, cx| {
        win.submit_open_folder(&linked_wt, window, cx);
    });
    cx.run_until_parked();
    let expected_main = fs::canonicalize(&main_repo).expect("canon main");
    picker.read_with(cx, |win, _| {
        let sheet = win.active_sheet().expect("worktree refusal sheet");
        assert!(matches!(
            sheet,
            VaultSheet::Refusal {
                kind: RefusalKind::LinkedWorktree(_),
                ..
            }
        ));
        assert_eq!(
            sheet.title(),
            "Linked worktrees can't be opened as vaults yet."
        );
        assert_eq!(
            sheet.body(),
            format!(
                "Open the main working tree instead: {}.",
                expected_main.display()
            )
        );
    });

    let net_dirs = temp_dirs(&tmp.path().join("net_state"));
    let net_folder = tmp.path().join("NetworkShare");
    fs::create_dir_all(&net_folder).expect("mkdir net");
    let net_ctrl = VaultRegistryController::load_with(
        net_dirs,
        Box::new(PathBookmarks),
        Box::new(FakeVolume {
            local: false,
            case_sensitive: false,
        }),
        Box::new(DiskSnapshotInspector),
    )
    .expect("load net controller");
    picker.update(cx, |win, cx| {
        win.set_registry(net_ctrl, cx);
    });
    picker.update_in(cx, |win, window, cx| {
        win.submit_open_folder(&net_folder, window, cx);
    });
    cx.run_until_parked();
    picker.read_with(cx, |win, _| {
        let sheet = win.active_sheet().expect("network refusal sheet");
        assert!(matches!(
            sheet,
            VaultSheet::Refusal {
                kind: RefusalKind::NetworkVolume,
                ..
            }
        ));
        assert_eq!(
            sheet.title(),
            "Anthology can't watch network folders reliably."
        );
        assert_eq!(
            sheet.body(),
            "Changes from other machines could be missed. Use a folder on this Mac, including a synced folder like iCloud Drive."
        );
    });
    assert_eq!(vcx_workspace_windows(cx).len(), 0);
}

#[gpui::test]
fn locate_already_registered_dialog_handles_open_and_closed_other_vault(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let archive_dir = tmp.path().join("Archive 2025");
    let notes_dir = tmp.path().join("Notes");
    fs::create_dir_all(&archive_dir).expect("mkdir archive");
    fs::create_dir_all(&notes_dir).expect("mkdir notes");

    let mut seed_ctrl = make_controller(dirs.clone());
    let (archive_id, _, _) = seed_ctrl
        .open_folder(&archive_dir, 100)
        .expect("open archive")
        .expect("not refused");
    let (notes_id, _, _) = seed_ctrl
        .open_folder(&notes_dir, 200)
        .expect("open notes")
        .expect("not refused");
    fs::remove_dir_all(&archive_dir).expect("delete archive");

    let ws_ctrl = make_controller(dirs.clone());
    let (_workspace_open_notes, cx) =
        open_workspace_with_registry(cx, Some((notes_id, notes_dir.clone())), ws_ctrl);

    let inspector = MockSnapshotInspector::new().with_count(notes_id, 214);
    let ctrl_open = VaultRegistryController::load_with(
        dirs.clone(),
        Box::new(PathBookmarks),
        Box::new(SystemVolume),
        Box::new(inspector),
    )
    .expect("load controller");

    let picker_handle = cx
        .update(|_, cx| VaultPickerWindow::open_window(Some(ctrl_open), true, cx))
        .expect("open picker");
    cx.run_until_parked();

    let _ = picker_handle.update(cx, |win, window, cx| {
        win.submit_locate_folder(archive_id, &notes_dir, window, cx);
    });
    cx.run_until_parked();

    cx.update(|_, cx| {
        let win = picker_handle.read(cx).expect("picker");
        let sheet = win.active_sheet().expect("already registered sheet");
        assert_eq!(sheet.title(), "This folder is already the vault 'Notes'.");
        assert_eq!(
            sheet.body(),
            "You're locating 'Archive 2025', but this folder belongs to 'Notes', which is open in another window."
        );
        assert_eq!(
            sheet.already_registered_primary_label().as_deref(),
            Some("Switch to 'Notes'")
        );
        assert_eq!(
            sheet.already_registered_remove_label().as_deref(),
            Some("Remove 'Notes' (deletes 214 snapshots)")
        );
        assert!(!sheet.already_registered_remove_enabled());
        assert_eq!(
            sheet.already_registered_disabled_hint().as_deref(),
            Some("Close the 'Notes' window first to remove it.")
        );
    });

    let _ = picker_handle.update(cx, |win, window, cx| {
        win.resolve_already_registered_remove(window, cx);
    });
    cx.run_until_parked();
    assert_eq!(vcx_picker_windows(cx).len(), 1);

    let dirs2 = temp_dirs(&tmp.path().join("second_state"));
    let archive2 = tmp.path().join("Archive2");
    let notes2 = tmp.path().join("Notes2");
    fs::create_dir_all(&archive2).expect("mkdir archive2");
    fs::create_dir_all(&notes2).expect("mkdir notes2");
    let mut seed2 = make_controller(dirs2.clone());
    let (archive2_id, _, _) = seed2
        .open_folder(&archive2, 100)
        .expect("open archive2")
        .expect("ok");
    let (notes2_id, _, _) = seed2
        .open_folder(&notes2, 200)
        .expect("open notes2")
        .expect("ok");
    fs::remove_dir_all(&archive2).expect("remove archive2");

    let ctrl2 = VaultRegistryController::load_with(
        dirs2,
        Box::new(PathBookmarks),
        Box::new(SystemVolume),
        Box::new(MockSnapshotInspector::new().with_count(notes2_id, 5)),
    )
    .expect("load ctrl2");
    let _ = picker_handle.update(cx, |win, _, cx| {
        win.set_registry(ctrl2, cx);
    });
    let _ = picker_handle.update(cx, |win, window, cx| {
        win.submit_locate_folder(archive2_id, &notes2, window, cx);
    });
    cx.run_until_parked();
    cx.update(|_, cx| {
        let win = picker_handle.read(cx).expect("picker");
        let sheet = win.active_sheet().expect("already registered closed");
        assert_eq!(
            sheet.already_registered_primary_label().as_deref(),
            Some("Open 'Notes2' instead")
        );
        assert_eq!(
            sheet.already_registered_remove_label().as_deref(),
            Some("Remove 'Notes2' (deletes 5 snapshots)")
        );
        assert!(sheet.already_registered_remove_enabled());
        assert_eq!(sheet.already_registered_disabled_hint(), None);
    });

    let _ = picker_handle.update(cx, |win, window, cx| {
        win.resolve_already_registered_remove(window, cx);
    });
    cx.run_until_parked();
    assert_eq!(vcx_picker_windows(cx).len(), 0);
    let workspaces = vcx_workspace_windows(cx);
    assert_eq!(workspaces.len(), 2);
    cx.update(|_, cx| {
        let has_relocated = workspaces.iter().any(|w| {
            w.read(cx).ok().is_some_and(|ws| {
                ws.vault_id() == Some(archive2_id)
                    && ws.vault().map(|v| v.root().to_path_buf())
                        == Some(fs::canonicalize(&notes2).expect("canon notes2"))
            })
        });
        assert!(has_relocated);
    });
}

#[gpui::test]
fn locate_low_overlap_warns_and_allows_confirmation_and_clean_relocation(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let research_old = tmp.path().join("Research");
    let wrong_folder = tmp.path().join("WrongFolder");
    let good_folder = tmp.path().join("RestoredResearch");
    fs::create_dir_all(&research_old).expect("mkdir old");
    fs::create_dir_all(&wrong_folder).expect("mkdir wrong");
    fs::create_dir_all(&good_folder).expect("mkdir good");

    fs::write(wrong_folder.join("a.md"), "a").expect("write");
    fs::write(wrong_folder.join("unrelated.md"), "u").expect("write");

    fs::write(good_folder.join("a.md"), "a").expect("write");
    fs::write(good_folder.join("b.md"), "b").expect("write");
    fs::write(good_folder.join("c.md"), "c").expect("write");

    let mut seed = make_controller(dirs.clone());
    let (research_id, _, _) = seed
        .open_folder(&research_old, 100)
        .expect("open research")
        .expect("ok");
    fs::remove_dir_all(&research_old).expect("delete old");

    let ctrl = VaultRegistryController::load_with(
        dirs,
        Box::new(PathBookmarks),
        Box::new(SystemVolume),
        Box::new(
            MockSnapshotInspector::new()
                .with_paths(research_id, vec!["a.md", "b.md", "c.md", "d.md"]),
        ),
    )
    .expect("load ctrl");

    let (picker, vcx) = open_picker_window(cx, ctrl, false);

    picker.update_in(vcx, |win, window, cx| {
        win.submit_locate_folder(research_id, &wrong_folder, window, cx);
    });
    vcx.run_until_parked();
    picker.read_with(vcx, |win, _| {
        let sheet = win.active_sheet().expect("low overlap sheet");
        assert!(matches!(
            sheet,
            VaultSheet::LowOverlap { percent: 25, .. }
        ));
        assert_eq!(
            sheet.body(),
            "This folder doesn't look like 'Research'. Only 25% of its files match the last snapshot."
        );
        assert_eq!(sheet.folder_path(), wrong_folder.as_path());
    });

    picker.update(vcx, |win, cx| {
        win.dismiss_sheet(cx);
    });
    vcx.run_until_parked();
    assert_eq!(
        picker.read_with(vcx, |win, _| win.active_sheet().cloned()),
        None
    );

    picker.update_in(vcx, |win, window, cx| {
        win.submit_locate_folder(research_id, &wrong_folder, window, cx);
    });
    vcx.run_until_parked();
    picker.update_in(vcx, |win, window, cx| {
        win.confirm_low_overlap_locate(window, cx);
    });
    vcx.run_until_parked();
    assert_eq!(picker_windows(cx).len(), 0);
    let workspaces = workspace_windows(cx);
    assert_eq!(workspaces.len(), 1);
    cx.update(|cx| {
        let ws = workspaces[0].read(cx).expect("ws");
        assert_eq!(ws.vault_id(), Some(research_id));
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&wrong_folder).expect("canon wrong"))
        );
    });

    let dirs2 = temp_dirs(&tmp.path().join("clean_state"));
    let old2 = tmp.path().join("ResearchClean");
    fs::create_dir_all(&old2).expect("mkdir old2");
    let mut seed2 = make_controller(dirs2.clone());
    let (id2, _, _) = seed2.open_folder(&old2, 100).expect("open").expect("ok");
    fs::remove_dir_all(&old2).expect("remove old2");
    let ctrl2 = VaultRegistryController::load_with(
        dirs2,
        Box::new(PathBookmarks),
        Box::new(SystemVolume),
        Box::new(
            MockSnapshotInspector::new().with_paths(id2, vec!["a.md", "b.md", "c.md", "d.md"]),
        ),
    )
    .expect("ctrl2");
    let picker2 = cx
        .update(|cx| VaultPickerWindow::open_window(Some(ctrl2), true, cx))
        .expect("open picker2");
    cx.run_until_parked();
    let _ = picker2.update(cx, |win, window, cx| {
        win.submit_locate_folder(id2, &good_folder, window, cx);
    });
    cx.run_until_parked();
    assert_eq!(picker_windows(cx).len(), 0);
    let workspaces = workspace_windows(cx);
    assert_eq!(workspaces.len(), 2);
    cx.update(|cx| {
        let found = workspaces.iter().any(|w| {
            w.read(cx).ok().is_some_and(|ws| {
                ws.vault_id() == Some(id2)
                    && ws.vault().map(|v| v.root().to_path_buf())
                        == Some(fs::canonicalize(&good_folder).expect("canon good"))
            })
        });
        assert!(found);
    });
}

#[gpui::test]
fn remove_missing_vault_confirmation_sheet_deletes_history_and_registry_entry(
    cx: &mut TestAppContext,
) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let archive_dir = tmp.path().join("Archive 2025");
    fs::create_dir_all(&archive_dir).expect("mkdir archive");
    let mut ctrl = make_controller(dirs.clone());
    let (archive_id, _, _) = ctrl
        .open_folder(&archive_dir, 100)
        .expect("open")
        .expect("ok");
    let paths = ctrl.vault_paths(archive_id);
    fs::create_dir_all(paths.external_repo_dir.clone()).expect("mkdir repo");
    fs::write(
        paths.external_repo_dir.join("HEAD"),
        "ref: refs/heads/main\n",
    )
    .expect("write head");
    fs::create_dir_all(paths.db_path.parent().expect("cache parent")).expect("mkdir cache");
    fs::write(&paths.db_path, "dummy").expect("write db");
    fs::remove_dir_all(&archive_dir).expect("remove archive");

    let (picker, cx) = open_picker_window(cx, ctrl, false);

    picker.update(cx, |win, cx| {
        win.request_remove_missing_vault(archive_id, cx);
    });
    cx.run_until_parked();

    picker.read_with(cx, |win, _| {
        let sheet = win.active_sheet().expect("remove confirmation sheet");
        assert!(matches!(
            sheet,
            VaultSheet::ConfirmRemoveMissing { vault_id, .. } if *vault_id == archive_id
        ));
        assert_eq!(
            sheet.body(),
            "Remove 'Archive 2025' from Anthology? Its snapshot history will be permanently deleted and can't be recovered. The folder and its Git history aren't touched, if you find them later."
        );
    });

    picker.update(cx, |win, cx| {
        win.confirm_remove_missing_vault(cx);
    });
    cx.run_until_parked();

    picker.read_with(cx, |win, _| {
        assert_eq!(win.active_sheet(), None);
        assert!(win.state().missing.is_empty());
    });
    assert!(!paths.external_repo_dir.exists());
    assert!(!paths.db_path.exists());
}

#[gpui::test]
fn empty_vault_screen_shows_heading_and_creates_notes_via_cmd_n(cx: &mut TestAppContext) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());
    let empty_dir = tmp.path().join("FreshVault");
    fs::create_dir_all(&empty_dir).expect("mkdir empty");

    let mut ctrl = make_controller(dirs);
    let (id, _, _) = ctrl
        .open_folder(&empty_dir, 100)
        .expect("open")
        .expect("ok");

    let (workspace, cx) = open_workspace_with_registry(cx, Some((id, empty_dir.clone())), ctrl);

    workspace.read_with(cx, |ws, _| {
        assert!(ws.is_empty_vault_screen_visible());
        assert_eq!(
            ws.empty_vault_heading().as_deref(),
            Some("FreshVault is empty")
        );
        assert_eq!(ws.tab_count(), 0);
    });

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        assert!(!ws.is_empty_vault_screen_visible());
        assert_eq!(ws.tab_count(), 1);
        let ed = ws.focused_editor().expect("editor").read(cx);
        let text = ed.note().text();
        assert!(text.is_draft());
        assert_eq!(text.draft_display_name(), Some("Untitled"));
        assert!(text.file_path().is_none());
    });
    assert!(!empty_dir.join("Untitled.md").exists());

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        assert_eq!(ws.tab_count(), 2);
        let ed = ws.focused_editor().expect("editor").read(cx);
        let text = ed.note().text();
        assert!(text.is_draft());
        assert_eq!(text.draft_display_name(), Some("Untitled 2"));
        assert!(text.file_path().is_none());
    });
    assert!(!empty_dir.join("Untitled.md").exists());
    assert!(!empty_dir.join("Untitled 2.md").exists());

    cx.dispatch_action(anthology_app::Save);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        let path = ws
            .focused_editor()
            .expect("editor")
            .read(cx)
            .note()
            .text()
            .file_path()
            .expect("saved file path")
            .to_path_buf();
        assert_eq!(
            path.file_name().and_then(|n| n.to_str()),
            Some("Untitled.md")
        );
    });
    assert!(empty_dir.join("Untitled.md").exists());
}

#[gpui::test]
fn opening_another_vault_from_picker_preserves_dirty_tab_in_existing_window(
    cx: &mut TestAppContext,
) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let vault_a = tmp.path().join("VaultA");
    let vault_b = tmp.path().join("VaultB");
    fs::create_dir_all(&vault_a).expect("mkdir a");
    fs::create_dir_all(&vault_b).expect("mkdir b");
    let note_a = vault_a.join("draft.md");
    fs::write(&note_a, "initial\n").expect("write draft");

    let mut ctrl = make_controller(dirs);
    let (id_a, _, _) = ctrl
        .open_folder(&vault_a, 100)
        .expect("open a")
        .expect("ok");
    let (id_b, _, _) = ctrl
        .open_folder(&vault_b, 200)
        .expect("open b")
        .expect("ok");

    let (workspace, cx) = open_workspace_with_registry(cx, Some((id_a, vault_a)), ctrl);

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("draft.md"), false, None, window, cx));
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| {
            ed.state().insert_text("unsaved edit ");
            cx.notify();
        });
    });
    cx.run_until_parked();

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    let pickers = vcx_picker_windows(cx);
    assert_eq!(pickers.len(), 1);
    let picker = pickers[0];

    let _ = picker.update(cx, |win, window, cx| {
        assert!(win.open_vault_by_id(id_b, &vault_b, window, cx));
    });
    cx.run_until_parked();

    assert_eq!(vcx_picker_windows(cx).len(), 0);
    assert_eq!(vcx_workspace_windows(cx).len(), 2);

    workspace.read_with(cx, |ws, cx| {
        assert_eq!(ws.vault_id(), Some(id_a));
        assert_eq!(ws.tab_count(), 1);
        let editor = ws.focused_editor().expect("editor").read(cx);
        assert!(editor.note().text().is_dirty());
        assert!(editor.note().text().text().contains("unsaved edit "));
    });
}

#[gpui::test]
fn opening_currently_open_vault_via_enter_cmd_enter_or_switch_does_not_duplicate_or_reload(
    cx: &mut TestAppContext,
) {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dirs = temp_dirs(tmp.path());

    let notes_dir = tmp.path().join("Notes");
    let archive_dir = tmp.path().join("Archive");
    fs::create_dir_all(&notes_dir).expect("mkdir notes");
    fs::create_dir_all(&archive_dir).expect("mkdir archive");
    fs::write(notes_dir.join("keep.md"), "hello\n").expect("write keep");

    let mut ctrl = make_controller(dirs);
    let (archive_id, _, _) = ctrl
        .open_folder(&archive_dir, 100)
        .expect("open archive")
        .expect("ok");
    let (notes_id, _, _) = ctrl
        .open_folder(&notes_dir, 200)
        .expect("open notes")
        .expect("ok");
    fs::remove_dir_all(&archive_dir).expect("remove archive");

    let (workspace, cx) =
        open_workspace_with_registry(cx, Some((notes_id, notes_dir.clone())), ctrl);

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("keep.md"), false, None, window, cx));
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| {
            ed.state().insert_text("in-memory ");
            cx.notify();
        });
    });
    cx.run_until_parked();

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    let picker = vcx_picker_windows(cx)[0];
    let _ = picker.update(cx, |win, window, cx| {
        win.open_vault_by_id(notes_id, &notes_dir, window, cx);
    });
    cx.run_until_parked();
    assert_eq!(vcx_picker_windows(cx).len(), 0);
    assert_eq!(vcx_workspace_windows(cx).len(), 1);
    workspace.read_with(cx, |ws, cx| {
        assert_eq!(ws.vault_id(), Some(notes_id));
        let text = ws
            .focused_editor()
            .expect("ed")
            .read(cx)
            .note()
            .text()
            .text();
        assert!(text.contains("in-memory "));
    });

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    let picker = vcx_picker_windows(cx)[0];
    let _ = picker.update(cx, |win, window, cx| {
        win.open_vault_in_new_window(notes_id, &notes_dir, window, cx);
    });
    cx.run_until_parked();
    assert_eq!(vcx_picker_windows(cx).len(), 0);
    assert_eq!(vcx_workspace_windows(cx).len(), 1);

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    let picker = vcx_picker_windows(cx)[0];
    let _ = picker.update(cx, |win, window, cx| {
        win.submit_locate_folder(archive_id, &notes_dir, window, cx);
    });
    cx.run_until_parked();
    cx.update(|_, cx| {
        assert!(matches!(
            picker.read(cx).expect("picker").active_sheet().cloned(),
            Some(VaultSheet::AlreadyRegistered {
                other_is_open: true,
                ..
            })
        ));
    });
    let _ = picker.update(cx, |win, window, cx| {
        win.resolve_already_registered_open(window, cx);
    });
    cx.run_until_parked();
    assert_eq!(vcx_picker_windows(cx).len(), 0);
    assert_eq!(vcx_workspace_windows(cx).len(), 1);
    workspace.read_with(cx, |ws, cx| {
        assert_eq!(ws.vault_id(), Some(notes_id));
        let text = ws
            .focused_editor()
            .expect("ed")
            .read(cx)
            .note()
            .text()
            .text();
        assert!(text.contains("in-memory "));
    });
}
