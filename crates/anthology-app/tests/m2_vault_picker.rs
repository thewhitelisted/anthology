use std::collections::HashMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::{
    CommandAction, CommandRegistry, DiskSnapshotInspector, EditorState, NewNote, OpenFileFinder,
    OpenVaultPicker, PICKER_HEADER, RefusalKind, SHEET_W, SnapshotInspector,
    VaultRegistryController, VaultSheet, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys,
};
use anthology_vault::registry::Dirs;
use anthology_vault::registry::store::VaultId;
use anthology_vault::registry::system::{PathBookmarks, SystemVolume, Volume};
use anthology_vim::{CommandName, Invocation};
use gpui::{Entity, TestAppContext, VisualTestContext};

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

fn open_workspace_with_registry(
    cx: &mut TestAppContext,
    vault: Option<(VaultId, PathBuf)>,
    controller: VaultRegistryController,
    open_picker: bool,
) -> (Entity<WorkspaceView>, &mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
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
        if open_picker {
            view.open_vault_picker(window, cx);
        } else {
            view.focus_current(window, cx);
        }
        view
    });
    cx.run_until_parked();
    (workspace, cx)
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

    let (workspace, cx) = open_workspace_with_registry(cx, None, ctrl, true);

    workspace.read_with(cx, |ws, _| {
        assert!(ws.is_vault_picker_open());
        let picker = ws.vault_picker_state().expect("picker state");
        assert!(!picker.can_dismiss);
        assert_eq!(picker.recent.len(), 2);
        assert_eq!(picker.recent[0].id, research_id);
        assert_eq!(picker.recent[0].note_count, 1);
        assert_eq!(picker.recent[1].id, notes_id);
        assert_eq!(picker.recent[1].note_count, 2);
        assert_eq!(picker.missing.len(), 1);
        assert_eq!(picker.missing[0].id, archive_id);
        assert_eq!(picker.missing[0].name, "Archive 2025");
        assert_eq!(picker.selected_recent, 0);
        assert_eq!(picker.primary_open_label(), "Open Research");
    });

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| ws.is_vault_picker_open()));

    cx.simulate_keystrokes("down");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        let picker = ws.vault_picker_state().expect("picker state");
        assert_eq!(picker.selected_recent, 1);
        assert_eq!(picker.primary_open_label(), "Open Notes");
    });

    cx.simulate_keystrokes("up");
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws
            .vault_picker_state()
            .map(|p| p.selected_recent)),
        Some(0)
    );

    cx.simulate_keystrokes("down enter");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert!(!ws.is_vault_picker_open());
        assert_eq!(ws.vault_id(), Some(notes_id));
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&notes_dir).expect("canon"))
        );
    });

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert!(ws.is_vault_picker_open());
        assert!(ws.vault_picker_state().expect("picker").can_dismiss);
    });

    cx.simulate_keystrokes("escape");
    cx.run_until_parked();
    assert!(!workspace.read_with(cx, |ws, _| ws.is_vault_picker_open()));

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    let windows_before = cx.update(|_, cx| cx.windows().len());
    cx.simulate_keystrokes("down cmd-enter");
    cx.run_until_parked();
    let windows_after = cx.update(|_, cx| cx.windows().len());
    assert_eq!(windows_after, windows_before + 1);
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

    let (workspace, cx) = open_workspace_with_registry(cx, None, ctrl, true);

    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_open_folder(&child_dir, window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.vault_id(), None);
        let sheet = ws.active_vault_sheet().expect("nested refusal sheet");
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

    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_new_vault_folder(&parent_dir, window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        let sheet = ws.active_vault_sheet().expect("parent nested refusal");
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

    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_open_folder(&linked_wt, window, cx);
    });
    cx.run_until_parked();
    let expected_main = fs::canonicalize(&main_repo).expect("canon main");
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.vault_id(), None);
        let sheet = ws.active_vault_sheet().expect("worktree refusal sheet");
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
    workspace.update(cx, |ws, _| {
        ws.set_vault_registry(net_ctrl);
    });
    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_open_folder(&net_folder, window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.vault_id(), None);
        let sheet = ws.active_vault_sheet().expect("network refusal sheet");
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

    let inspector = MockSnapshotInspector::new().with_count(notes_id, 214);
    let ctrl_closed = VaultRegistryController::load_with(
        dirs.clone(),
        Box::new(PathBookmarks),
        Box::new(SystemVolume),
        Box::new(inspector),
    )
    .expect("load controller");

    let (workspace_open_notes, cx) =
        open_workspace_with_registry(cx, Some((notes_id, notes_dir.clone())), ctrl_closed, true);

    workspace_open_notes.update_in(cx, |ws, window, cx| {
        ws.submit_locate_folder(archive_id, &notes_dir, window, cx);
    });
    cx.run_until_parked();
    workspace_open_notes.read_with(cx, |ws, _| {
        let sheet = ws.active_vault_sheet().expect("already registered sheet");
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

    workspace_open_notes.update_in(cx, |ws, window, cx| {
        ws.resolve_already_registered_remove(window, cx);
    });
    cx.run_until_parked();
    assert_eq!(
        workspace_open_notes.read_with(cx, |ws, _| ws.vault_id()),
        Some(notes_id)
    );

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
    workspace_open_notes.update(cx, |ws, _| {
        ws.set_vault_registry(ctrl2);
    });
    workspace_open_notes.update_in(cx, |ws, window, cx| {
        ws.submit_locate_folder(archive2_id, &notes2, window, cx);
    });
    cx.run_until_parked();
    workspace_open_notes.read_with(cx, |ws, _| {
        let sheet = ws.active_vault_sheet().expect("already registered closed");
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

    workspace_open_notes.update_in(cx, |ws, window, cx| {
        ws.resolve_already_registered_remove(window, cx);
    });
    cx.run_until_parked();
    workspace_open_notes.read_with(cx, |ws, _| {
        assert!(!ws.is_vault_picker_open());
        assert_eq!(ws.vault_id(), Some(archive2_id));
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&notes2).expect("canon notes2"))
        );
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

    let (workspace, cx) = open_workspace_with_registry(cx, None, ctrl, true);

    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_locate_folder(research_id, &wrong_folder, window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.vault_id(), None);
        let sheet = ws.active_vault_sheet().expect("low overlap sheet");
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

    workspace.update(cx, |ws, cx| {
        ws.dismiss_vault_sheet(cx);
    });
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_vault_sheet().cloned()),
        None
    );

    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_locate_folder(research_id, &wrong_folder, window, cx);
    });
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        ws.confirm_low_overlap_locate(window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert!(!ws.is_vault_picker_open());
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
    workspace.update(cx, |ws, _| ws.set_vault_registry(ctrl2));
    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_locate_folder(id2, &good_folder, window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.active_vault_sheet(), None);
        assert_eq!(ws.vault_id(), Some(id2));
        assert_eq!(
            ws.vault().map(|v| v.root().to_path_buf()),
            Some(fs::canonicalize(&good_folder).expect("canon good"))
        );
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

    let (workspace, cx) = open_workspace_with_registry(cx, None, ctrl, true);

    workspace.update(cx, |ws, cx| {
        ws.request_remove_missing_vault(archive_id, cx);
    });
    cx.run_until_parked();

    workspace.read_with(cx, |ws, _| {
        let sheet = ws.active_vault_sheet().expect("remove confirmation sheet");
        assert!(matches!(
            sheet,
            VaultSheet::ConfirmRemoveMissing { vault_id, .. } if *vault_id == archive_id
        ));
        assert_eq!(
            sheet.body(),
            "Remove 'Archive 2025' from Anthology? Its snapshot history will be permanently deleted and can't be recovered. The folder and its Git history aren't touched, if you find them later."
        );
    });

    workspace.update(cx, |ws, cx| {
        ws.confirm_remove_missing_vault(cx);
    });
    cx.run_until_parked();

    workspace.read_with(cx, |ws, _| {
        assert_eq!(ws.active_vault_sheet(), None);
        let picker = ws.vault_picker_state().expect("picker");
        assert!(picker.missing.is_empty());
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

    let (workspace, cx) =
        open_workspace_with_registry(cx, Some((id, empty_dir.clone())), ctrl, false);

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
        let path = ws
            .focused_editor()
            .expect("editor")
            .read(cx)
            .note()
            .text()
            .file_path()
            .expect("file path")
            .to_path_buf();
        assert_eq!(
            path.file_name().and_then(|n| n.to_str()),
            Some("Untitled.md")
        );
    });

    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        assert_eq!(ws.tab_count(), 2);
        let path = ws
            .focused_editor()
            .expect("editor")
            .read(cx)
            .note()
            .text()
            .file_path()
            .expect("file path")
            .to_path_buf();
        assert_eq!(
            path.file_name().and_then(|n| n.to_str()),
            Some("Untitled 2.md")
        );
    });
}

#[gpui::test]
fn switching_vaults_is_refused_with_dirty_tab_without_losing_edits(cx: &mut TestAppContext) {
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

    let (workspace, cx) = open_workspace_with_registry(cx, Some((id_a, vault_a)), ctrl, false);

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
    assert!(workspace.read_with(cx, |ws, _| ws.is_vault_picker_open()));

    cx.dispatch_action(OpenFileFinder);
    cx.dispatch_action(NewNote);
    cx.run_until_parked();
    workspace.read_with(cx, |ws, _| {
        assert!(ws.is_vault_picker_open());
        assert_eq!(ws.active_modal(), None);
        assert_eq!(ws.tab_count(), 1);
    });

    workspace.update_in(cx, |ws, window, cx| {
        assert!(!ws.open_vault_by_id(id_b, &vault_b, window, cx));
    });
    cx.run_until_parked();

    workspace.read_with(cx, |ws, cx| {
        assert!(!ws.is_vault_picker_open());
        assert_eq!(ws.vault_id(), Some(id_a));
        assert_eq!(ws.tab_count(), 1);
        let editor = ws.focused_editor().expect("editor").read(cx);
        assert!(editor.note().text().is_dirty());
        assert!(editor.note().text().text().contains("unsaved edit "));
        assert!(!editor.note().text().status_message().is_empty());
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
        open_workspace_with_registry(cx, Some((notes_id, notes_dir.clone())), ctrl, false);

    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.open_note_path(Path::new("keep.md"), false, None, window, cx));
        let editor = ws.focused_editor().expect("editor").clone();
        editor.update(cx, |ed, cx| {
            ed.state().insert_text("in-memory ");
            cx.notify();
        });
    });
    cx.run_until_parked();

    let windows_before = cx.update(|_, cx| cx.windows().len());

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    cx.simulate_keystrokes("enter");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        assert!(!ws.is_vault_picker_open());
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
    assert_eq!(cx.update(|_, cx| cx.windows().len()), windows_before);

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    cx.simulate_keystrokes("cmd-enter");
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        assert!(!ws.is_vault_picker_open());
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
    assert_eq!(cx.update(|_, cx| cx.windows().len()), windows_before);

    cx.dispatch_action(OpenVaultPicker);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        ws.submit_locate_folder(archive_id, &notes_dir, window, cx);
    });
    cx.run_until_parked();
    assert!(matches!(
        workspace.read_with(cx, |ws, _| ws.active_vault_sheet().cloned()),
        Some(VaultSheet::AlreadyRegistered {
            other_is_open: true,
            ..
        })
    ));
    workspace.update_in(cx, |ws, window, cx| {
        ws.resolve_already_registered_open(window, cx);
    });
    cx.run_until_parked();
    workspace.read_with(cx, |ws, cx| {
        assert!(!ws.is_vault_picker_open());
        assert_eq!(ws.active_vault_sheet(), None);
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
    assert_eq!(cx.update(|_, cx| cx.windows().len()), windows_before);
}
