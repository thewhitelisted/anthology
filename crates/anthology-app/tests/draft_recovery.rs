use std::fs;
use std::io::{Error, ErrorKind, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::time::Duration;

use anthology_app::draft_recovery::{
    DRAFT_RECOVERY_LOG_NAME, DraftRecord, DraftRecoveryStore, RESERVE_BYTES, RESERVE_FILE_NAME,
};
use anthology_app::vault::DiskVault;
use anthology_app::{
    ActiveModal, CloseActiveTab, EditorView, Save, WorkspaceView, allows_quit, bind_editor_keys,
    bind_workspace_keys, prepare_app_quit,
};
use anthology_vault::disk_guard::{self, SaveError};
use gpui::{Entity, TestAppContext, VisualTestContext};
use tempfile::{TempDir, tempdir};

struct Home {
    dir: TempDir,
}

impl Home {
    fn new() -> Self {
        let home = Self {
            dir: tempdir().expect("tempdir"),
        };
        fs::create_dir_all(home.vault().join("work")).expect("mkdir vault");
        home
    }

    fn path(&self, name: &str) -> PathBuf {
        fs::canonicalize(self.dir.path())
            .expect("canonical home")
            .join(name)
    }

    fn vault(&self) -> PathBuf {
        self.path("vault")
    }

    fn store(&self) -> DraftRecoveryStore {
        DraftRecoveryStore::new(self.path("support/draft-recovery"), Some(self.path("logs")))
    }

    fn kept(&self) -> Vec<DraftRecord> {
        self.store()
            .pending()
            .into_iter()
            .map(|(_, record)| record.expect("readable record"))
            .collect()
    }

    fn kept_texts(&self) -> Vec<String> {
        self.kept().into_iter().map(|record| record.text).collect()
    }

    fn block_work_folder(&self) {
        fs::remove_dir(self.vault().join("work")).expect("remove folder");
        fs::write(self.vault().join("work"), "a file in the way").expect("block folder");
    }

    fn unblock_work_folder(&self) {
        fs::remove_file(self.vault().join("work")).expect("unblock folder");
    }
}

fn launch<'a>(
    cx: &'a mut TestAppContext,
    vault: &Path,
    store: DraftRecoveryStore,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|app| {
        bind_editor_keys(app);
        bind_workspace_keys(app);
    });
    let vault = DiskVault::open(vault).expect("open vault");
    let (workspace, cx) = cx.add_window_view(move |window, cx| {
        let mut view = WorkspaceView::new(Some(Box::new(vault)), None, None, window, cx);
        view.enable_draft_recovery(store, window, cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn focused(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Entity<EditorView> {
    workspace
        .read_with(cx, |ws, _| ws.focused_editor().cloned())
        .expect("focused editor")
}

fn new_draft(
    workspace: &Entity<WorkspaceView>,
    folder: &str,
    text: &str,
    cx: &mut VisualTestContext,
) -> Entity<EditorView> {
    workspace.update_in(cx, |ws, window, cx| {
        ws.new_note_in_folder(Path::new(folder), window, cx)
            .expect("new draft");
    });
    cx.run_until_parked();
    let editor = focused(workspace, cx);
    type_into(&editor, text, cx);
    editor
}

fn type_into(editor: &Entity<EditorView>, text: &str, cx: &mut VisualTestContext) {
    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        ed.state().insert_text(text);
        cx.notify();
    });
    cx.run_until_parked();
}

fn text_of(editor: &Entity<EditorView>, cx: &mut VisualTestContext) -> String {
    editor.read_with(cx, |ed, _| ed.note().text().text())
}

fn tab_count(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> usize {
    workspace.read_with(cx, |ws, _| ws.tab_count())
}

fn toast(workspace: &Entity<WorkspaceView>, cx: &mut VisualTestContext) -> String {
    workspace
        .read_with(cx, |ws, _| ws.toast_message().map(str::to_owned))
        .unwrap_or_default()
}

#[gpui::test]
fn drafts_that_cannot_be_saved_at_a_forced_quit_come_back_at_the_next_launch(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
) {
    let home = Home::new();
    let (workspace, cx) = launch(first, &home.vault(), home.store());
    new_draft(&workspace, "work", "# Same\r\none \u{e9}", cx);
    new_draft(&workspace, "work", "# Same\ntwo", cx);
    new_draft(&workspace, "", "# Fine\nthree", cx);
    home.block_work_folder();

    cx.cx.update(prepare_app_quit);
    let written = home.store().pending();
    cx.cx.update(prepare_app_quit);
    assert_eq!(home.store().pending(), written, "written only once");

    assert_eq!(
        home.kept_texts(),
        vec!["# Same\r\none \u{e9}", "# Same\ntwo"]
    );
    assert_eq!(
        fs::read_to_string(home.vault().join("Fine.md")).expect("saved draft"),
        "# Fine\nthree"
    );

    home.unblock_work_folder();
    let (workspace, cx) = launch(second, &home.vault(), home.store());
    assert_eq!(tab_count(&workspace, cx), 2);
    assert!(toast(&workspace, cx).contains("Recovered 2 unsaved drafts"));
    assert_eq!(home.kept().len(), 2, "kept until saved or discarded");
    let editor = focused(&workspace, cx);
    editor.read_with(cx, |ed, _| {
        let note = ed.note();
        let text = note.text();
        assert!(text.is_draft() && text.is_dirty());
        assert_eq!(text.text(), "# Same\ntwo");
        assert_eq!(text.draft_display_name(), Some("Recovered draft 2"));
        assert_eq!(
            text.draft_target_dir(),
            Some(home.vault().join("work").as_path())
        );
    });

    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert_eq!(
        fs::read_to_string(home.vault().join("work/Same.md")).expect("saved recovered draft"),
        "# Same\ntwo"
    );
    assert_eq!(home.kept_texts(), vec!["# Same\r\none \u{e9}"]);
}

#[gpui::test]
fn a_recovered_draft_is_only_forgotten_when_its_last_view_is_discarded(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
) {
    let home = Home::new();
    let (workspace, cx) = launch(first, &home.vault(), home.store());
    new_draft(&workspace, "work", "keep me", cx);
    home.block_work_folder();
    cx.cx.update(prepare_app_quit);

    let (workspace, cx) = launch(second, &home.vault(), home.store());
    let editor = focused(&workspace, cx);
    assert!(!cx.cx.update(allows_quit));
    cx.dispatch_action(anthology_app::SplitRight);
    cx.run_until_parked();
    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(home.kept_texts(), vec!["keep me"]);

    editor.update(cx, |ed, cx| {
        ed.set_vim_enabled(false, cx);
        ed.state().set_selection(0, 7);
        ed.state().backspace();
        cx.notify();
    });
    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    assert_eq!(
        workspace.read_with(cx, |ws, _| ws.active_modal()),
        Some(ActiveModal::ConfirmCloseTab),
        "an emptied recovered draft still asks"
    );
    assert_eq!(home.kept_texts(), vec!["keep me"]);
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.confirm_close_discard(window, cx));
    });
    assert_eq!(home.kept_texts(), Vec::<String>::new());
}

#[gpui::test]
fn a_second_forced_quit_keeps_the_latest_text_of_a_recovered_draft_once(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
    third: &mut TestAppContext,
) {
    let home = Home::new();
    let (workspace, cx) = launch(first, &home.vault(), home.store());
    new_draft(&workspace, "work", "old", cx);
    home.block_work_folder();
    cx.cx.update(prepare_app_quit);

    let (workspace, cx) = launch(second, &home.vault(), home.store());
    let editor = focused(&workspace, cx);
    type_into(&editor, "new ", cx);
    cx.cx.update(prepare_app_quit);
    assert_eq!(home.kept_texts(), vec!["new old"]);

    let (workspace, cx) = launch(third, &home.vault(), home.store());
    let editor = focused(&workspace, cx);
    assert_eq!(text_of(&editor, cx), "new old");
    editor.update(cx, |ed, _| {
        ed.state().set_selection(0, 7);
        ed.state().backspace();
    });
    cx.cx.update(prepare_app_quit);
    assert_eq!(home.kept_texts(), vec!["new old"]);
}

#[gpui::test]
fn a_moved_vault_is_not_recreated_and_its_drafts_open_in_the_next_vault(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
) {
    let home = Home::new();
    let (workspace, cx) = launch(first, &home.vault(), home.store());
    let editor = new_draft(&workspace, "work", "# Kept\nx", cx);
    fs::rename(home.vault(), home.path("moved")).expect("move vault");

    cx.dispatch_action(Save);
    cx.run_until_parked();
    editor.read_with(cx, |ed, _| {
        assert!(ed.note().text().is_draft());
        assert!(
            ed.note()
                .text()
                .status_message()
                .starts_with("Save failed:")
        );
    });
    assert!(!home.vault().exists());
    cx.cx.update(prepare_app_quit);
    assert!(!home.vault().exists());
    assert_eq!(home.kept_texts(), vec!["# Kept\nx"]);

    let (workspace, cx) = launch(second, &home.path("moved"), home.store());
    let editor = focused(&workspace, cx);
    assert_eq!(text_of(&editor, cx), "# Kept\nx");
    assert!(toast(&workspace, cx).contains("not found: vault."));
    editor.read_with(cx, |ed, _| {
        let note = ed.note();
        let text = note.text();
        assert_eq!(text.draft_target_dir(), Some(home.path("moved").as_path()));
        assert!(text.status_message().contains("from vault,"));
    });
    cx.dispatch_action(Save);
    cx.run_until_parked();
    assert!(home.path("moved/Kept.md").is_file());
    assert_eq!(home.kept_texts(), Vec::<String>::new());
}

#[gpui::test]
fn drafts_of_another_vault_wait_for_it_and_unreadable_records_are_kept(cx: &mut TestAppContext) {
    let home = Home::new();
    let other = home.path("other");
    fs::create_dir(&other).expect("mkdir other");
    let store = home.store();
    store
        .write(DraftRecord::new(&other, &other, "elsewhere".to_owned()))
        .expect("write record");
    let broken = store.dir().join("draft-broken.json");
    fs::write(&broken, "{ half a rec").expect("write broken");

    let (workspace, view_cx) = launch(cx, &home.vault(), home.store());
    assert_eq!(tab_count(&workspace, view_cx), 0);
    let message = toast(&workspace, view_cx);
    assert!(message.contains("waiting in: other."), "{message}");
    assert!(message.contains("could not be read"), "{message}");
    assert!(broken.is_file());
    view_cx.executor().advance_clock(Duration::from_secs(10));
    view_cx.run_until_parked();
    assert_eq!(toast(&workspace, view_cx), "");
    workspace.read_with(view_cx, |ws, _| {
        assert_eq!(
            ws.draft_notice(),
            Some("Some recovered drafts could not be read")
        );
    });

    let (second, view_cx) = launch(cx, &other, home.store());
    assert_eq!(tab_count(&second, view_cx), 1);
    let (third, view_cx) = launch(cx, &other, home.store());
    assert_eq!(tab_count(&third, view_cx), 0, "already open in a window");
}

#[gpui::test]
fn a_failing_recovery_write_is_logged(cx: &mut TestAppContext) {
    let home = Home::new();
    fs::write(home.path("support"), "a file in the way").expect("block support");
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    let editor = new_draft(&workspace, "work", "secret words", cx);
    home.block_work_folder();

    assert!(!cx.cx.update(prepare_app_quit));

    let log = fs::read_to_string(home.path("logs").join(DRAFT_RECOVERY_LOG_NAME)).expect("log");
    assert_eq!(log.lines().count(), 2);
    assert!(log.contains("the draft recovery folder cannot be used"));
    workspace.read_with(cx, |ws, _| {
        assert_eq!(
            ws.draft_notice(),
            Some("Draft recovery folder cannot be used")
        );
    });
    assert!(toast(&workspace, cx).contains("cannot be used"));
    assert!(log.contains("the latest text of an unsaved draft was lost at quit"));
    assert!(log.contains("draft-recovery"));
    assert!(!log.contains("secret words"));
    assert_eq!(text_of(&editor, cx), "secret words");
}

#[test]
fn records_with_clashing_names_are_all_kept_in_order() {
    let home = Home::new();
    let store = home.store();
    let texts: Vec<String> = (0..50).map(|n| format!("text {n:02}")).collect();
    for text in &texts {
        store
            .write(DraftRecord::new(&home.vault(), &home.vault(), text.clone()))
            .expect("write record");
    }
    let mut kept = home.kept_texts();
    kept.sort();
    assert_eq!(kept, texts);
}

#[gpui::test]
fn a_failed_save_from_the_close_sheet_keeps_the_draft_open(cx: &mut TestAppContext) {
    let home = Home::new();
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    let editor = new_draft(&workspace, "work", "# Kept\nx", cx);
    home.block_work_folder();

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        assert!(!ws.confirm_close_save(window, cx));
    });
    cx.run_until_parked();
    assert_eq!(tab_count(&workspace, cx), 1);
    assert_eq!(text_of(&editor, cx), "# Kept\nx");
    assert!(editor.read_with(cx, |ed, _| {
        ed.note()
            .text()
            .status_message()
            .starts_with("Save failed:")
    }));
    assert!(
        home.kept_texts().is_empty(),
        "only forced quits write records"
    );
}

#[gpui::test]
fn saving_from_the_close_sheet_updates_the_agenda(cx: &mut TestAppContext) {
    let home = Home::new();
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    workspace.update_in(cx, |ws, window, cx| ws.toggle_agenda(window, cx));
    cx.run_until_parked();
    new_draft(&workspace, "", "# Chores\n- [ ] sweep\n", cx);

    cx.dispatch_action(CloseActiveTab);
    cx.run_until_parked();
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.confirm_close_save(window, cx));
    });
    cx.run_until_parked();
    assert!(workspace.read_with(cx, |ws, _| {
        ws.agenda_state()
            .expect("agenda")
            .indexed_bytes(Path::new("Chores.md"))
            .is_some()
    }));
}

#[gpui::test]
fn write_and_quit_in_vim_saves_a_draft_closes_it_and_updates_the_agenda(cx: &mut TestAppContext) {
    let home = Home::new();
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    workspace.update_in(cx, |ws, window, cx| ws.toggle_agenda(window, cx));
    cx.run_until_parked();
    let editor = new_draft(&workspace, "", "# Chores\n- [ ] sweep\n", cx);
    editor.update(cx, |ed, cx| ed.set_vim_enabled(true, cx));

    cx.simulate_keystrokes("escape : w q enter");
    cx.run_until_parked();
    assert_eq!(tab_count(&workspace, cx), 0);
    assert!(home.vault().join("Chores.md").is_file());
    assert!(workspace.read_with(cx, |ws, _| {
        ws.agenda_state()
            .expect("agenda")
            .indexed_bytes(Path::new("Chores.md"))
            .is_some()
    }));
}

#[gpui::test]
fn undoing_a_folder_move_moves_the_target_of_a_draft_back(cx: &mut TestAppContext) {
    let home = Home::new();
    fs::create_dir(home.vault().join("archive")).expect("mkdir archive");
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    let editor = new_draft(&workspace, "work", "# Plan\n", cx);
    let target = |cx: &mut VisualTestContext| {
        editor.read_with(cx, |ed, _| {
            ed.note().text().draft_target_dir().map(Path::to_path_buf)
        })
    };
    workspace.update_in(cx, |ws, window, cx| {
        ws.move_entry_to_folder(
            Path::new("work"),
            true,
            false,
            Path::new("archive"),
            window,
            cx,
        )
        .expect("move folder");
    });
    assert_eq!(target(cx), Some(home.vault().join("archive/work")));
    workspace.update_in(cx, |ws, window, cx| {
        ws.undo_last_rename(window, cx).expect("undo move");
    });
    assert_eq!(target(cx), Some(home.vault().join("work")));
}

#[gpui::test]
fn ex_edit_in_a_draft_resolves_from_its_target_folder(cx: &mut TestAppContext) {
    let home = Home::new();
    fs::write(home.vault().join("work/x.md"), "in work").expect("seed");
    fs::write(home.vault().join("x.md"), "in root").expect("seed");
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    new_draft(&workspace, "work", "draft", cx);
    workspace.update_in(cx, |ws, window, cx| {
        assert!(ws.execute_ex_open_file("./x.md", false, window, cx));
    });
    cx.run_until_parked();
    let opened = focused(&workspace, cx);
    assert_eq!(text_of(&opened, cx), "in work");
}

fn full_until_the_reserve_is_gone(path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
    if path.with_file_name(RESERVE_FILE_NAME).exists() {
        return Err(SaveError::Io {
            path: path.to_path_buf(),
            source: Error::from(ErrorKind::StorageFull),
        });
    }
    disk_guard::save_new(path, bytes).map(drop)
}

#[gpui::test]
fn a_full_disk_gives_up_the_reserve_for_the_drafts(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
) {
    let home = Home::new();
    let store = home.store().with_writer(full_until_the_reserve_is_gone);
    let reserve = store.dir().join(RESERVE_FILE_NAME);
    let (workspace, cx) = launch(first, &home.vault(), store);
    let filled = fs::metadata(&reserve).expect("reserve");
    assert_eq!(filled.len(), RESERVE_BYTES);
    assert!(filled.blocks() * 512 >= RESERVE_BYTES, "not sparse");
    new_draft(&workspace, "work", "one", cx);
    new_draft(&workspace, "work", "two", cx);
    home.block_work_folder();

    cx.cx.update(prepare_app_quit);
    assert_eq!(home.kept_texts(), vec!["one", "two"]);
    assert!(!reserve.exists());
    assert!(!home.path("logs").exists());

    launch(second, &home.vault(), home.store());
    assert_eq!(
        fs::metadata(&reserve).expect("refilled").len(),
        RESERVE_BYTES
    );
}

#[test]
fn other_write_errors_keep_the_reserve() {
    let home = Home::new();
    let store = home.store().with_writer(|path, _| {
        Err(SaveError::Io {
            path: path.to_path_buf(),
            source: Error::from(ErrorKind::PermissionDenied),
        })
    });
    store.prepare().expect("prepare");
    let record = DraftRecord::new(&home.vault(), &home.vault(), "text".to_owned());
    assert!(store.write(record).is_err());
    assert!(store.dir().join(RESERVE_FILE_NAME).is_file());
}

#[gpui::test]
fn a_vault_reached_by_another_path_gets_its_drafts_back(cx: &mut TestAppContext) {
    let home = Home::new();
    let alias = home.path("alias");
    symlink(home.vault(), &alias).expect("symlink");
    home.store()
        .write(DraftRecord::new(
            &alias,
            &alias.join("work"),
            "via alias".to_owned(),
        ))
        .expect("write record");

    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    let editor = focused(&workspace, cx);
    editor.read_with(cx, |ed, _| {
        assert_eq!(
            ed.note().text().draft_target_dir(),
            Some(home.vault().join("work").as_path())
        );
    });
}

#[gpui::test]
fn a_recovered_draft_whose_record_vanished_is_written_again(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
) {
    let home = Home::new();
    let (workspace, cx) = launch(first, &home.vault(), home.store());
    new_draft(&workspace, "work", "keep me", cx);
    home.block_work_folder();
    cx.cx.update(prepare_app_quit);

    let (_workspace, cx) = launch(second, &home.vault(), home.store());
    for (path, _) in home.store().pending() {
        fs::remove_file(path).expect("remove record");
    }
    cx.cx.update(prepare_app_quit);
    assert_eq!(home.kept_texts(), vec!["keep me"]);
}

#[test]
fn records_are_private_and_a_record_of_another_version_is_not_read() {
    let home = Home::new();
    let store = home.store();
    fs::create_dir_all(store.dir()).expect("older folder");
    fs::set_permissions(store.dir(), fs::Permissions::from_mode(0o755)).expect("chmod");
    let stored = store
        .write(DraftRecord::new(
            &home.vault(),
            &home.vault(),
            "text".to_owned(),
        ))
        .expect("write record");
    let mode = |path: &Path| fs::metadata(path).expect("metadata").permissions().mode() & 0o777;
    assert_eq!(mode(store.dir()), 0o700);
    assert_eq!(mode(&stored.path), 0o600);

    let json = fs::read_to_string(&stored.path).expect("read record");
    assert!(json.contains("\"version\": 1"));
    fs::write(
        &stored.path,
        json.replace("\"version\": 1", "\"version\": 2"),
    )
    .expect("rewrite");
    assert_eq!(store.pending(), vec![(stored.path, None)]);
}

#[test]
#[ignore = "needs DRAFT_FULL_VOLUME, the mount point of an empty volume of a few megabytes"]
fn a_real_full_volume_keeps_the_record_and_the_log() {
    let volume = PathBuf::from(std::env::var_os("DRAFT_FULL_VOLUME").expect("DRAFT_FULL_VOLUME"));
    let store = DraftRecoveryStore::new(volume.join("draft-recovery"), Some(volume.join("logs")));
    store.prepare().expect("prepare");
    let mut filler = fs::File::create(volume.join("filler")).expect("filler");
    while filler.write_all(&[1; 512]).is_ok() {}
    drop(filler);
    let text = "x".repeat(600 * 1024);
    let record = DraftRecord::new(&volume, &volume, text.clone());
    let stored = store.write(record).expect("write on a full volume");
    assert_eq!(
        store.pending(),
        vec![(stored.path.clone(), Some(stored.record))]
    );
    let too_big = DraftRecord::new(&volume, &volume, "y".repeat(2 * 1024 * 1024));
    assert!(store.write(too_big).is_err());
    store.log_failure("too big");
    let log = fs::read_to_string(volume.join("logs").join(DRAFT_RECOVERY_LOG_NAME)).expect("log");
    assert!(log.contains("too big"));
}
