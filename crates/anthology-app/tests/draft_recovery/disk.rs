use std::fs;
use std::io::{Error, ErrorKind, Write};
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::sync::Barrier;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use anthology_app::draft_recovery::{
    DRAFT_RECOVERY_LOG_NAME, DraftRecord, DraftRecoveryStore, LOST_MARKER_FILE_NAME, RESERVE_BYTES,
    RESERVE_FILE_NAME, RecoveryProblem,
};
use anthology_app::prepare_app_quit;
use anthology_vault::disk_guard::{self, SaveError};
use gpui::{TestAppContext, px, size};

use super::{Home, focused, launch, new_draft, notices, tab_count, toast, type_into};

fn failure(path: &Path, kind: ErrorKind) -> Result<(), SaveError> {
    Err(SaveError::Io {
        path: path.to_path_buf(),
        source: Error::from(kind),
    })
}

fn write_new(path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
    disk_guard::save_new(path, bytes).map(drop)
}

fn full_until_the_reserve_is_gone(path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
    if path.with_file_name(RESERVE_FILE_NAME).exists() {
        return failure(path, ErrorKind::StorageFull);
    }
    write_new(path, bytes)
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
    home.store().prepare().expect("prepare");
    let store = home
        .store()
        .with_writer(|path, _| failure(path, ErrorKind::PermissionDenied));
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
fn a_reached_quota_gives_up_the_reserve_too() {
    let home = Home::new();
    let store = home.store().with_writer(|path, bytes| {
        if path.with_file_name(RESERVE_FILE_NAME).exists() {
            return failure(path, ErrorKind::QuotaExceeded);
        }
        write_new(path, bytes)
    });
    store.prepare().expect("prepare");
    let record = DraftRecord::new(&home.vault(), &home.vault(), "text".to_owned());
    store.write(record).expect("write record");
    assert_eq!(home.kept_texts(), vec!["text"]);
}

#[gpui::test]
fn a_disk_full_before_launch_is_reported_until_space_can_be_reserved(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
    third: &mut TestAppContext,
) {
    let home = Home::new();
    home.store()
        .write(DraftRecord::new(
            &home.vault(),
            &home.vault(),
            "kept before".to_owned(),
        ))
        .expect("write record");
    let disk_full = "Disk is full: unsaved drafts may be lost at quit";
    let store = home
        .store()
        .with_writer(|path, _| failure(path, ErrorKind::StorageFull));
    let (workspace, cx) = launch(first, &home.vault(), store);
    assert_eq!(tab_count(&workspace, cx), 1, "stored drafts still reopen");
    let message = toast(&workspace, cx);
    assert!(message.contains("The disk is full."), "{message}");
    assert!(
        message.ends_with("Recovered 1 unsaved draft from an earlier quit."),
        "{message}"
    );
    cx.executor().advance_clock(Duration::from_secs(10));
    cx.run_until_parked();
    assert_eq!(toast(&workspace, cx), "");
    assert_eq!(notices(&workspace, cx), vec![disk_full]);

    let store = home
        .store()
        .with_writer(|path, _| failure(path, ErrorKind::QuotaExceeded));
    let (workspace, cx) = launch(second, &home.vault(), store);
    assert_eq!(notices(&workspace, cx), vec![disk_full]);

    let (workspace, cx) = launch(third, &home.vault(), home.store());
    assert_eq!(notices(&workspace, cx), Vec::<String>::new());
    assert!(home.store().dir().join(RESERVE_FILE_NAME).is_file());
}

fn room_for_small_files_only(path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
    if bytes.len() > 4096 && !path.ends_with(RESERVE_FILE_NAME) {
        return failure(path, ErrorKind::StorageFull);
    }
    full_until_the_reserve_is_gone(path, bytes)
}

#[gpui::test]
fn a_draft_lost_at_a_forced_quit_is_reported_at_the_next_launch(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
    third: &mut TestAppContext,
) {
    let home = Home::new();
    let store = home.store().with_writer(room_for_small_files_only);
    let (workspace, cx) = launch(first, &home.vault(), store);
    assert_eq!(notices(&workspace, cx), Vec::<String>::new());
    let big = "x\n".repeat(4096);
    new_draft(&workspace, "work", &big, cx);
    new_draft(&workspace, "work", "small", cx);
    home.block_work_folder();
    cx.cx.update(prepare_app_quit);
    assert_eq!(home.kept_texts(), vec!["small"]);

    let (workspace, cx) = launch(second, &home.vault(), home.store());
    let message = toast(&workspace, cx);
    assert!(message.contains("draft text was lost"), "{message}");
    cx.executor().advance_clock(Duration::from_secs(10));
    cx.run_until_parked();
    assert_eq!(toast(&workspace, cx), "");
    assert_eq!(
        notices(&workspace, cx),
        vec!["Unsaved text was lost at an earlier quit"]
    );

    let (workspace, cx) = launch(third, &home.vault(), home.store());
    assert_eq!(notices(&workspace, cx), Vec::<String>::new());
}

#[gpui::test]
fn a_lost_draft_is_logged_when_even_the_marker_cannot_be_written(cx: &mut TestAppContext) {
    let home = Home::new();
    let store = home
        .store()
        .with_writer(|path, _| failure(path, ErrorKind::StorageFull));
    let (workspace, cx) = launch(cx, &home.vault(), store);
    new_draft(&workspace, "work", "gone", cx);
    home.block_work_folder();
    cx.cx.update(prepare_app_quit);
    assert!(!home.store().dir().join(LOST_MARKER_FILE_NAME).exists());
    let log = fs::read_to_string(home.path("logs").join(DRAFT_RECOVERY_LOG_NAME)).expect("log");
    assert!(log.contains("the latest text of an unsaved draft was lost at quit"));
}

static RESERVING: AtomicBool = AtomicBool::new(false);

fn room_for_one_reserve(path: &Path, bytes: &[u8]) -> Result<(), SaveError> {
    if RESERVING.swap(true, Ordering::SeqCst) {
        return failure(path, ErrorKind::StorageFull);
    }
    thread::sleep(Duration::from_millis(50));
    let result = write_new(path, bytes);
    RESERVING.store(false, Ordering::SeqCst);
    result
}

#[test]
fn copies_launched_together_do_not_report_a_full_disk() {
    let home = Home::new();
    let start = Barrier::new(4);
    let results: Vec<Result<(), RecoveryProblem>> = thread::scope(|scope| {
        let copies: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(|| {
                    let store = home.store().with_writer(room_for_one_reserve);
                    start.wait();
                    store.prepare()
                })
            })
            .collect();
        copies
            .into_iter()
            .map(|copy| copy.join().expect("join"))
            .collect()
    });
    assert_eq!(results, vec![Ok(()); 4]);
}

#[test]
fn a_linked_recovery_folder_is_used_without_changing_its_target() {
    let home = Home::new();
    let target = home.path("elsewhere");
    fs::create_dir(&target).expect("mkdir target");
    fs::set_permissions(&target, fs::Permissions::from_mode(0o755)).expect("chmod");
    fs::create_dir(home.path("support")).expect("mkdir support");
    symlink(&target, home.store().dir()).expect("symlink");
    home.store().prepare().expect("prepare");
    let mode = fs::metadata(&target)
        .expect("metadata")
        .permissions()
        .mode()
        & 0o777;
    assert_eq!(mode, 0o755);
    assert!(target.join(RESERVE_FILE_NAME).is_file());
}

#[gpui::test]
fn a_failed_permission_change_does_not_stop_recovery(cx: &mut TestAppContext) {
    let home = Home::new();
    let store = home
        .store()
        .with_mode_setter(|_, _| Err(Error::from(ErrorKind::PermissionDenied)));
    let record = DraftRecord::new(&home.vault(), &home.vault(), "text".to_owned());
    store.write(record).expect("write record");
    let (workspace, cx) = launch(cx, &home.vault(), store);
    assert_eq!(tab_count(&workspace, cx), 1);
    assert_eq!(notices(&workspace, cx), Vec::<String>::new());
}

#[gpui::test]
fn a_draft_kept_again_in_another_vault_still_belongs_to_its_first_folder(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
) {
    let home = Home::new();
    let gone = home.path("gone");
    let record = DraftRecord::new(&gone, &gone.join("work"), "old".to_owned());
    home.store().write(record).expect("write record");
    let (workspace, cx) = launch(first, &home.vault(), home.store());
    let editor = focused(&workspace, cx);
    type_into(&editor, "new ", cx);
    cx.cx.update(prepare_app_quit);
    assert_eq!(
        home.kept(),
        vec![DraftRecord::new(
            &gone,
            &gone.join("work"),
            "new old".to_owned()
        )]
    );

    fs::create_dir_all(gone.join("work")).expect("vault is back");
    let (workspace, cx) = launch(second, &gone, home.store());
    let editor = focused(&workspace, cx);
    editor.read_with(cx, |ed, _| {
        assert_eq!(
            ed.note().text().draft_target_dir(),
            Some(gone.join("work").as_path())
        );
    });
}

#[gpui::test]
fn a_long_draft_notice_does_not_hide_a_save_error(cx: &mut TestAppContext) {
    let home = Home::new();
    let other = home.path(&"long vault name ".repeat(15));
    fs::create_dir(&other).expect("mkdir other");
    home.store()
        .write(DraftRecord::new(&other, &other, "elsewhere".to_owned()))
        .expect("write record");
    let (workspace, cx) = launch(cx, &home.vault(), home.store());
    new_draft(&workspace, "work", "text", cx);
    workspace.update_in(cx, |_, _, cx| cx.notify());
    cx.simulate_resize(size(px(900.0), px(600.0)));
    cx.run_until_parked();
    focused(&workspace, cx).update(cx, |ed, cx| {
        ed.state().set_status_message("Save failed: no space left");
        cx.notify();
    });
    workspace.update_in(cx, |_, _, cx| cx.notify());
    cx.run_until_parked();
    let message = cx.debug_bounds("statusbar-message").expect("message");
    let notice = cx.debug_bounds("statusbar-draft-notice").expect("notice");
    assert!(message.left() >= px(0.0) && message.right() <= px(900.0));
    assert!(message.right() <= notice.left(), "the notice comes last");
    assert!(notice.size.width <= px(300.0));
}

fn lines(kilobytes: usize) -> String {
    format!("{}\n", "a".repeat(1023)).repeat(kilobytes)
}

#[gpui::test]
#[ignore = "needs DRAFT_FULL_VOLUME, the mount point of an empty volume of a few megabytes"]
fn a_real_full_volume_keeps_or_reports_every_draft(
    first: &mut TestAppContext,
    second: &mut TestAppContext,
    third: &mut TestAppContext,
) {
    let volume = PathBuf::from(std::env::var_os("DRAFT_FULL_VOLUME").expect("DRAFT_FULL_VOLUME"));
    let volume = fs::canonicalize(volume).expect("canonical volume");
    let vault = volume.join("vault");
    fs::create_dir(&vault).expect("mkdir vault");
    let store = DraftRecoveryStore::new(volume.join("draft-recovery"), Some(volume.join("logs")));
    let filler = volume.join("filler");
    let fill = || {
        let mut file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&filler)
            .expect("filler");
        while file.write_all(&[1; 512]).is_ok() {}
    };
    let texts = || -> Vec<usize> {
        store
            .pending()
            .into_iter()
            .map(|(_, record)| record.expect("readable record").text.len())
            .collect()
    };

    fill();
    let (workspace, cx) = launch(first, &vault, store.clone());
    assert_eq!(
        notices(&workspace, cx),
        vec!["Disk is full: unsaved drafts may be lost at quit"]
    );
    new_draft(&workspace, "", &lines(600), cx);
    cx.cx.update(prepare_app_quit);
    assert_eq!(texts(), Vec::<usize>::new());
    assert!(store.dir().join(LOST_MARKER_FILE_NAME).is_file());

    fs::remove_file(&filler).expect("free the volume");
    let (workspace, cx) = launch(second, &vault, store.clone());
    assert_eq!(
        notices(&workspace, cx),
        vec!["Unsaved text was lost at an earlier quit"]
    );
    fill();
    new_draft(&workspace, "", &lines(2048), cx);
    new_draft(&workspace, "", &lines(600), cx);
    fs::remove_dir(&vault).expect("block saving");
    cx.cx.update(prepare_app_quit);
    assert_eq!(texts(), vec![600 * 1024]);
    let log = fs::read_to_string(volume.join("logs").join(DRAFT_RECOVERY_LOG_NAME)).expect("log");
    assert!(log.contains("lost at quit"));

    fs::create_dir(&vault).expect("vault is back");
    fill();
    let (workspace, cx) = launch(third, &vault, store.clone());
    assert_eq!(tab_count(&workspace, cx), 1);
    assert_eq!(
        notices(&workspace, cx),
        vec![
            "Unsaved text was lost at an earlier quit",
            "Disk is full: unsaved drafts may be lost at quit"
        ]
    );
}
