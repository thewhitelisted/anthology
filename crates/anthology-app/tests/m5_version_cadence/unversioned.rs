use std::fs;
use std::path::Path;
use std::process::Command;

use anthology_app::draft_recovery::DraftRecoveryStore;
use anthology_app::{Replacement, VaultPaths};
use gpui::{TestAppContext, VisualTestContext};

use crate::support::{FIRST, Open, Shown, Vault, open, open_note_with, open_window_with};

const THEIRS: &str = "theirs\n";
const NOT_TEXT: &[u8] = b"theirs \xff\xfe\n";

fn ignore_the_note(vault: &Vault) {
    let made = Command::new("git")
        .args(["init", "--quiet"])
        .current_dir(vault.dir.path())
        .status()
        .expect("run git");
    assert!(made.success());
    fs::write(vault.dir.path().join(".gitignore"), "note.md\n").expect("ignore");
}

fn expect_unversioned_notice(shown: &Shown, cx: &mut VisualTestContext) {
    let toast = shown.toast(cx);
    assert!(toast.contains("no version was kept"), "{toast}");
    assert!(toast.contains("Undo"), "{toast}");
}

fn expect_notice_and_undo(open: &Open, mine: &str, cx: &mut VisualTestContext) {
    expect_unversioned_notice(open, cx);
    assert!(open.history(cx).is_empty());
    assert!(!open.is_held(cx));
    open.undo(cx);
    assert_eq!(open.text(cx), mine);
}

#[gpui::test]
fn taking_theirs_on_an_ignored_note_says_that_no_version_was_kept(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.type_at_start("mine ", cx);
    open.external_change(&vault, "theirs\n", cx);
    open.ask(Replacement::TakeTheirs, cx);
    cx.run_until_parked();
    assert_eq!(open.text(cx), "theirs\n");
    expect_notice_and_undo(&open, &format!("mine {FIRST}"), cx);
}

#[gpui::test]
fn reloading_an_ignored_note_says_that_no_version_was_kept(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.type_text("unsaved", cx);
    open.run("file.reload", cx);
    assert_eq!(open.text(cx), FIRST);
    expect_notice_and_undo(&open, &format!("{FIRST}unsaved"), cx);
}

#[gpui::test]
fn following_the_disk_on_an_ignored_note_says_that_no_version_was_kept(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.external_change(&vault, "theirs\n", cx);
    cx.run_until_parked();
    assert_eq!(open.text(cx), "theirs\n");
    expect_notice_and_undo(&open, FIRST, cx);
}

fn expect_my_text_kept(shown: &Shown, mine: &str, cx: &mut VisualTestContext) {
    cx.run_until_parked();
    assert_eq!(shown.text(cx), mine);
    let toast = shown.toast(cx);
    assert!(toast.contains("not text"), "{toast}");
    assert!(toast.ends_with("your text was kept"), "{toast}");
    assert!(!shown.is_held(cx));
}

#[gpui::test]
fn an_ignored_note_keeps_my_text_when_theirs_is_not_text(cx: &mut TestAppContext) {
    for replacement in [Replacement::TakeTheirs, Replacement::Reload] {
        let vault = Vault::new();
        ignore_the_note(&vault);
        let (open, cx) = open(&vault, cx);
        open.type_at_start("mine ", cx);
        open.external_change(&vault, NOT_TEXT, cx);
        open.ask(replacement, cx);
        expect_my_text_kept(&open, &format!("mine {FIRST}"), cx);
        assert!(open.has_conflict(cx), "{replacement:?}");
        assert_eq!(fs::read(vault.note()).expect("note"), NOT_TEXT);
    }
}

#[gpui::test]
fn an_ignored_note_keeps_my_saved_text_when_the_disk_stops_being_text(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.external_change(&vault, NOT_TEXT, cx);
    expect_my_text_kept(&open, FIRST, cx);
    assert!(open.has_conflict(cx));
}

#[gpui::test]
fn an_outside_change_missed_during_a_refused_reload_is_shown(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.ask(Replacement::Reload, cx);
    open.external_change(&vault, NOT_TEXT, cx);
    assert!(!open.has_conflict(cx));
    expect_my_text_kept(&open, FIRST, cx);
    assert!(open.has_conflict(cx));
}

#[gpui::test]
fn undo_still_brings_my_text_back_when_a_second_change_is_not_text(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.external_change(&vault, THEIRS, cx);
    cx.run_until_parked();
    open.external_change(&vault, NOT_TEXT, cx);
    expect_my_text_kept(&open, THEIRS, cx);
    open.undo(cx);
    assert_eq!(open.text(cx), FIRST);
}

#[gpui::test]
fn reloading_an_unchanged_ignored_note_says_nothing(cx: &mut TestAppContext) {
    let vault = Vault::new();
    ignore_the_note(&vault);
    let (open, cx) = open(&vault, cx);
    open.run("file.reload", cx);
    assert_eq!(open.toast(cx), "");
}

#[gpui::test]
fn a_versioned_note_follows_a_disk_that_is_not_text(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_at_start("mine ", cx);
    open.external_change(&vault, NOT_TEXT, cx);
    open.ask(Replacement::TakeTheirs, cx);
    cx.run_until_parked();
    assert!(!open.has_conflict(cx));
    open.editor
        .update(cx, |editor, _| assert!(editor.state().content().is_none()));
    assert_eq!(open.history(cx)[0].0, format!("mine {FIRST}"));
}

fn open_without_versions<'a>(
    vault: &Vault,
    cx: &'a mut TestAppContext,
) -> (Shown, &'a mut VisualTestContext) {
    let cache = vault.repo.path().to_path_buf();
    let db_path = cache.join("index.db");
    fs::create_dir(&db_path).expect("block the index");
    let paths = VaultPaths {
        session_path: cache.join("session.json"),
        external_repo_dir: vault.repo(),
        db_path,
        stat_cache_path: cache.join("stat.json"),
    };
    let (workspace, cx) = open_window_with(vault, cx, |view, window, cx| {
        view.open_vault_state(paths, false, window, cx);
        assert!(view.vault_versions().is_none());
        Ok(())
    });
    (Shown::of(workspace, cx), cx)
}

#[gpui::test]
fn opening_a_vault_says_once_that_versions_could_not_be_opened(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (shown, cx) = open_without_versions(&vault, cx);
    assert!(shown.toast(cx).starts_with("Versions could not be opened"));
    cx.background_executor
        .advance_clock(std::time::Duration::from_secs(60));
    cx.run_until_parked();
    shown.type_text("more", cx);
    assert_eq!(shown.toast(cx), "");
}

#[gpui::test]
fn a_message_about_drafts_does_not_hide_that_versions_are_missing(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (shown, cx) = open_without_versions(&vault, cx);
    let blocked = vault.repo.path().join("blocked");
    fs::write(&blocked, "a file, not a folder").expect("block drafts");
    let store = DraftRecoveryStore::new(blocked.join("drafts"), None);
    shown.workspace.update_in(cx, |ws, window, cx| {
        ws.enable_draft_recovery(store, window, cx)
    });
    let toast = shown.toast(cx);
    assert!(toast.starts_with("Versions could not be opened"), "{toast}");
    assert!(toast.contains("draft recovery folder"), "{toast}");
}

#[gpui::test]
fn without_versions_replaced_text_is_announced_and_undo_brings_it_back(cx: &mut TestAppContext) {
    for replacement in [Replacement::TakeTheirs, Replacement::Reload] {
        let vault = Vault::new();
        let (shown, cx) = open_without_versions(&vault, cx);
        shown.type_at_start("mine ", cx);
        shown.external_change(&vault, THEIRS, cx);
        shown.ask(replacement, cx);
        cx.run_until_parked();
        assert_eq!(shown.text(cx), THEIRS);
        expect_unversioned_notice(&shown, cx);
        shown.undo(cx);
        assert_eq!(shown.text(cx), format!("mine {FIRST}"));
    }
}

#[gpui::test]
fn without_versions_my_text_is_kept_when_theirs_is_not_text(cx: &mut TestAppContext) {
    for replacement in [Replacement::TakeTheirs, Replacement::Reload] {
        let vault = Vault::new();
        let (shown, cx) = open_without_versions(&vault, cx);
        shown.type_at_start("mine ", cx);
        shown.external_change(&vault, NOT_TEXT, cx);
        shown.ask(replacement, cx);
        expect_my_text_kept(&shown, &format!("mine {FIRST}"), cx);
        assert!(shown.has_conflict(cx), "{replacement:?}");
    }
}

#[gpui::test]
fn without_versions_an_outside_change_follows_the_same_rules(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (shown, cx) = open_without_versions(&vault, cx);
    shown.external_change(&vault, THEIRS, cx);
    cx.run_until_parked();
    assert_eq!(shown.text(cx), THEIRS);
    expect_unversioned_notice(&shown, cx);
    shown.external_change(&vault, NOT_TEXT, cx);
    expect_my_text_kept(&shown, THEIRS, cx);
    assert!(shown.has_conflict(cx));
}

fn open_outside_the_vault<'a>(
    vault: &Vault,
    note: &Path,
    cx: &'a mut TestAppContext,
) -> (Shown, &'a mut VisualTestContext) {
    fs::write(note, FIRST).expect("outside note");
    let repo = vault.repo();
    let (workspace, cx) = open_note_with(vault, note, cx, |view, window, cx| {
        view.init_snapshots_in_memory(&repo, window, cx)
    });
    (Shown::of(workspace, cx), cx)
}

#[gpui::test]
fn a_note_outside_the_vault_says_that_no_version_was_kept(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let note = vault.repo.path().join("outside.md");
    let (shown, cx) = open_outside_the_vault(&vault, &note, cx);
    shown.type_at_start("mine ", cx);
    fs::write(&note, THEIRS).expect("write outside");
    shown.ask(Replacement::Reload, cx);
    cx.run_until_parked();
    assert_eq!(shown.text(cx), THEIRS);
    expect_unversioned_notice(&shown, cx);
    shown.undo(cx);
    assert_eq!(shown.text(cx), format!("mine {FIRST}"));
}

#[gpui::test]
fn a_note_outside_the_vault_keeps_my_text_when_theirs_is_not_text(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let note = vault.repo.path().join("outside.md");
    let (shown, cx) = open_outside_the_vault(&vault, &note, cx);
    shown.type_at_start("mine ", cx);
    fs::write(&note, NOT_TEXT).expect("write outside");
    shown.ask(Replacement::Reload, cx);
    expect_my_text_kept(&shown, &format!("mine {FIRST}"), cx);
}
