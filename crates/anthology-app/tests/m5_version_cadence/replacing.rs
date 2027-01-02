use std::fs;
use std::process::Command;
use std::time::Duration;

use anthology_app::Replacement;
use gpui::{TestAppContext, VisualTestContext};

use crate::support::{FIRST, Open, Vault, open, versions_of};

fn ignore_the_note(vault: &Vault) {
    let made = Command::new("git")
        .args(["init", "--quiet"])
        .current_dir(vault.dir.path())
        .status()
        .expect("run git");
    assert!(made.success());
    fs::write(vault.dir.path().join(".gitignore"), "note.md\n").expect("ignore");
}

fn expect_notice_and_undo(open: &Open, mine: &str, cx: &mut VisualTestContext) {
    let toast = open.toast(cx);
    assert!(toast.contains("no version was kept"), "{toast}");
    assert!(toast.contains("Undo"), "{toast}");
    assert!(open.history(cx).is_empty());
    assert!(!open.is_held(cx));
    open.editor
        .update(cx, |editor, _| assert!(editor.state().undo()));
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

#[gpui::test]
fn taking_theirs_is_not_lost_while_an_outside_change_waits(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.external_change(&vault, "first theirs\n", cx);
    open.type_at_start("mine ", cx);
    open.external_change(&vault, "second theirs\n", cx);
    open.editor
        .update(cx, |editor, _| assert!(editor.state().conflict().is_some()));
    open.ask(Replacement::TakeTheirs, cx);
    cx.run_until_parked();
    assert_eq!(open.text(cx), "second theirs\n");
    let mine = format!("mine {FIRST}");
    assert!(versions_of(&open.history(cx)).contains(&mine.as_str()));
}

#[gpui::test]
fn text_typed_and_saved_while_an_outside_change_waits_is_recorded_first(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.external_change(&vault, "first theirs\n", cx);
    fs::write(vault.note(), FIRST).expect("put back");
    open.type_at_start("mine ", cx);
    open.editor
        .update(cx, |editor, _| editor.state().save().expect("save"));
    fs::write(vault.note(), "second theirs\n").expect("write outside");
    cx.run_until_parked();
    assert_eq!(open.text(cx), "second theirs\n");
    let mine = format!("mine {FIRST}");
    assert!(versions_of(&open.history(cx)).contains(&mine.as_str()));
}

#[gpui::test]
fn typing_is_blocked_while_my_text_is_recorded_before_it_is_replaced(cx: &mut TestAppContext) {
    for replacement in [Replacement::TakeTheirs, Replacement::Reload] {
        let vault = Vault::new();
        let (open, cx) = open(&vault, cx);
        open.type_at_start("mine ", cx);
        if replacement == Replacement::TakeTheirs {
            open.external_change(&vault, "theirs\n", cx);
        }
        open.ask(replacement, cx);
        assert!(open.is_held(cx), "{replacement:?}");
        open.type_at_start("lost? ", cx);
        assert_eq!(open.text(cx), format!("mine {FIRST}"));
        cx.run_until_parked();
        assert!(!open.is_held(cx), "{replacement:?}");
        assert_eq!(open.text(cx), vault.on_disk());
    }
}

#[gpui::test]
fn typing_is_released_when_no_answer_ever_comes(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    open.type_text("second", cx);

    assert!(open.preview_oldest_and_restore(cx));
    open.forget_the_attempt(cx);
    cx.run_until_parked();
    assert!(open.is_held(cx));
    open.pass(Duration::from_secs(21), cx);
    assert!(!open.is_held(cx));
    assert!(open.toast(cx).ends_with("nothing was restored"));

    open.ask(Replacement::Reload, cx);
    open.forget_the_attempt(cx);
    cx.run_until_parked();
    assert!(open.is_held(cx));
    open.pass(Duration::from_secs(21), cx);
    assert!(!open.is_held(cx));
    assert!(open.toast(cx).ends_with("your text was kept"));
    assert_eq!(open.text(cx), format!("{FIRST}second"));
}
