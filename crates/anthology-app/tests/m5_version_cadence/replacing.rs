use std::fs;
use std::time::Duration;

use anthology_app::Replacement;
use gpui::TestAppContext;

use crate::support::{FIRST, Vault, open, versions_of};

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
fn an_outside_change_missed_during_a_failed_reload_is_followed(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.ask(Replacement::Reload, cx);
    open.forget_the_attempt(cx);
    open.external_change(&vault, "theirs\n", cx);
    cx.run_until_parked();
    assert_eq!(open.text(cx), FIRST);
    open.pass(Duration::from_secs(21), cx);
    assert!(!open.is_held(cx));
    assert_eq!(open.text(cx), "theirs\n");
    assert_eq!(open.toast(cx), "");
    assert_eq!(versions_of(&open.history(cx)), [FIRST]);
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
