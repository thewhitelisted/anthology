use std::time::{Duration, Instant};

use anthology_app::allows_quit;
use gpui::{TestAppContext, VisualTestContext};

use crate::support::{FIRST, Vault, open};

const STUCK: Duration = Duration::from_secs(8);

#[gpui::test]
fn quitting_with_the_panel_open_does_not_wait_for_a_stuck_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.open_panel(cx);
    open.type_text("last words", cx);
    open.run("file.save", cx);
    let busy = open.hold_history(STUCK, cx);
    let started = Instant::now();
    assert!(TestAppContext::update(cx, allows_quit));
    let took = started.elapsed();
    busy.end();
    assert!(took < Duration::from_secs(4), "{took:?}");
}

#[gpui::test]
fn a_restore_with_the_panel_open_does_not_wait_for_a_stuck_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    open.type_text("second", cx);
    open.open_panel(cx);
    open.versions.update(cx, |versions, _| {
        versions.set_attempt_timeout(Duration::from_millis(30));
    });
    assert!(open.preview_oldest(cx));
    let busy = open.hold_history(STUCK, cx);
    let started = Instant::now();
    assert!(open.restore_previewed(cx));
    assert!(open.is_held(cx));
    cx.run_until_parked();
    let took = started.elapsed();
    assert!(!open.is_held(cx));
    assert!(open.toast(cx).ends_with("nothing was restored"));
    assert_eq!(open.text(cx), format!("{FIRST}second"));
    busy.end();
    assert!(took < Duration::from_secs(2), "{took:?}");
    open.pass(Duration::from_secs(1), cx);
    assert_eq!(open.listed(cx), 1);
}

#[gpui::test]
fn a_preview_does_not_wait_for_a_stuck_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("one", cx);
    open.save_version(cx);
    open.open_panel(cx);
    let busy = open.hold_history(STUCK, cx);
    let started = Instant::now();
    assert!(!open.preview_oldest(cx));
    let took = started.elapsed();
    busy.end();
    assert!(took < Duration::from_secs(2), "{took:?}");
    assert!(open.toast(cx).contains("busy"));
    assert!(open.preview_oldest(cx));
}

#[gpui::test]
fn the_panel_says_that_it_is_indexing_only_while_it_waits(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("one", cx);
    open.save_version(cx);
    let indexing = |cx: &mut VisualTestContext| {
        open.workspace
            .read_with(cx, |ws, _| ws.versions_panel().is_indexing())
    };
    let busy = open.hold_history(STUCK, cx);
    open.open_panel(cx);
    assert!(!indexing(cx));
    open.pass(Duration::from_millis(250), cx);
    assert!(indexing(cx));
    busy.end();
    open.pass(Duration::from_millis(100), cx);
    assert!(!indexing(cx));
    assert_eq!(open.listed(cx), 1);
}
