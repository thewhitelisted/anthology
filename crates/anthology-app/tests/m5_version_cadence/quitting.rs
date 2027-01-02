use std::fs;
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant};

use anthology_app::prepare_app_quit;
use gpui::{TestAppContext, VisualTestContext};

use crate::support::{FIRST, Open, Vault, open, versions_of};

fn type_without_saving(open: &Open, text: &str, cx: &mut VisualTestContext) {
    open.editor.update(cx, |editor, _| {
        let end = editor.note().text().text().len();
        editor.state().set_caret(end);
        editor.state().insert_text(text);
    });
}

#[gpui::test]
fn text_saved_by_the_quit_itself_gets_a_version(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    type_without_saving(&open, "last words", cx);
    assert!(TestAppContext::update(cx, prepare_app_quit));
    assert_eq!(vault.on_disk(), format!("{FIRST}last words"));
    assert_eq!(
        versions_of(&open.history(cx)),
        [format!("{FIRST}last words")]
    );
}

#[gpui::test]
fn every_window_is_saved_before_any_window_waits_for_its_history(cx: &mut TestAppContext) {
    let vaults = [Vault::new(), Vault::new()];
    let mut busy = Vec::new();
    for vault in &vaults {
        let (open, cx) = open(vault, cx);
        type_without_saving(&open, "last words", cx);
        busy.push(open.hold_history(Duration::from_secs(10), cx));
    }
    let notes = vaults.each_ref().map(Vault::note);
    let started = Instant::now();
    let watcher = thread::spawn(move || {
        let saved =
            |note: &Path| fs::read_to_string(note).is_ok_and(|text| text.ends_with("last words"));
        while !notes.iter().all(|note| saved(note)) {
            thread::sleep(Duration::from_millis(5));
            assert!(started.elapsed() < Duration::from_secs(9));
        }
        started.elapsed()
    });
    cx.update(prepare_app_quit);
    let took = started.elapsed();
    let saved_after = watcher.join().expect("every note is saved");
    busy.into_iter().for_each(crate::support::Busy::end);
    assert!(saved_after < Duration::from_secs(1), "{saved_after:?}");
    assert!(took < Duration::from_secs(3), "{took:?}");
}

#[gpui::test]
fn saving_in_the_close_dialog_gives_the_text_a_version(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    type_without_saving(&open, "mine", cx);
    open.workspace.update_in(cx, |ws, window, cx| {
        ws.request_close_tab(0, 0, window, cx);
        assert!(ws.confirm_close_save(window, cx));
    });
    open.save_version(cx);
    assert_eq!(versions_of(&open.history(cx)), [format!("{FIRST}mine")]);
}

#[gpui::test]
fn a_renamed_note_gets_a_version_under_its_new_name(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.workspace.update_in(cx, |ws, window, cx| {
        ws.rename_active_note("renamed", window, cx)
            .expect("rename");
    });
    open.save_version(cx);
    open.versions.read_with(cx, |versions, _| {
        let service = versions.service().expect("free");
        let rows = service.db().list_file_versions("renamed.md");
        assert_eq!(rows.expect("versions").len(), 1);
    });
}

#[gpui::test]
fn leaving_the_window_waits_for_the_five_minutes(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("one", cx);
    open.save_version(cx);
    open.type_text("two", cx);
    open.pass(Duration::from_secs(10), cx);
    cx.update(|window, _| window.activate_window());
    cx.run_until_parked();
    assert!(cx.update(|window, _| window.is_window_active()));
    cx.deactivate_window();
    assert!(!cx.update(|window, _| window.is_window_active()));
    assert_eq!(open.history(cx).len(), 1);
    open.pass(Duration::from_secs(300), cx);
    assert_eq!(open.history(cx).len(), 2);
}
