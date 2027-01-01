use std::cell::Cell;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::vault_versions::VaultVersions;
use anthology_app::{
    EditorState, EditorView, Replacement, WorkspaceView, allows_quit, bind_editor_keys, bind_quit,
    bind_workspace_keys,
};
use anthology_git::{Cause, SNAPSHOT_INTERVAL_MS};
use anthology_vault::watcher::{Item, Kind, WatchBatch, WatchEvent};
use anthology_vim::CommandName;
use gpui::{Entity, TestAppContext, VisualTestContext};

const START_MS: u64 = 4_000_000_000_000;
const FIRST: &str = "# Note\n\nfirst\n";

struct Vault {
    dir: tempfile::TempDir,
    repo: tempfile::TempDir,
}

impl Vault {
    fn new() -> Self {
        let dir = tempfile::tempdir().expect("vault");
        fs::write(dir.path().join("note.md"), FIRST).expect("note");
        fs::write(dir.path().join("other.md"), "other\n").expect("other");
        let repo = tempfile::tempdir().expect("repo");
        Self { dir, repo }
    }

    fn note(&self) -> PathBuf {
        self.dir.path().join("note.md")
    }

    fn repo(&self) -> PathBuf {
        self.repo.path().join("repo.git")
    }

    fn on_disk(&self) -> String {
        fs::read_to_string(self.note()).expect("read note")
    }
}

struct Open {
    workspace: Entity<WorkspaceView>,
    versions: Entity<VaultVersions>,
    editor: Entity<EditorView>,
    clock: Rc<Cell<u64>>,
}

fn open_window<'a>(
    vault: &Vault,
    cx: &'a mut TestAppContext,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let source = DiskVault::open(vault.dir.path()).expect("open vault");
    let state = EditorState::open_file(&vault.note()).expect("open note");
    let repo = vault.repo();
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let source = Some(Box::new(source) as Box<dyn VaultSource>);
        let mut view = WorkspaceView::new(source, Some(state), None, window, cx);
        view.init_snapshots_in_memory(&repo, window, cx)
            .expect("versions open");
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

fn open<'a>(vault: &Vault, cx: &'a mut TestAppContext) -> (Open, &'a mut VisualTestContext) {
    let (workspace, cx) = open_window(vault, cx);
    let (versions, editor) = workspace.read_with(cx, |ws, _| {
        (
            ws.vault_versions().expect("versions").clone(),
            ws.focused_editor().expect("editor").clone(),
        )
    });
    let clock = Rc::new(Cell::new(START_MS));
    let now = Rc::clone(&clock);
    versions.update(cx, |versions, _| {
        versions.restart_with_clock(Rc::new(move || now.get()));
    });
    let open = Open {
        workspace,
        versions,
        editor,
        clock,
    };
    (open, cx)
}

impl Open {
    fn pass(&self, time: Duration, cx: &mut VisualTestContext) {
        self.clock
            .set(self.clock.get() + u64::try_from(time.as_millis()).expect("short"));
        cx.background_executor.advance_clock(time);
        cx.run_until_parked();
    }

    fn type_text(&self, text: &str, cx: &mut VisualTestContext) {
        self.editor.update(cx, |editor, cx| {
            let end = editor.note().text().text().len();
            editor.state().set_caret(end);
            editor.state().insert_text(text);
            cx.notify();
        });
        cx.run_until_parked();
    }

    fn run(&self, command: &str, cx: &mut VisualTestContext) {
        let name = CommandName::new(command).expect("command");
        self.editor
            .update(cx, |editor, cx| editor.execute_command(&name, cx));
        cx.run_until_parked();
    }

    fn save_version(&self, cx: &mut VisualTestContext) {
        self.workspace
            .update_in(cx, |ws, window, cx| ws.save_version(window, cx));
        cx.run_until_parked();
    }

    fn text(&self, cx: &mut VisualTestContext) -> String {
        self.editor
            .read_with(cx, |editor, _| editor.note().text().text())
    }

    fn history(&self, cx: &mut VisualTestContext) -> Vec<(String, bool)> {
        self.versions.read_with(cx, |versions, _| {
            let service = versions.service();
            let rows = service
                .db()
                .list_file_versions("note.md")
                .expect("list versions");
            rows.iter()
                .map(|row| {
                    let text = service.read_version_utf8(&row.blob_oid).expect("blob");
                    (text, row.restore_point)
                })
                .collect()
        })
    }

    fn preview_oldest_and_restore(&self, cx: &mut VisualTestContext) -> bool {
        self.workspace.update_in(cx, |ws, window, cx| {
            ws.refresh_versions_panel(cx);
            let oldest = ws.versions_panel().snapshots().last().cloned();
            assert!(ws.open_version_preview(oldest.expect("a version"), window, cx));
            ws.restore_previewed_version(window, cx)
        })
    }

    fn toast(&self, cx: &mut VisualTestContext) -> String {
        self.workspace.read_with(cx, |ws, _| {
            ws.toast_message().unwrap_or_default().to_owned()
        })
    }

    fn external_change(&self, vault: &Vault, text: &str, cx: &mut VisualTestContext) {
        fs::write(vault.note(), text).expect("write outside");
        self.workspace.update(cx, |ws, cx| {
            ws.handle_watch_batch(
                WatchBatch {
                    events: vec![WatchEvent::Changed {
                        now: Item::new(Path::new("note.md"), Kind::File),
                    }],
                    ..WatchBatch::default()
                },
                cx,
            );
        });
    }
}

fn versions_of(history: &[(String, bool)]) -> Vec<&str> {
    history.iter().map(|(text, _)| text.as_str()).collect()
}

#[gpui::test]
fn non_stop_saves_give_one_version_per_five_minutes(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.save_version(cx);
    for _ in 0..(20 * 60 / 10) {
        open.type_text("x", cx);
        open.pass(Duration::from_secs(10), cx);
    }
    let typed = vault.on_disk();
    assert!(typed.ends_with(&"x".repeat(120)));
    assert!(
        (3..=4).contains(&open.history(cx).len()),
        "{}",
        open.history(cx).len()
    );
}

#[gpui::test]
fn saves_shorter_than_five_minutes_apart_wait_and_then_give_one_version(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("one", cx);
    open.pass(Duration::from_secs(1), cx);
    open.save_version(cx);
    assert_eq!(open.history(cx).len(), 1);
    open.type_text(" two", cx);
    open.pass(Duration::from_secs(60), cx);
    open.type_text(" three", cx);
    open.pass(Duration::from_secs(60), cx);
    assert_eq!(open.history(cx).len(), 1);
    assert!(
        open.versions
            .read_with(cx, |versions, _| versions.is_dirty())
    );
    for _ in 0..8 {
        open.pass(Duration::from_secs(30), cx);
    }
    assert_eq!(
        versions_of(&open.history(cx)),
        ["# Note\n\nfirst\none two three", "# Note\n\nfirst\none"]
    );
}

#[gpui::test]
fn text_saved_during_a_snapshot_goes_into_the_next_version(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions.update(cx, |versions, cx| {
        versions.edit("note.md", cx);
        versions.save_now(cx);
        assert!(versions.is_recording());
        versions.edit("other.md", cx);
    });
    cx.run_until_parked();
    assert!(
        open.versions
            .read_with(cx, |versions, _| versions.is_dirty())
    );
    open.save_version(cx);
    assert!(
        !open
            .versions
            .read_with(cx, |versions, _| versions.is_dirty())
    );
    open.versions.read_with(cx, |versions, _| {
        let others = versions.service().db().list_file_versions("other.md");
        assert_eq!(others.expect("versions").len(), 1);
    });
}

#[gpui::test]
fn closing_during_a_snapshot_still_records_what_came_after_it(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions.update(cx, |versions, cx| {
        versions.edit("note.md", cx);
        versions.save_now(cx);
        assert!(versions.is_recording());
        versions.edit("other.md", cx);
        let deadline = Instant::now() + Duration::from_secs(20);
        assert!(versions.finish_before(Cause::WindowClose, deadline, cx));
        assert!(!versions.is_recording());
        assert_eq!(
            versions
                .service()
                .db()
                .count_file_versions()
                .expect("count"),
            2
        );
    });
}

#[gpui::test]
fn quitting_records_text_saved_a_moment_ago(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.save_version(cx);
    open.type_text("last words", cx);
    open.run("file.save", cx);
    assert_eq!(open.history(cx).len(), 0);
    assert!(TestAppContext::update(cx, allows_quit));
    assert_eq!(
        versions_of(&open.history(cx)),
        ["# Note\n\nfirst\nlast words"]
    );
}

#[gpui::test]
fn closing_the_window_records_text_saved_a_moment_ago(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("last words", cx);
    open.run("file.save", cx);
    assert!(cx.simulate_close());
    assert_eq!(
        versions_of(&open.history(cx)),
        ["# Note\n\nfirst\nlast words"]
    );
}

#[gpui::test]
fn quitting_does_not_wait_for_a_stuck_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("last words", cx);
    open.run("file.save", cx);
    let service = open
        .versions
        .read_with(cx, |versions, _| versions.shared_service());
    let stuck = service.lock().expect("free");
    let started = Instant::now();
    assert!(TestAppContext::update(cx, allows_quit));
    assert!(started.elapsed() < Duration::from_secs(4));
    drop(stuck);
    assert!(vault.on_disk().ends_with("last words"));
    assert!(
        open.versions
            .read_with(cx, |versions, _| versions.is_dirty())
    );
}

#[gpui::test]
fn a_failed_snapshot_is_reported_and_keeps_the_note_dirty(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions.update(cx, |versions, _| {
        versions.set_attempt_timeout(Duration::from_millis(30));
    });
    let service = open
        .versions
        .read_with(cx, |versions, _| versions.shared_service());
    let stuck = service.lock().expect("free");
    open.type_text("kept", cx);
    open.save_version(cx);
    assert_eq!(open.toast(cx), "The version could not be saved");
    assert!(
        open.versions
            .read_with(cx, |versions, _| versions.is_dirty())
    );
    drop(stuck);
    open.save_version(cx);
    assert_eq!(open.toast(cx), "Version saved");
    assert_eq!(versions_of(&open.history(cx)), ["# Note\n\nfirst\nkept"]);
    open.save_version(cx);
    assert_eq!(open.toast(cx), "No changes since the last version");
}

#[gpui::test]
fn restoring_on_a_clean_vault_marks_a_version_of_the_current_text_first(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    open.type_text("second", cx);
    open.save_version(cx);
    assert!(
        !open
            .versions
            .read_with(cx, |versions, _| versions.is_dirty())
    );
    assert!(open.preview_oldest_and_restore(cx));
    cx.run_until_parked();
    assert_eq!(open.text(cx), FIRST);
    let second = "# Note\n\nfirst\nsecond".to_owned();
    assert_eq!(
        open.history(cx),
        [
            (second.clone(), true),
            (second, false),
            (FIRST.to_owned(), false)
        ]
    );
}

#[gpui::test]
fn typing_is_blocked_while_a_restore_records_and_works_afterwards(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    assert!(open.preview_oldest_and_restore(cx));
    open.editor.update(cx, |editor, _| {
        assert!(editor.state().is_read_only());
        editor.state().insert_text("lost?");
    });
    assert_eq!(open.text(cx), FIRST);
    cx.run_until_parked();
    open.type_text("typed", cx);
    assert_eq!(open.text(cx), format!("{FIRST}typed"));
}

#[gpui::test]
fn a_restore_stops_when_the_current_text_cannot_be_recorded(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    open.type_text("second", cx);
    open.versions.update(cx, |versions, _| {
        versions.set_attempt_timeout(Duration::from_millis(30));
    });
    assert!(open.preview_oldest_and_restore(cx));
    let service = open
        .versions
        .read_with(cx, |versions, _| versions.shared_service());
    let stuck = service.lock().expect("free");
    cx.run_until_parked();
    drop(stuck);
    assert_eq!(open.text(cx), "# Note\n\nfirst\nsecond");
    assert!(open.toast(cx).ends_with("nothing was restored"));
    open.type_text("!", cx);
    assert_eq!(open.text(cx), "# Note\n\nfirst\nsecond!");
}

#[gpui::test]
fn a_restore_gives_way_when_the_file_changed_meanwhile(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    open.type_text("second", cx);
    assert!(open.preview_oldest_and_restore(cx));
    open.external_change(&vault, "from outside\n", cx);
    cx.run_until_parked();
    assert_eq!(open.text(cx), "from outside\n");
    assert!(open.toast(cx).ends_with("nothing was restored"));
    assert!(versions_of(&open.history(cx)).contains(&"# Note\n\nfirst\nsecond"));
}

#[gpui::test]
fn a_restore_records_again_when_the_text_changed_meanwhile(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions
        .update(cx, |versions, cx| versions.edit("note.md", cx));
    open.save_version(cx);
    assert!(open.preview_oldest_and_restore(cx));
    open.editor.update(cx, |editor, cx| {
        editor.release_typing(cx);
        let end = editor.note().text().text().len();
        editor.state().set_caret(end);
        editor.state().insert_text("late");
    });
    cx.run_until_parked();
    assert_eq!(open.text(cx), FIRST);
    assert_eq!(
        open.history(cx),
        [
            ("# Note\n\nfirst\nlate".to_owned(), true),
            (FIRST.to_owned(), true),
            (FIRST.to_owned(), false)
        ]
    );
}

#[gpui::test]
fn taking_theirs_first_records_my_text(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.editor.update(cx, |editor, _| {
        editor.state().set_caret(0);
        editor.state().insert_text("mine ");
    });
    open.external_change(&vault, "theirs\n", cx);
    open.editor.update(cx, |editor, cx| {
        assert!(editor.state().conflict().is_some());
        editor.ask_to_replace(Replacement::TakeTheirs, cx);
    });
    cx.run_until_parked();
    assert_eq!(open.text(cx), "theirs\n");
    assert_eq!(
        versions_of(&open.history(cx)),
        [format!("mine {FIRST}").as_str()]
    );
    assert_eq!(vault.on_disk(), "theirs\n");
}

#[gpui::test]
fn taking_theirs_keeps_my_text_when_it_cannot_be_recorded(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.versions.update(cx, |versions, _| {
        versions.set_attempt_timeout(Duration::from_millis(30));
    });
    open.editor.update(cx, |editor, _| {
        editor.state().set_caret(0);
        editor.state().insert_text("mine ");
    });
    open.external_change(&vault, "theirs\n", cx);
    let service = open
        .versions
        .read_with(cx, |versions, _| versions.shared_service());
    let stuck = service.lock().expect("free");
    open.editor.update(cx, |editor, cx| {
        editor.ask_to_replace(Replacement::TakeTheirs, cx);
    });
    cx.run_until_parked();
    drop(stuck);
    assert_eq!(open.text(cx), format!("mine {FIRST}"));
    assert!(open.toast(cx).ends_with("your text was kept"));
    open.editor.update(cx, |editor, _| {
        assert!(!editor.state().is_read_only());
        assert!(editor.state().conflict().is_some());
    });
}

#[gpui::test]
fn reloading_a_note_with_unsaved_text_first_records_that_text(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("unsaved", cx);
    open.run("file.reload", cx);
    assert_eq!(open.text(cx), FIRST);
    assert_eq!(versions_of(&open.history(cx)), ["# Note\n\nfirst\nunsaved"]);
}

#[gpui::test]
fn outside_changes_record_the_open_text_once_and_then_follow_the_disk(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    for round in 0..4 {
        let text = format!("outside {round}\n");
        open.external_change(&vault, &text, cx);
        cx.run_until_parked();
        assert_eq!(open.text(cx), text);
    }
    assert_eq!(versions_of(&open.history(cx)), [FIRST]);
}

#[gpui::test]
fn text_typed_while_an_outside_change_waits_becomes_a_conflict(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.external_change(&vault, "theirs\n", cx);
    open.editor.update(cx, |editor, _| {
        editor.state().set_caret(0);
        editor.state().insert_text("mine ");
    });
    cx.run_until_parked();
    assert_eq!(open.text(cx), format!("mine {FIRST}"));
    assert!(
        open.editor
            .update(cx, |editor, _| editor.state().conflict().is_some())
    );
}

#[gpui::test]
fn two_windows_on_one_vault_share_one_state(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (first, _) = open_window(&vault, cx);
    let (second, _) = open_window(&vault, cx);
    let id = |workspace: &Entity<WorkspaceView>, cx: &TestAppContext| {
        workspace.read_with(cx, |ws, _| {
            ws.vault_versions().expect("versions").entity_id()
        })
    };
    assert_eq!(id(&first, cx), id(&second, cx));
    let other = Vault::new();
    let (third, _) = open_window(&other, cx);
    assert_ne!(id(&first, cx), id(&third, cx));
}

#[gpui::test]
fn a_relaunch_reads_the_last_version_from_the_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (before, recorded) = {
        let (open, cx) = open(&vault, cx);
        open.type_text("one", cx);
        open.save_version(cx);
        let recorded = open
            .versions
            .read_with(cx, |versions, _| versions.status().last_snapshot_at);
        cx.update(|window, _| window.remove_window());
        (open.versions.entity_id(), recorded)
    };
    assert!(recorded.is_some());
    cx.run_until_parked();
    let (workspace, cx) = open_window(&vault, cx);
    workspace.update(cx, |ws, cx| {
        let versions = ws.vault_versions().expect("versions").clone();
        assert_ne!(versions.entity_id(), before);
        assert_eq!(versions.read(cx).status().last_snapshot_at, recorded);
        fs::write(vault.note(), "changed\n").expect("write");
        versions.update(cx, |versions, cx| {
            versions.edit("note.md", cx);
            versions.trigger(Cause::Blur, cx);
            assert!(!versions.is_recording());
            assert!(versions.is_dirty());
        });
    });
}

#[gpui::test]
fn the_next_version_waits_five_minutes_after_the_last_one_in_the_history(cx: &mut TestAppContext) {
    let vault = Vault::new();
    let (open, cx) = open(&vault, cx);
    open.type_text("one", cx);
    open.save_version(cx);
    let recorded = open
        .versions
        .read_with(cx, |versions, _| versions.status().last_snapshot_at)
        .expect("a version");
    let recorded = u64::try_from(recorded).expect("after the epoch") * 1_000;
    for (now, expected) in [
        (recorded + SNAPSHOT_INTERVAL_MS - 1, 1),
        (recorded + SNAPSHOT_INTERVAL_MS, 2),
    ] {
        open.versions.update(cx, |versions, cx| {
            versions.restart_with_clock(Rc::new(move || now));
            fs::write(vault.note(), "changed\n").expect("write");
            versions.edit("note.md", cx);
            versions.trigger(Cause::Blur, cx);
        });
        cx.run_until_parked();
        assert_eq!(open.history(cx).len(), expected);
    }
}
