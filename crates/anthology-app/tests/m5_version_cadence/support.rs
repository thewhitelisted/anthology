use std::cell::Cell;
use std::fs;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use anthology_app::vault::{DiskVault, VaultSource};
use anthology_app::vault_versions::VaultVersions;
use anthology_app::{
    EditorState, EditorView, Replacement, WorkspaceView, bind_editor_keys, bind_quit,
    bind_workspace_keys,
};
use anthology_vault::watcher::{Item, Kind, WatchBatch, WatchEvent};
use anthology_vim::CommandName;
use gpui::{Context, Entity, TestAppContext, VisualTestContext, Window};

pub(crate) const START_MS: u64 = 4_000_000_000_000;
pub(crate) const FIRST: &str = "# Note\n\nfirst\n";

pub(crate) struct Vault {
    pub(crate) dir: tempfile::TempDir,
    pub(crate) repo: tempfile::TempDir,
}

impl Vault {
    pub(crate) fn new() -> Self {
        let dir = tempfile::tempdir().expect("vault");
        fs::write(dir.path().join("note.md"), FIRST).expect("note");
        fs::write(dir.path().join("other.md"), "other\n").expect("other");
        let repo = tempfile::tempdir().expect("repo");
        Self { dir, repo }
    }

    pub(crate) fn note(&self) -> PathBuf {
        self.dir.path().join("note.md")
    }

    pub(crate) fn repo(&self) -> PathBuf {
        self.repo.path().join("repo.git")
    }

    pub(crate) fn on_disk(&self) -> String {
        fs::read_to_string(self.note()).expect("read note")
    }
}

pub(crate) struct Shown {
    pub(crate) workspace: Entity<WorkspaceView>,
    pub(crate) editor: Entity<EditorView>,
}

pub(crate) struct Open {
    shown: Shown,
    pub(crate) versions: Entity<VaultVersions>,
    pub(crate) clock: Rc<Cell<u64>>,
}

impl Deref for Open {
    type Target = Shown;

    fn deref(&self) -> &Shown {
        &self.shown
    }
}

pub(crate) fn open_window<'a>(
    vault: &Vault,
    cx: &'a mut TestAppContext,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    let repo = vault.repo();
    open_window_with(vault, cx, |view, window, cx| {
        view.init_snapshots_in_memory(&repo, window, cx)
    })
}

pub(crate) fn open_window_with<'a>(
    vault: &Vault,
    cx: &'a mut TestAppContext,
    init: impl FnOnce(
        &mut WorkspaceView,
        &mut Window,
        &mut Context<WorkspaceView>,
    ) -> Result<(), String>,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    open_note_with(vault, &vault.note(), cx, init)
}

pub(crate) fn open_note_with<'a>(
    vault: &Vault,
    note: &Path,
    cx: &'a mut TestAppContext,
    init: impl FnOnce(
        &mut WorkspaceView,
        &mut Window,
        &mut Context<WorkspaceView>,
    ) -> Result<(), String>,
) -> (Entity<WorkspaceView>, &'a mut VisualTestContext) {
    cx.update(|cx| {
        bind_editor_keys(cx);
        bind_workspace_keys(cx);
        bind_quit(cx);
    });
    let source = DiskVault::open(vault.dir.path()).expect("open vault");
    let state = EditorState::open_file(note).expect("open note");
    let (workspace, cx) = cx.add_window_view(|window, cx| {
        let source = Some(Box::new(source) as Box<dyn VaultSource>);
        let mut view = WorkspaceView::new(source, Some(state), None, window, cx);
        init(&mut view, window, cx).expect("versions open");
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();
    (workspace, cx)
}

pub(crate) fn open<'a>(
    vault: &Vault,
    cx: &'a mut TestAppContext,
) -> (Open, &'a mut VisualTestContext) {
    let (workspace, cx) = open_window(vault, cx);
    let versions = workspace.read_with(cx, |ws, _| ws.vault_versions().expect("versions").clone());
    let clock = Rc::new(Cell::new(START_MS));
    let now = Rc::clone(&clock);
    versions.update(cx, |versions, _| {
        versions.restart_with_clock(Rc::new(move || now.get()));
    });
    let open = Open {
        shown: Shown::of(workspace, cx),
        versions,
        clock,
    };
    (open, cx)
}

impl Shown {
    pub(crate) fn of(workspace: Entity<WorkspaceView>, cx: &mut VisualTestContext) -> Self {
        let editor = workspace.read_with(cx, |ws, _| ws.focused_editor().expect("editor").clone());
        Self { workspace, editor }
    }

    pub(crate) fn undo(&self, cx: &mut VisualTestContext) {
        self.editor
            .update(cx, |editor, _| assert!(editor.state().undo()));
    }

    pub(crate) fn has_conflict(&self, cx: &mut VisualTestContext) -> bool {
        self.editor
            .update(cx, |editor, _| editor.state().conflict().is_some())
    }

    pub(crate) fn type_text(&self, text: &str, cx: &mut VisualTestContext) {
        self.editor.update(cx, |editor, cx| {
            let end = editor.note().text().text().len();
            editor.state().set_caret(end);
            editor.state().insert_text(text);
            cx.notify();
        });
        cx.run_until_parked();
    }

    pub(crate) fn run(&self, command: &str, cx: &mut VisualTestContext) {
        let name = CommandName::new(command).expect("command");
        self.editor
            .update(cx, |editor, cx| editor.execute_command(&name, cx));
        cx.run_until_parked();
    }

    pub(crate) fn text(&self, cx: &mut VisualTestContext) -> String {
        self.editor
            .read_with(cx, |editor, _| editor.note().text().text())
    }

    pub(crate) fn type_at_start(&self, text: &str, cx: &mut VisualTestContext) {
        self.editor.update(cx, |editor, _| {
            editor.state().set_caret(0);
            editor.state().insert_text(text);
        });
    }

    pub(crate) fn ask(&self, replacement: Replacement, cx: &mut VisualTestContext) {
        self.editor
            .update(cx, |editor, cx| editor.ask_to_replace(replacement, cx));
    }

    pub(crate) fn is_held(&self, cx: &mut VisualTestContext) -> bool {
        self.editor
            .update(cx, |editor, _| editor.state().is_read_only())
    }

    pub(crate) fn toast(&self, cx: &mut VisualTestContext) -> String {
        self.workspace.read_with(cx, |ws, _| {
            ws.toast_message().unwrap_or_default().to_owned()
        })
    }

    pub(crate) fn external_change(
        &self,
        vault: &Vault,
        text: impl AsRef<[u8]>,
        cx: &mut VisualTestContext,
    ) {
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

impl Open {
    pub(crate) fn pass(&self, time: Duration, cx: &mut VisualTestContext) {
        self.clock
            .set(self.clock.get() + u64::try_from(time.as_millis()).expect("short"));
        cx.background_executor.advance_clock(time);
        cx.run_until_parked();
    }

    pub(crate) fn save_version(&self, cx: &mut VisualTestContext) {
        self.workspace
            .update_in(cx, |ws, window, cx| ws.save_version(window, cx));
        cx.run_until_parked();
    }

    pub(crate) fn history(&self, cx: &mut VisualTestContext) -> Vec<(String, bool)> {
        self.versions.read_with(cx, |versions, _| {
            let service = versions.service().expect("free");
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

    pub(crate) fn preview_oldest(&self, cx: &mut VisualTestContext) -> bool {
        self.workspace.update_in(cx, |ws, window, cx| {
            let oldest = ws.versions_panel().snapshots().last().cloned();
            ws.open_version_preview(oldest.expect("a version"), window, cx)
        })
    }

    pub(crate) fn restore_previewed(&self, cx: &mut VisualTestContext) -> bool {
        self.workspace.update_in(cx, |ws, window, cx| {
            ws.restore_previewed_version(window, cx)
        })
    }

    pub(crate) fn preview_oldest_and_restore(&self, cx: &mut VisualTestContext) -> bool {
        self.workspace
            .update(cx, |ws, cx| ws.refresh_versions_panel(cx));
        cx.run_until_parked();
        assert!(self.preview_oldest(cx));
        self.restore_previewed(cx)
    }

    pub(crate) fn forget_the_attempt(&self, cx: &mut VisualTestContext) {
        let now = Rc::clone(&self.clock);
        self.versions.update(cx, |versions, _| {
            versions.restart_with_clock(Rc::new(move || now.get()));
        });
    }

    pub(crate) fn listed(&self, cx: &mut VisualTestContext) -> usize {
        cx.run_until_parked();
        self.workspace
            .read_with(cx, |ws, _| ws.versions_panel().snapshots().len())
    }

    pub(crate) fn open_panel(&self, cx: &mut VisualTestContext) {
        self.workspace
            .update_in(cx, |ws, window, cx| ws.toggle_versions_panel(window, cx));
        cx.run_until_parked();
    }

    pub(crate) fn hold_history(&self, time: Duration, cx: &mut VisualTestContext) -> Busy {
        let service = self
            .versions
            .read_with(cx, |versions, _| versions.shared_service());
        let (taken, wait) = mpsc::channel();
        let (release, released) = mpsc::channel::<()>();
        let holder = thread::spawn(move || {
            let _service = service.lock().expect("free");
            taken.send(()).expect("the test waits");
            let _ = released.recv_timeout(time);
        });
        wait.recv().expect("taken");
        Busy { release, holder }
    }
}

pub(crate) fn versions_of(history: &[(String, bool)]) -> Vec<&str> {
    history.iter().map(|(text, _)| text.as_str()).collect()
}

pub(crate) struct Busy {
    release: mpsc::Sender<()>,
    holder: thread::JoinHandle<()>,
}

impl Busy {
    pub(crate) fn end(self) {
        let _ = self.release.send(());
        self.holder.join().expect("the holder ends");
    }
}
