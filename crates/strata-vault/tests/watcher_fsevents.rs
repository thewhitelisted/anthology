use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use notify::event::{EventKind, Flag};
use strata_vault::watcher::run::{Raw, classify};
use strata_vault::watcher::{Kind, WatchError, WatchEvent, WatchMessage, Watcher};

const DEADLINE: Duration = Duration::from_secs(20);

fn scratch() -> tempfile::TempDir {
    let base = std::env::var_os("STRATA_TEST_TMP").map_or_else(std::env::temp_dir, PathBuf::from);
    fs::create_dir_all(&base).expect("scratch base");
    tempfile::Builder::new()
        .prefix("strata-watch-")
        .tempdir_in(base)
        .expect("temp dir")
}

fn path_of(event: &WatchEvent) -> &Path {
    match event {
        WatchEvent::Removed { was } => &was.path,
        WatchEvent::Created { now } | WatchEvent::Changed { now } => &now.path,
        WatchEvent::Renamed { to, .. } => &to.path,
    }
}

fn collect_until(
    rx: &Receiver<WatchMessage>,
    done: impl Fn(&[WatchEvent]) -> bool,
) -> Vec<WatchEvent> {
    let deadline = Instant::now() + DEADLINE;
    let mut seen = Vec::new();
    while !done(&seen) {
        let left = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(left) {
            Ok(WatchMessage::Batch(batch)) => {
                assert!(
                    !(batch.events.is_empty()
                        && batch.rescanned.is_empty()
                        && batch.unreadable.is_empty()),
                    "the watcher sent an empty batch after {seen:?}"
                );
                seen.extend(batch.events);
            }
            Ok(other) => panic!("unexpected message {other:?} after {seen:?}"),
            Err(RecvTimeoutError::Timeout) => panic!("deadline passed; saw {seen:?}"),
            Err(RecvTimeoutError::Disconnected) => panic!("watcher stopped; saw {seen:?}"),
        }
    }
    seen
}

fn created(rel: &str, kind: Kind) -> impl Fn(&WatchEvent) -> bool + '_ {
    move |e| matches!(e, WatchEvent::Created { now } if now.path == Path::new(rel) && now.kind == kind)
}

#[test]
fn own_atomic_save_is_silent_and_a_later_external_edit_is_changed() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "one").expect("seed");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    {
        let mut own = watcher.own_writes().expect("lock");
        let tmp = root.join(".a.md.strata-save");
        fs::write(&tmp, "two, saved by Strata").expect("temp write");
        fs::rename(&tmp, root.join("a.md")).expect("atomic rename");
        let meta = fs::symlink_metadata(root.join("a.md")).expect("lstat");
        for outside in ["../outside.md", ".git/config", ""] {
            assert!(
                matches!(
                    own.wrote(Path::new(outside), &meta),
                    Err(WatchError::NotInVault(_))
                ),
                "{outside:?} was accepted as an own write"
            );
        }
        own.wrote(Path::new("a.md"), &meta)
            .expect("record own write");
    }
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Timeout)
        ),
        "own save produced a message"
    );
    fs::write(root.join("marker.md"), "m").expect("marker");
    let seen = collect_until(&rx, |s| s.iter().any(created("marker.md", Kind::File)));
    assert!(
        seen.iter().all(|e| path_of(e) == Path::new("marker.md")),
        "own save leaked events: {seen:?}"
    );

    fs::write(root.join("a.md"), "three, edited elsewhere").expect("external edit");
    let seen = collect_until(&rx, |s| !s.is_empty());
    assert_eq!(
        seen,
        [WatchEvent::Changed {
            now: strata_vault::watcher::Item::new(Path::new("a.md"), Kind::File)
        }]
    );
}

#[test]
fn own_renames_and_removals_are_silent() {
    let dir = scratch();
    fs::create_dir(dir.path().join("d")).expect("seed dir");
    fs::write(dir.path().join("d/a.md"), "one").expect("seed a");
    fs::write(dir.path().join("b.md"), "two").expect("seed b");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    assert!(watcher.has_volfs());
    assert_eq!(
        watcher.relative(&root.join("d/a.md")),
        Some(PathBuf::from("d/a.md"))
    );
    assert_eq!(watcher.relative(Path::new("/elsewhere/a.md")), None);
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::rename(root.join("d"), root.join("e")).expect("own rename");
        own.renamed(Path::new("d"), Path::new("e"))
            .expect("record own rename");
        fs::remove_file(root.join("b.md")).expect("own remove");
        own.removed(Path::new("b.md")).expect("record own remove");
    }
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Timeout)
        ),
        "own rename or removal produced a message"
    );
    fs::write(root.join("marker.md"), "m").expect("marker");
    let seen = collect_until(&rx, |s| s.iter().any(created("marker.md", Kind::File)));
    assert!(
        seen.iter().all(|e| path_of(e) == Path::new("marker.md")),
        "own changes leaked events: {seen:?}"
    );
    drop(watcher);
    assert!(
        matches!(
            rx.try_recv(),
            Err(std::sync::mpsc::TryRecvError::Disconnected)
        ),
        "the worker outlived the watcher"
    );
}

#[test]
fn an_unreadable_folder_at_start_is_reported() {
    use std::os::unix::fs::PermissionsExt;
    let dir = scratch();
    let locked = dir.path().join("locked");
    fs::create_dir(&locked).expect("locked dir");
    fs::write(locked.join("a.md"), "hidden").expect("seed");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).expect("lock");
    let started = Watcher::start(dir.path());
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).expect("unlock");
    let (_watcher, rx) = started.expect("watch");
    match rx.recv_timeout(DEADLINE) {
        Ok(WatchMessage::Batch(batch)) => {
            assert!(batch.events.is_empty(), "{batch:?}");
            assert!(
                batch
                    .unreadable
                    .iter()
                    .any(|(p, _)| p == Path::new("locked")),
                "{batch:?}"
            );
        }
        other => panic!("expected the unreadable report, got {other:?}"),
    }
}

#[test]
fn broken_and_circular_symlinks_are_reported_as_symlinks() {
    let dir = scratch();
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    symlink("missing.md", root.join("broken.md")).expect("broken link");
    symlink("loop2", root.join("loop1")).expect("loop1");
    symlink("loop1", root.join("loop2")).expect("loop2");
    let seen = collect_until(&rx, |s| {
        ["broken.md", "loop1", "loop2"]
            .iter()
            .all(|n| s.iter().any(created(n, Kind::Symlink)))
    });
    assert_eq!(seen.len(), 3, "{seen:?}");
}

#[test]
fn a_markdown_file_that_becomes_a_symlink_is_one_change_carrying_the_new_kind() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "text").expect("seed");
    fs::write(dir.path().join("b.md"), "other").expect("seed");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    fs::remove_file(root.join("a.md")).expect("remove");
    symlink("b.md", root.join("a.md")).expect("link");
    let seen = collect_until(&rx, |s| {
        s.iter()
            .any(|e| matches!(e, WatchEvent::Changed { now } if now.kind == Kind::Symlink))
    });
    assert_eq!(
        seen,
        [WatchEvent::Changed {
            now: strata_vault::watcher::Item::new(Path::new("a.md"), Kind::Symlink)
        }]
    );
}

fn wait_for_root_lost(rx: &Receiver<WatchMessage>) {
    let deadline = Instant::now() + DEADLINE;
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(left) {
            Ok(WatchMessage::RootLost) => return,
            Ok(WatchMessage::Batch(_)) => {}
            Ok(other) => panic!("unexpected {other:?}"),
            Err(e) => panic!("no RootLost before the deadline: {e:?}"),
        }
    }
}

fn render(event: &WatchEvent) -> String {
    match event {
        WatchEvent::Removed { was } => format!("removed {}", was.path.display()),
        WatchEvent::Created { now } => format!("created {}", now.path.display()),
        WatchEvent::Changed { now } => format!("changed {}", now.path.display()),
        WatchEvent::Renamed { from, to, .. } => {
            format!("renamed {} -> {}", from.path.display(), to.path.display())
        }
    }
}

#[test]
fn root_lost_is_final_and_the_watcher_drops_cleanly() {
    let dir = scratch();
    let vault = dir.path().join("vault");
    fs::create_dir(&vault).expect("vault");
    let (watcher, rx) = Watcher::start(&vault).expect("watch");
    let moved = dir.path().join("moved");
    fs::rename(&vault, &moved).expect("rename root");
    wait_for_root_lost(&rx);
    fs::write(moved.join("late.md"), "after the root moved").expect("late write");
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Disconnected)
        ),
        "the watcher spoke after RootLost"
    );
    let (done_tx, done_rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        drop(watcher);
        let _main_gone = done_tx.send(());
    });
    done_rx
        .recv_timeout(DEADLINE)
        .expect("dropping the watcher after RootLost returns");
}

#[test]
fn resuming_on_the_moved_root_with_the_old_shadow_reports_edits_made_while_blind() {
    let dir = scratch();
    let vault = dir.path().join("vault");
    fs::create_dir_all(vault.join("sub")).expect("vault");
    fs::write(vault.join("a.md"), "one").expect("seed a");
    fs::write(vault.join("b.md"), "two").expect("seed b");
    fs::write(vault.join("sub/c.md"), "three").expect("seed c");
    let (watcher, rx) = Watcher::start(&vault).expect("watch");
    let moved = dir.path().join("moved");
    fs::rename(&vault, &moved).expect("rename root");
    wait_for_root_lost(&rx);
    let shadow = watcher.shadow_snapshot().expect("shadow");
    drop(watcher);

    fs::write(moved.join("a.md"), "one, edited while blind").expect("edit a");
    fs::remove_file(moved.join("b.md")).expect("remove b");
    fs::write(moved.join("sub/d.md"), "new").expect("create d");
    fs::rename(moved.join("sub/c.md"), moved.join("sub/e.md")).expect("rename c");

    let (resumed, rx) = Watcher::resume(&moved, shadow).expect("resume");
    let first = match rx.recv_timeout(DEADLINE) {
        Ok(WatchMessage::Batch(batch)) => batch,
        other => panic!("expected the reconcile batch, got {other:?}"),
    };
    assert_eq!(first.rescanned, [PathBuf::new()]);
    let mut seen: Vec<String> = first.events.iter().map(render).collect();
    seen.sort();
    assert_eq!(
        seen,
        [
            "changed a.md",
            "created sub/d.md",
            "removed b.md",
            "renamed sub/c.md -> sub/e.md",
        ]
    );

    fs::write(resumed.root().join("a.md"), "edited live").expect("live edit");
    let live = collect_until(&rx, |s| !s.is_empty());
    assert_eq!(
        live.iter().map(render).collect::<Vec<_>>(),
        ["changed a.md"]
    );
}

#[test]
fn notify_rescan_and_root_changed_events_are_classified() {
    let root = Path::new("/v");
    let inside = notify::Event::new(EventKind::Other)
        .set_flag(Flag::Rescan)
        .add_path(PathBuf::from("/v/d"));
    assert_eq!(
        classify(root, Ok(inside)),
        [Raw::Rescan(PathBuf::from("d"))]
    );
    let ancestor = notify::Event::new(EventKind::Other)
        .set_flag(Flag::Rescan)
        .set_info("rescan: kernel dropped")
        .add_path(PathBuf::from("/"));
    assert_eq!(classify(root, Ok(ancestor)), [Raw::Rescan(PathBuf::new())]);
    let bare = notify::Event::new(EventKind::Other).set_flag(Flag::Rescan);
    assert_eq!(classify(root, Ok(bare)), [Raw::Rescan(PathBuf::new())]);
    let lost = notify::Event::new(EventKind::Any).set_info("root changed");
    assert_eq!(classify(root, Ok(lost)), [Raw::RootChanged]);
    let failed = Err(notify::Error::generic("stream failed"));
    assert_eq!(classify(root, failed), [Raw::Rescan(PathBuf::new())]);
    let plain = notify::Event::new(EventKind::Any)
        .add_path(PathBuf::from("/v"))
        .add_path(PathBuf::from("/v/a.md"))
        .add_path(PathBuf::from("/elsewhere/b.md"));
    assert_eq!(
        classify(root, Ok(plain)),
        [Raw::Touched(PathBuf::from("a.md"))]
    );
}
