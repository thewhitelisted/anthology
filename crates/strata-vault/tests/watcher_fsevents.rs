use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use notify::event::{EventKind, Flag};
use strata_vault::watcher::run::{Raw, classify};
use strata_vault::watcher::{Kind, WatchEvent, WatchMessage, Watcher};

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
            Ok(WatchMessage::Batch(batch)) => seen.extend(batch.events),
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
        own.wrote(Path::new("a.md"), &meta)
            .expect("record own write");
    }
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

#[test]
fn renaming_the_vault_root_reports_root_lost() {
    let dir = scratch();
    let vault = dir.path().join("vault");
    fs::create_dir(&vault).expect("vault");
    let (_watcher, rx) = Watcher::start(&vault).expect("watch");
    fs::rename(&vault, dir.path().join("moved")).expect("rename root");
    let deadline = Instant::now() + DEADLINE;
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(left) {
            Ok(WatchMessage::RootLost) => break,
            Ok(WatchMessage::Batch(_)) => {}
            Ok(other) => panic!("unexpected {other:?}"),
            Err(e) => panic!("no RootLost before the deadline: {e:?}"),
        }
    }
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
