use std::fs::{self, Permissions};
use std::io;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::Duration;

use anthology_vault::disk_guard::{
    DiskHash, GuardCheck, NonRegularKind, ReadError, SaveError, SaveStrategy, overwrite_strategy,
    read_guarded, save_guarded, save_guarded_in_vault, save_guarded_with, save_new,
    save_new_in_vault, verify_disk_hash,
};
use anthology_vault::watcher::disk::DiskView;
use anthology_vault::watcher::{
    Item, Kind, Touched, WatchError, WatchEvent, WatchMessage, Watcher, normalise,
};
use proptest::prelude::*;

const UTF8_BOM: &[u8] = b"\xEF\xBB\xBF";
const HUNG: Duration = Duration::from_secs(300);

fn scratch() -> tempfile::TempDir {
    let base =
        std::env::var_os("ANTHOLOGY_TEST_TMP").map_or_else(std::env::temp_dir, PathBuf::from);
    fs::create_dir_all(&base).expect("scratch base");
    tempfile::Builder::new()
        .prefix("anthology-disk-guard-")
        .tempdir_in(base)
        .expect("temp dir")
}

fn temp_leftovers(dir: &Path) -> Vec<String> {
    fs::read_dir(dir)
        .expect("read dir")
        .filter_map(|entry| {
            let name = entry.ok()?.file_name().to_string_lossy().into_owned();
            name.starts_with(".anthology-tmp-").then_some(name)
        })
        .collect()
}

fn set_xattr(path: &Path, name: &str, value: &str) {
    let status = Command::new("/usr/bin/xattr")
        .args(["-w", name, value])
        .arg(path)
        .status()
        .expect("invoke xattr -w");
    assert!(status.success(), "xattr -w failed with {status}");
}

fn get_xattr(path: &Path, name: &str) -> String {
    let output = Command::new("/usr/bin/xattr")
        .args(["-p", name])
        .arg(path)
        .output()
        .expect("invoke xattr -p");
    assert!(
        output.status.success(),
        "xattr -p failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("utf8 xattr")
        .trim_end_matches('\n')
        .to_string()
}

#[test]
fn disk_hash_is_deterministic_bom_sensitive_and_formats_as_hex() {
    let empty = DiskHash::of_bytes(b"");
    assert_eq!(empty, DiskHash::of_bytes(b""));
    assert_eq!(DiskHash::from_bytes(*empty.as_bytes()), empty);

    let hex = empty.to_hex();
    assert_eq!(hex.len(), 64);
    assert!(hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    assert_eq!(format!("{empty}"), hex);
    assert_eq!(format!("{empty:?}"), format!("DiskHash({hex})"));

    let plain = b"hello world\n";
    let mut with_bom = UTF8_BOM.to_vec();
    with_bom.extend_from_slice(plain);
    assert_ne!(DiskHash::of_bytes(plain), DiskHash::of_bytes(&with_bom));
    assert_ne!(DiskHash::of_bytes(b""), DiskHash::of_bytes(UTF8_BOM));

    let mut large = vec![0x5Au8; 256 * 1024];
    let h1 = DiskHash::of_bytes(&large);
    large[123_456] ^= 0x01;
    let h2 = DiskHash::of_bytes(&large);
    assert_ne!(h1, h2);
}

#[test]
fn pure_helpers_verify_hash_and_choose_strategy() {
    let bytes = b"note body";
    let expected = DiskHash::of_bytes(bytes);
    assert_eq!(verify_disk_hash(expected, bytes), GuardCheck::Match);

    let other = b"edited body";
    assert_eq!(
        verify_disk_hash(expected, other),
        GuardCheck::Mismatch {
            expected,
            actual: DiskHash::of_bytes(other),
        }
    );

    assert_eq!(overwrite_strategy(0), SaveStrategy::Atomic);
    assert_eq!(overwrite_strategy(1), SaveStrategy::Atomic);
    assert_eq!(overwrite_strategy(2), SaveStrategy::InPlaceHardLink);
    assert_eq!(overwrite_strategy(5), SaveStrategy::InPlaceHardLink);
}

#[test]
fn read_guarded_reads_regular_file_and_rejects_non_regular_and_missing() {
    let dir = scratch();
    let regular = dir.path().join("note.md");
    let mut raw = UTF8_BOM.to_vec();
    raw.extend_from_slice(b"# Title\r\n");
    fs::write(&regular, &raw).expect("seed regular");

    let loaded = read_guarded(&regular).expect("read regular");
    assert_eq!(loaded.bytes, raw);
    assert_eq!(loaded.disk_hash, DiskHash::of_bytes(&raw));
    assert_eq!(loaded.link_count, 1);

    let live_link = dir.path().join("link.md");
    symlink(&regular, &live_link).expect("live symlink");
    assert!(matches!(
        read_guarded(&live_link),
        Err(ReadError::NotRegularFile {
            kind: NonRegularKind::Symlink,
            ..
        })
    ));

    let dangling_link = dir.path().join("dangling.md");
    symlink(dir.path().join("nonexistent.md"), &dangling_link).expect("dangling symlink");
    assert!(matches!(
        read_guarded(&dangling_link),
        Err(ReadError::NotRegularFile {
            kind: NonRegularKind::Symlink,
            ..
        })
    ));

    let subdir = dir.path().join("folder");
    fs::create_dir(&subdir).expect("subdir");
    assert!(matches!(
        read_guarded(&subdir),
        Err(ReadError::NotRegularFile {
            kind: NonRegularKind::Directory,
            ..
        })
    ));

    let fifo = dir.path().join("pipe");
    let mkfifo_status = Command::new("mkfifo")
        .arg(&fifo)
        .status()
        .expect("run mkfifo");
    assert!(mkfifo_status.success(), "mkfifo failed");
    assert!(matches!(
        read_guarded(&fifo),
        Err(ReadError::NotRegularFile {
            kind: NonRegularKind::Other,
            ..
        })
    ));

    let missing = dir.path().join("missing.md");
    assert!(matches!(
        read_guarded(&missing),
        Err(ReadError::Io { source, .. }) if source.kind() == io::ErrorKind::NotFound
    ));
}

#[test]
fn save_guarded_atomic_happy_path_and_conflict_and_errors() {
    let dir = scratch();
    let path = dir.path().join("note.md");
    fs::write(&path, b"v1").expect("seed");
    let before_ino = fs::symlink_metadata(&path).expect("meta").ino();
    let loaded = read_guarded(&path).expect("read");

    let outcome = save_guarded(&path, loaded.disk_hash, b"v2").expect("atomic save");
    assert_eq!(outcome.strategy, SaveStrategy::Atomic);
    assert_eq!(outcome.disk_hash, DiskHash::of_bytes(b"v2"));
    assert!(outcome.warnings.is_empty());
    assert_eq!(fs::read(&path).expect("read back"), b"v2");
    assert_ne!(fs::symlink_metadata(&path).expect("meta").ino(), before_ino);
    assert!(temp_leftovers(dir.path()).is_empty());

    fs::write(&path, b"external edit").expect("external edit");
    let conflict = save_guarded(&path, outcome.disk_hash, b"stale local edit")
        .expect_err("must detect conflict");
    match conflict {
        SaveError::Conflict(conflict) => {
            assert_eq!(conflict.path, path);
            assert_eq!(conflict.expected, outcome.disk_hash);
            assert_eq!(conflict.actual, DiskHash::of_bytes(b"external edit"));
            assert_eq!(conflict.disk_bytes, b"external edit");
        }
        other => panic!("expected Conflict, got {other:?}"),
    }
    assert_eq!(fs::read(&path).expect("untouched"), b"external edit");
    assert!(temp_leftovers(dir.path()).is_empty());

    let mut bom_external = UTF8_BOM.to_vec();
    bom_external.extend_from_slice(b"external edit");
    let pre_bom_hash = DiskHash::of_bytes(b"external edit");
    fs::write(&path, &bom_external).expect("add bom");
    assert!(matches!(
        save_guarded(&path, pre_bom_hash, b"local"),
        Err(SaveError::Conflict(conflict)) if conflict.disk_bytes == bom_external
    ));

    fs::remove_file(&path).expect("delete");
    assert!(matches!(
        save_guarded(&path, outcome.disk_hash, b"after delete"),
        Err(SaveError::NotFound { .. })
    ));
    assert!(!path.exists());
    assert!(temp_leftovers(dir.path()).is_empty());
}

#[test]
fn save_guarded_rejects_symlinks_directories_fifos_and_root() {
    let dir = scratch();
    let target = dir.path().join("target.md");
    fs::write(&target, b"real content").expect("seed target");
    let target_hash = DiskHash::of_bytes(b"real content");

    let live_link = dir.path().join("link.md");
    symlink(&target, &live_link).expect("live symlink");
    assert!(matches!(
        save_guarded(&live_link, target_hash, b"overwrite"),
        Err(SaveError::NotRegularFile {
            kind: NonRegularKind::Symlink,
            ..
        })
    ));
    assert!(
        fs::symlink_metadata(&live_link)
            .expect("link meta")
            .file_type()
            .is_symlink()
    );
    assert_eq!(fs::read(&target).expect("target intact"), b"real content");

    let dangling_link = dir.path().join("dangling.md");
    symlink(dir.path().join("absent.md"), &dangling_link).expect("dangling symlink");
    assert!(matches!(
        save_guarded(&dangling_link, target_hash, b"overwrite"),
        Err(SaveError::NotRegularFile {
            kind: NonRegularKind::Symlink,
            ..
        })
    ));
    assert!(
        fs::symlink_metadata(&dangling_link)
            .expect("dangling meta")
            .file_type()
            .is_symlink()
    );

    let subdir = dir.path().join("dir");
    fs::create_dir(&subdir).expect("dir");
    assert!(matches!(
        save_guarded(&subdir, target_hash, b"overwrite"),
        Err(SaveError::NotRegularFile {
            kind: NonRegularKind::Directory,
            ..
        })
    ));

    let fifo = dir.path().join("pipe");
    let status = Command::new("mkfifo").arg(&fifo).status().expect("mkfifo");
    assert!(status.success());
    assert!(matches!(
        save_guarded(&fifo, target_hash, b"overwrite"),
        Err(SaveError::NotRegularFile {
            kind: NonRegularKind::Other,
            ..
        })
    ));

    assert!(matches!(
        save_guarded(Path::new("/"), target_hash, b"overwrite"),
        Err(SaveError::NoParentDir { .. })
    ));
    assert!(temp_leftovers(dir.path()).is_empty());
}

#[test]
fn atomic_save_preserves_macos_permissions_xattrs_and_birthtime_and_updates_mtime() {
    let dir = scratch();
    let path = dir.path().join("tagged.md");
    fs::write(&path, b"initial").expect("seed");
    fs::set_permissions(&path, Permissions::from_mode(0o640)).expect("chmod 0640");
    set_xattr(&path, "user.anthology.test", "preserved-tag");

    let old_mtime = fs::symlink_metadata(&path)
        .and_then(|meta| meta.modified())
        .expect("seeded mtime")
        .checked_sub(Duration::from_secs(120))
        .expect("old mtime");
    fs::OpenOptions::new()
        .write(true)
        .open(&path)
        .expect("open for mtime")
        .set_modified(old_mtime)
        .expect("set old mtime");

    let before_meta = fs::symlink_metadata(&path).expect("before meta");
    let before_birth = before_meta.created().expect("birthtime");
    let before_mtime = before_meta.modified().expect("before mtime");
    let loaded = read_guarded(&path).expect("read");

    let outcome = save_guarded(&path, loaded.disk_hash, b"updated body").expect("save");
    assert_eq!(outcome.strategy, SaveStrategy::Atomic);
    assert!(outcome.warnings.is_empty());

    let after_meta = fs::symlink_metadata(&path).expect("after meta");
    assert_eq!(after_meta.permissions().mode() & 0o777, 0o640);
    assert_eq!(get_xattr(&path, "user.anthology.test"), "preserved-tag");
    assert_eq!(after_meta.created().expect("after birthtime"), before_birth);
    assert!(
        after_meta.modified().expect("after mtime") > before_mtime,
        "mtime should advance on save"
    );
    assert_eq!(fs::read(&path).expect("read back"), b"updated body");
    assert!(temp_leftovers(dir.path()).is_empty());
}

fn access_control_list(path: &Path) -> Vec<String> {
    let output = Command::new("/bin/ls")
        .arg("-le")
        .arg(path)
        .output()
        .expect("invoke ls -le");
    assert!(output.status.success(), "ls -le failed");
    let listing = String::from_utf8(output.stdout).expect("utf8 listing");
    listing.lines().skip(1).map(str::to_owned).collect()
}

#[test]
fn atomic_save_preserves_the_access_control_list() {
    let dir = scratch();
    let path = dir.path().join("shared.md");
    fs::write(&path, b"initial").expect("seed");
    let status = Command::new("/bin/chmod")
        .args(["+a", "everyone allow read"])
        .arg(&path)
        .status()
        .expect("invoke chmod +a");
    assert!(status.success(), "chmod +a failed with {status}");
    let before = access_control_list(&path);
    assert_eq!(before, [" 0: group:everyone allow read"]);

    let loaded = read_guarded(&path).expect("read");
    let outcome = save_guarded(&path, loaded.disk_hash, b"updated body").expect("save");
    assert_eq!(outcome.strategy, SaveStrategy::Atomic);
    assert!(outcome.warnings.is_empty());
    assert_eq!(access_control_list(&path), before);
    assert_eq!(fs::read(&path).expect("read back"), b"updated body");
}

#[test]
fn metadata_copy_failure_is_non_blocking_and_reports_warning() {
    let dir = scratch();
    let path = dir.path().join("warn.md");
    fs::write(&path, b"before").expect("seed");
    let loaded = read_guarded(&path).expect("read");

    let outcome = save_guarded_with(&path, loaded.disk_hash, b"after", |_, _| {
        Err(io::Error::from_raw_os_error(libc::EPERM))
    })
    .expect("metadata failure must not block save");

    assert_eq!(outcome.strategy, SaveStrategy::Atomic);
    assert_eq!(outcome.disk_hash, DiskHash::of_bytes(b"after"));
    assert_eq!(outcome.warnings.len(), 1);
    assert_eq!(outcome.warnings[0].path, path);
    assert_eq!(outcome.warnings[0].source.raw_os_error(), Some(libc::EPERM));
    assert_eq!(fs::read(&path).expect("content updated"), b"after");
    assert!(temp_leftovers(dir.path()).is_empty());
}

#[test]
fn atomic_save_cleans_up_temp_file_when_rename_fails() {
    let dir = scratch();
    let path = dir.path().join("raced.md");
    fs::write(&path, b"before").expect("seed");
    let loaded = read_guarded(&path).expect("read");

    let target_for_closure = path.clone();
    let err = save_guarded_with(&path, loaded.disk_hash, b"after", move |_, _| {
        fs::remove_file(&target_for_closure).expect("remove target");
        fs::create_dir(&target_for_closure).expect("replace with dir");
        Ok(())
    })
    .expect_err("rename over directory must fail");

    assert!(matches!(err, SaveError::Io { .. }));
    assert!(temp_leftovers(dir.path()).is_empty());
}

#[test]
fn hard_linked_file_saves_in_place_and_detects_conflict_before_truncation() {
    let dir = scratch();
    let link_a = dir.path().join("a.md");
    let link_b = dir.path().join("b.md");
    fs::write(&link_a, b"longer initial content here").expect("seed");
    fs::hard_link(&link_a, &link_b).expect("hard link");

    let before_meta = fs::symlink_metadata(&link_a).expect("meta");
    assert_eq!(before_meta.nlink(), 2);
    let orig_ino = before_meta.ino();

    let loaded = read_guarded(&link_a).expect("read link_a");
    assert_eq!(loaded.link_count, 2);

    let shorter = save_guarded(&link_a, loaded.disk_hash, b"short").expect("save shorter");
    assert_eq!(shorter.strategy, SaveStrategy::InPlaceHardLink);
    assert!(shorter.warnings.is_empty());
    assert_eq!(shorter.disk_hash, DiskHash::of_bytes(b"short"));
    assert_eq!(fs::symlink_metadata(&link_a).expect("meta").ino(), orig_ino);
    assert_eq!(fs::symlink_metadata(&link_a).expect("meta").nlink(), 2);
    assert_eq!(fs::read(&link_a).expect("a"), b"short");
    assert_eq!(fs::read(&link_b).expect("b"), b"short");

    let longer_bytes = b"much longer replacement content after shorter write";
    let longer = save_guarded(&link_a, shorter.disk_hash, longer_bytes).expect("save longer");
    assert_eq!(longer.strategy, SaveStrategy::InPlaceHardLink);
    assert_eq!(fs::symlink_metadata(&link_a).expect("meta").ino(), orig_ino);
    assert_eq!(fs::read(&link_b).expect("b"), longer_bytes);

    fs::write(&link_b, b"edited via link b").expect("external edit via other link");
    let err = save_guarded(&link_a, longer.disk_hash, b"stale from link a")
        .expect_err("external edit through other link must conflict");
    match err {
        SaveError::Conflict(conflict) => {
            assert_eq!(conflict.expected, longer.disk_hash);
            assert_eq!(conflict.actual, DiskHash::of_bytes(b"edited via link b"));
            assert_eq!(conflict.disk_bytes, b"edited via link b");
        }
        other => panic!("expected Conflict, got {other:?}"),
    }
    assert_eq!(fs::read(&link_a).expect("a intact"), b"edited via link b");
    assert_eq!(fs::read(&link_b).expect("b intact"), b"edited via link b");
    assert_eq!(fs::symlink_metadata(&link_a).expect("meta").ino(), orig_ino);
    assert_eq!(fs::symlink_metadata(&link_a).expect("meta").nlink(), 2);
    assert!(temp_leftovers(dir.path()).is_empty());
}

#[test]
fn save_new_creates_file_and_never_clobbers_existing_or_symlinks() {
    let dir = scratch();
    let fresh = dir.path().join("fresh.md");
    let outcome = save_new(&fresh, b"brand new").expect("save_new");
    assert_eq!(outcome.strategy, SaveStrategy::CreateNew);
    assert_eq!(outcome.disk_hash, DiskHash::of_bytes(b"brand new"));
    assert!(outcome.warnings.is_empty());
    assert_eq!(fs::read(&fresh).expect("read"), b"brand new");

    assert!(matches!(
        save_new(&fresh, b"clobber"),
        Err(SaveError::AlreadyExists { .. })
    ));
    assert_eq!(fs::read(&fresh).expect("untouched"), b"brand new");

    let live_link = dir.path().join("live.md");
    symlink(&fresh, &live_link).expect("live link");
    assert!(matches!(
        save_new(&live_link, b"clobber link"),
        Err(SaveError::AlreadyExists { .. })
    ));
    assert!(
        fs::symlink_metadata(&live_link)
            .expect("meta")
            .file_type()
            .is_symlink()
    );
    assert_eq!(fs::read(&fresh).expect("target untouched"), b"brand new");

    let dangling_link = dir.path().join("dangling.md");
    symlink(dir.path().join("never.md"), &dangling_link).expect("dangling link");
    assert!(matches!(
        save_new(&dangling_link, b"clobber dangling"),
        Err(SaveError::AlreadyExists { .. })
    ));
    assert!(
        fs::symlink_metadata(&dangling_link)
            .expect("meta")
            .file_type()
            .is_symlink()
    );
    assert!(!dir.path().join("never.md").exists());

    let subdir = dir.path().join("subdir");
    fs::create_dir(&subdir).expect("subdir");
    assert!(matches!(
        save_new(&subdir, b"clobber dir"),
        Err(SaveError::AlreadyExists { .. })
    ));

    assert!(matches!(
        save_new(Path::new("/"), b"root"),
        Err(SaveError::NoParentDir { .. })
    ));
}

fn next_events(rx: &Receiver<WatchMessage>) -> Option<Vec<WatchEvent>> {
    match rx.recv_timeout(HUNG) {
        Ok(WatchMessage::Batch(batch)) => {
            let only_the_root = batch.rescanned.iter().all(|dir| dir == Path::new(""));
            assert!(only_the_root && batch.unreadable.is_empty(), "{batch:?}");
            Some(batch.events)
        }
        Ok(other) => panic!("unexpected watcher message: {other:?}"),
        Err(RecvTimeoutError::Timeout) => panic!("the watcher neither reported nor stopped"),
        Err(RecvTimeoutError::Disconnected) => None,
    }
}

fn write_elsewhere_in_one_step(watcher: &Watcher, rel: &str, bytes: &[u8]) {
    let _worker_waits = watcher.own_writes().expect("lock");
    fs::write(watcher.root().join(rel), bytes).expect("external write");
}

fn reported_before_marker(
    watcher: &Watcher,
    rx: &Receiver<WatchMessage>,
    marker: &str,
) -> Vec<WatchEvent> {
    write_elsewhere_in_one_step(watcher, marker, b"m");
    let marker = WatchEvent::Created {
        now: Item::new(Path::new(marker), Kind::File),
    };
    let mut seen = Vec::new();
    while !seen.contains(&marker) {
        seen.extend(next_events(rx).expect("the watcher is running"));
    }
    seen.retain(|event| *event != marker);
    seen
}

#[test]
fn watcher_echo_suppression_silences_own_guarded_saves() {
    let dir = scratch();
    fs::write(dir.path().join("note.md"), b"one").expect("seed note");
    fs::write(dir.path().join("hl1.md"), b"hl-one").expect("seed hl");
    fs::hard_link(dir.path().join("hl1.md"), dir.path().join("hl2.md")).expect("hard link");

    let (watcher, rx) = Watcher::start(dir.path()).expect("start watcher");
    let root = watcher.root().to_path_buf();

    for invalid in ["", "../escape.md", ".git/config", "/abs.md"] {
        assert!(matches!(
            save_new_in_vault(&watcher, Path::new(invalid), b"bad"),
            Err(SaveError::Watcher { source, .. }) if matches!(source.as_ref(), WatchError::NotInVault(_))
        ));
        assert!(matches!(
            save_guarded_in_vault(&watcher, Path::new(invalid), DiskHash::of_bytes(b""), b"bad"),
            Err(SaveError::Watcher { source, .. }) if matches!(source.as_ref(), WatchError::NotInVault(_))
        ));
    }

    let note_read = read_guarded(&root.join("note.md")).expect("read note");
    let saved = save_guarded_in_vault(&watcher, Path::new("note.md"), note_read.disk_hash, b"two")
        .expect("guarded atomic save in vault");
    assert_eq!(saved.strategy, SaveStrategy::Atomic);

    let hl_read = read_guarded(&root.join("hl1.md")).expect("read hl");
    let hl_saved =
        save_guarded_in_vault(&watcher, Path::new("hl1.md"), hl_read.disk_hash, b"hl-two")
            .expect("guarded hard-link save in vault");
    assert_eq!(hl_saved.strategy, SaveStrategy::InPlaceHardLink);

    let created = save_new_in_vault(&watcher, Path::new("created.md"), b"new file")
        .expect("new file in vault");
    assert_eq!(created.strategy, SaveStrategy::CreateNew);

    let everything = Touched {
        rescan: [PathBuf::new()].into(),
        ..Touched::default()
    };
    let reexamined = normalise(
        &mut watcher.shadow_snapshot().expect("shadow"),
        &everything,
        &DiskView::new(&root).expect("view").pass(),
    );
    assert_eq!(
        reexamined.events,
        [],
        "own guarded saves must be on record before any event about them arrives"
    );
    assert_eq!(
        reported_before_marker(&watcher, &rx, "after-own-saves.md"),
        [],
        "own guarded saves must not emit watcher events"
    );

    write_elsewhere_in_one_step(&watcher, "note.md", b"external three");
    let conflict = save_guarded_in_vault(&watcher, Path::new("note.md"), saved.disk_hash, b"stale")
        .expect_err("external edit must conflict");
    assert!(matches!(conflict, SaveError::Conflict(_)));
    assert_eq!(
        reported_before_marker(&watcher, &rx, "after-external-edit.md"),
        [WatchEvent::Changed {
            now: Item::new(Path::new("note.md"), Kind::File)
        }],
        "the external edit must be reported, once, and nothing else"
    );

    drop(watcher);
    while let Some(late) = next_events(&rx) {
        assert_eq!(late, [], "nothing may be reported after the external edit");
    }
}

proptest! {
    #![proptest_config(test_knobs::cases_replaying_failures(256))]

    #[test]
    fn prop_atomic_roundtrip_and_conflict_detection(
        initial in proptest::collection::vec(any::<u8>(), 0..2048),
        updated in proptest::collection::vec(any::<u8>(), 0..2048),
        external in proptest::collection::vec(any::<u8>(), 0..2048),
    ) {
        let dir = scratch();
        let path = dir.path().join("prop.md");
        let created = save_new(&path, &initial).expect("create");
        prop_assert_eq!(created.disk_hash, DiskHash::of_bytes(&initial));

        let loaded = read_guarded(&path).expect("read");
        prop_assert_eq!(&loaded.bytes, &initial);
        prop_assert_eq!(loaded.disk_hash, created.disk_hash);

        let saved = save_guarded(&path, loaded.disk_hash, &updated).expect("save");
        prop_assert_eq!(saved.disk_hash, DiskHash::of_bytes(&updated));
        prop_assert_eq!(fs::read(&path).expect("read updated"), updated.clone());
        prop_assert!(temp_leftovers(dir.path()).is_empty());

        if external != updated {
            fs::write(&path, &external).expect("external");
            let err = save_guarded(&path, saved.disk_hash, &initial)
                .expect_err("external mutation must conflict");
            match err {
                SaveError::Conflict(conflict) => {
                    prop_assert_eq!(conflict.expected, saved.disk_hash);
                    prop_assert_eq!(conflict.actual, DiskHash::of_bytes(&external));
                    prop_assert_eq!(conflict.disk_bytes, external.clone());
                }
                other => prop_assert!(false, "unexpected error: {other:?}"),
            }
            prop_assert_eq!(fs::read(&path).expect("external intact"), external);
        }
    }

    #[test]
    fn prop_bom_toggle_always_changes_hash_and_triggers_conflict(
        body in proptest::collection::vec(any::<u8>(), 0..1024),
        start_with_bom in any::<bool>(),
    ) {
        let mut with_bom = UTF8_BOM.to_vec();
        with_bom.extend_from_slice(&body);
        let (initial, toggled) = if start_with_bom {
            (with_bom, body)
        } else {
            (body, with_bom)
        };
        prop_assert_ne!(DiskHash::of_bytes(&initial), DiskHash::of_bytes(&toggled));

        let dir = scratch();
        let path = dir.path().join("bom.md");
        let created = save_new(&path, &initial).expect("create");
        fs::write(&path, &toggled).expect("toggle bom");
        let err = save_guarded(&path, created.disk_hash, b"local")
            .expect_err("bom toggle must conflict");
        match err {
            SaveError::Conflict(conflict) => {
                prop_assert_eq!(conflict.disk_bytes, toggled);
                prop_assert_eq!(conflict.actual, DiskHash::of_bytes(&fs::read(&path).expect("read")));
            }
            other => prop_assert!(false, "unexpected error: {other:?}"),
        }
    }

    #[test]
    fn prop_hard_link_roundtrip_preserves_inode_and_updates_both_links(
        initial in proptest::collection::vec(any::<u8>(), 0..1024),
        updated in proptest::collection::vec(any::<u8>(), 0..1024),
    ) {
        let dir = scratch();
        let link_a = dir.path().join("a.md");
        let link_b = dir.path().join("b.md");
        fs::write(&link_a, &initial).expect("seed");
        fs::hard_link(&link_a, &link_b).expect("link");
        let orig_ino = fs::symlink_metadata(&link_a).expect("meta").ino();

        let loaded = read_guarded(&link_a).expect("read");
        prop_assert_eq!(loaded.link_count, 2);
        let outcome = save_guarded(&link_a, loaded.disk_hash, &updated).expect("save hard link");
        prop_assert_eq!(outcome.strategy, SaveStrategy::InPlaceHardLink);
        prop_assert_eq!(outcome.disk_hash, DiskHash::of_bytes(&updated));
        prop_assert_eq!(fs::symlink_metadata(&link_a).expect("meta").ino(), orig_ino);
        prop_assert_eq!(fs::symlink_metadata(&link_a).expect("meta").nlink(), 2);
        prop_assert_eq!(fs::read(&link_a).expect("a"), updated.clone());
        prop_assert_eq!(fs::read(&link_b).expect("b"), updated);
    }
}
