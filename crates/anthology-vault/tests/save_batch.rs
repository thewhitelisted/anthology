use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fs::{self, File, Permissions};
use std::io::{self, Write};
use std::os::fd::OwnedFd;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::slice;
use std::thread;
use std::time::{Duration, Instant};

use anthology_vault::disk_guard::{
    DiskHash, NonRegularKind, RestoreError, SaveError, SaveOutcome, SaveStrategy,
    is_temp_file_name, save_guarded, save_guarded_with,
};
use anthology_vault::exclusive_move::move_without_overwriting;
use anthology_vault::save_batch::{Disk, HostDisk, ReadySave, SaveBatch};
use rustix::fs::{CWD, CloneFlags, fclonefileat};

#[path = "support/image.rs"]
mod image;
#[path = "support/scripted_disk.rs"]
mod scripted_disk;

use image::Image;
use scripted_disk::{Call, ScriptedDisk};

const ERRORS: [i32; 5] = [
    libc::ENOSPC,
    libc::EACCES,
    libc::EIO,
    libc::ENOENT,
    libc::EEXIST,
];
const OTHER: &str = "what another app wrote, longer than both of our texts together";

type Placed = Result<SaveOutcome, SaveError>;

struct Scratch(Option<tempfile::TempDir>);

impl Scratch {
    fn path(&self) -> &Path {
        self.0.as_ref().expect("removed only when dropped").path()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let Some(dir) = self.0.take() else {
            return;
        };
        for (program, args) in [
            ("/usr/bin/chflags", &["-R", "nouchg,nouappnd"][..]),
            ("/bin/chmod", &["-R", "-N"][..]),
            ("/bin/chmod", &["-R", "u+rwX"][..]),
        ] {
            let _ = Command::new(program)
                .args(args)
                .arg(dir.path())
                .stderr(Stdio::null())
                .status();
        }
        let removed = dir.close();
        if thread::panicking() {
            return;
        }
        removed.expect("the scratch folder and everything in it are removed");
    }
}

fn scratch() -> Scratch {
    let dir = tempfile::Builder::new()
        .prefix("anthology-batch-")
        .tempdir()
        .expect("temp dir");
    Scratch(Some(dir))
}

#[test]
fn a_scratch_folder_is_removed_with_its_locked_files_also_when_a_test_fails() {
    for fails in [false, true] {
        let mut used = None;
        let outcome = panic::catch_unwind(AssertUnwindSafe(|| {
            let dir = scratch();
            used = Some(dir.path().to_path_buf());
            let folder = dir.path().join("folder");
            fs::create_dir(&folder).expect("folder");
            for (name, flag) in [("locked", "uchg"), ("append-only", "uappnd")] {
                let path = folder.join(name);
                fs::write(&path, name).expect("file");
                chflags(flag, &path);
            }
            let undeletable = folder.join("undeletable");
            fs::write(&undeletable, "text").expect("file");
            chmod(&["+a", "everyone deny delete"], &undeletable);
            chflags("uchg", &folder);
            assert!(fs::remove_dir_all(&folder).is_err());
            assert!(!fails, "a failing test");
        }));
        assert_eq!(outcome.is_err(), fails);
        let used = used.expect("the test ran");
        assert!(!used.exists(), "{} is left behind", used.display());
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Plain,
    Linked,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Old {
    Empty,
    Shorter,
    SameLength,
    Longer,
    MuchLonger,
}

const OLD_TEXTS: [Old; 5] = [
    Old::Empty,
    Old::Shorter,
    Old::SameLength,
    Old::Longer,
    Old::MuchLonger,
];
const _: () = assert!(ERRORS.len() >= OLD_TEXTS.len());
const OLD_TEXTS_AND_BATCH_SIZES: [(Old, usize); 5] = [
    (Old::Empty, 1),
    (Old::Shorter, 2),
    (Old::SameLength, 1),
    (Old::Longer, 2),
    (Old::MuchLonger, 1),
];

fn lines_after(text: &str, len: usize) -> String {
    let mut text = text.to_owned();
    while text.len() < len {
        text += &format!("\nline at {}", text.len());
    }
    text.truncate(len);
    text
}

fn old_text(old: Old, number: usize, new: &str) -> String {
    let text = format!("old text of {number}");
    let padded = |len: usize| format!("{text:.<len$}");
    let (text, expected) = match old {
        Old::Empty => (String::new(), Ordering::Less),
        Old::Shorter => (text, Ordering::Less),
        Old::SameLength => (padded(new.len()), Ordering::Equal),
        Old::Longer => (padded(new.len() + 6), Ordering::Greater),
        Old::MuchLonger => (lines_after(&text, 20_000), Ordering::Greater),
    };
    assert_eq!(text.len().cmp(&new.len()), expected);
    text
}

#[derive(Debug, Clone)]
struct Note {
    kind: Kind,
    path: PathBuf,
    old: String,
    new: String,
}

fn every_batch_of(len: usize) -> Vec<Vec<Kind>> {
    let mut batches = vec![Vec::new()];
    for _ in 0..len {
        batches = batches
            .iter()
            .flat_map(|batch: &Vec<Kind>| {
                [Kind::Plain, Kind::Linked].map(|kind| [batch.as_slice(), &[kind]].concat())
            })
            .collect();
    }
    batches
}

fn seed(dir: &Path, kinds: &[Kind]) -> Vec<Note> {
    seed_over(dir, kinds, Old::Shorter)
}

fn seed_over(dir: &Path, kinds: &[Kind], old: Old) -> Vec<Note> {
    kinds
        .iter()
        .enumerate()
        .map(|(number, &kind)| {
            let path = dir.join(format!("{number}.md"));
            let new = format!("the new and longer text of {number}");
            let old = old_text(old, number, &new);
            fs::write(&path, &old).expect("seed");
            if kind == Kind::Linked {
                fs::hard_link(&path, other_link(&path)).expect("link");
            }
            Note {
                kind,
                path,
                old,
                new,
            }
        })
        .collect()
}

fn other_link(path: &Path) -> PathBuf {
    path.with_extension("link")
}

fn names(dir: &Path) -> BTreeSet<PathBuf> {
    fs::read_dir(dir)
        .expect("list")
        .map(|entry| entry.expect("entry").path())
        .collect()
}

fn leftovers(dir: &Path) -> BTreeSet<PathBuf> {
    names(dir)
        .into_iter()
        .filter(|path| {
            let name = path.file_name().expect("name");
            name.to_string_lossy().contains("anthology-tmp")
        })
        .collect()
}

fn texts(dir: &Path) -> BTreeSet<String> {
    names(dir)
        .iter()
        .filter(|path| path.is_file())
        .map(|path| fs::read_to_string(path).expect("text"))
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AfterFailedPrepare {
    GiveUp,
    KeepTheOthers,
}

fn run<D: Disk>(disk: &D, notes: &[Note], policy: AfterFailedPrepare) -> Vec<Option<Placed>> {
    let mut results: Vec<Option<Placed>> = notes.iter().map(|_| None).collect();
    let mut batch = SaveBatch::new(disk);
    let mut prepared = Vec::new();
    for (number, note) in notes.iter().enumerate() {
        let expected = DiskHash::of_bytes(note.old.as_bytes());
        match batch.prepare(&note.path, expected, note.new.as_bytes()) {
            Ok(()) => prepared.push(number),
            Err(error) => {
                results[number] = Some(Err(error));
                if policy == AfterFailedPrepare::GiveUp {
                    return results;
                }
            }
        }
    }
    if let Ok(saves) = batch.flush() {
        assert_eq!(saves.len(), prepared.len());
        for (number, save) in prepared.into_iter().zip(saves) {
            assert_eq!(save.path(), notes[number].path);
            results[number] = Some(save.put_in_place());
        }
    }
    results
}

fn trace(kinds: &[Kind]) -> Vec<Call> {
    let dir = scratch();
    let notes = seed(dir.path(), kinds);
    let disk = ScriptedDisk::new(|_, _| Ok(()));
    let results = run(&disk, &notes, AfterFailedPrepare::GiveUp);
    for (note, result) in notes.iter().zip(&results) {
        let outcome = result.as_ref().expect("placed").as_ref().expect("saved");
        let strategy = match note.kind {
            Kind::Plain => SaveStrategy::Atomic,
            Kind::Linked => SaveStrategy::InPlaceHardLink,
        };
        assert_eq!(outcome.strategy, strategy);
        assert_eq!(outcome.disk_hash, DiskHash::of_bytes(note.new.as_bytes()));
        assert!(outcome.warnings.is_empty());
        assert_eq!(fs::read_to_string(&note.path).expect("note"), note.new);
    }
    assert_eq!(leftovers(dir.path()), BTreeSet::new());
    disk.into_calls()
}

fn check_after_faults(
    notes: &[Note],
    results: &[Option<Placed>],
    failed_removals: &BTreeSet<PathBuf>,
    case: &str,
) {
    for (note, result) in notes.iter().zip(results) {
        let text = fs::read_to_string(&note.path).expect("note");
        match result {
            Some(Ok(outcome)) => {
                assert_eq!(text, note.new, "{case}");
                assert_eq!(outcome.disk_hash, DiskHash::of_bytes(text.as_bytes()));
            }
            Some(Err(SaveError::NotRestored(failure))) => {
                assert_eq!(note.kind, Kind::Linked, "{case}");
                assert_eq!(failure.old_text, note.old.as_bytes(), "{case}");
                assert_eq!(failure.path, note.path, "{case}");
                assert!(matches!(failure.reason, RestoreError::Io(_)), "{case}");
            }
            Some(Err(_)) | None => assert_eq!(text, note.old, "{case}"),
        }
        if note.kind == Kind::Linked {
            let other = fs::read_to_string(other_link(&note.path)).expect("link");
            assert_eq!(other, text, "{case}");
        }
    }
    let dir = notes.first().and_then(|note| note.path.parent());
    if let Some(dir) = dir {
        assert_eq!(&leftovers(dir), failed_removals, "{case}");
    }
}

fn is_not_restored(result: &Option<Placed>) -> bool {
    matches!(result, Some(Err(SaveError::NotRestored(_))))
}

fn run_with_faults(
    old: Old,
    kinds: &[Kind],
    policy: AfterFailedPrepare,
    errno: i32,
    fails: impl Fn(usize) -> bool,
    case: &str,
) -> (Vec<Option<Placed>>, Vec<Call>) {
    let dir = scratch();
    let notes = seed_over(dir.path(), kinds, old);
    let failed_removals = RefCell::new(BTreeSet::new());
    let disk = ScriptedDisk::new(|number, call| {
        if !fails(number) {
            return Ok(());
        }
        if let Call::Remove(path) = call {
            failed_removals.borrow_mut().insert(path.clone());
        }
        Err(io::Error::from_raw_os_error(errno))
    });
    let results = run(&disk, &notes, policy);
    let calls = disk.into_calls();
    check_after_faults(&notes, &results, &failed_removals.borrow(), case);
    (results, calls)
}

fn errors_and_old_texts(batch: usize) -> Vec<(i32, Old)> {
    if batch > 1 {
        let each_at_least_once = ERRORS.into_iter().zip(OLD_TEXTS.into_iter().cycle());
        return each_at_least_once.collect();
    }
    ERRORS
        .into_iter()
        .flat_map(|errno| OLD_TEXTS.map(|old| (errno, old)))
        .collect()
}

#[test]
fn each_disk_call_failing_in_turn_leaves_the_old_or_the_new_text_and_no_temporary_file() {
    let mut runs = 0;
    for len in 0..=3 {
        for kinds in every_batch_of(len) {
            let calls = trace(&kinds);
            for (number, call) in calls.iter().enumerate() {
                for (errno, old) in errors_and_old_texts(len) {
                    for policy in [
                        AfterFailedPrepare::GiveUp,
                        AfterFailedPrepare::KeepTheOthers,
                    ] {
                        let case = format!(
                            "{old:?} {kinds:?} {policy:?}: {number} {call:?} fails {errno}"
                        );
                        let fails = |n| n == number;
                        let (results, _) =
                            run_with_faults(old, &kinds, policy, errno, fails, &case);
                        runs += 1;
                        let saved = results.iter().filter(|r| matches!(r, Some(Ok(_)))).count();
                        let harmless = match call {
                            Call::CopyMetadata | Call::SetModified | Call::FileSystem => true,
                            Call::CreateNew(_) => errno == libc::EEXIST,
                            Call::Stat => number > 0 && calls[number - 1] == Call::FullFlush,
                            _ => false,
                        };
                        let batch_flush = *call == Call::FullFlush
                            && calls[..number].contains(&Call::Fsync)
                            && !calls[..number].contains(&Call::FullFlush)
                            && !calls[..number].contains(&Call::Empty);
                        match (harmless, batch_flush, policy) {
                            (true, _, _) => assert_eq!(saved, len, "{case}"),
                            (_, true, _) => assert_eq!(saved, 0, "{case}"),
                            (_, _, AfterFailedPrepare::KeepTheOthers) => {
                                assert_eq!(saved, len - 1, "{case}");
                            }
                            (_, _, AfterFailedPrepare::GiveUp) => {
                                assert!(saved < len, "{case}");
                            }
                        }
                        assert!(!results.iter().any(is_not_restored), "{case}");
                    }
                }
            }
        }
    }
    assert!(runs > 3000, "{runs}");
}

#[test]
fn a_second_failure_leaves_at_most_the_temporary_file_that_could_not_be_deleted() {
    for (old, largest_batch) in OLD_TEXTS_AND_BATCH_SIZES {
        let (mut kept_files, mut not_restored) = (0, 0);
        for len in 1..=largest_batch {
            for kinds in every_batch_of(len) {
                for first in 0..trace(&kinds).len() {
                    let run = |fails: &dyn Fn(usize) -> bool, case: &str| {
                        let policy = AfterFailedPrepare::KeepTheOthers;
                        run_with_faults(old, &kinds, policy, libc::EIO, fails, case)
                    };
                    let (_, calls) = run(&|n| n == first, "first");
                    for second in first + 1..calls.len() {
                        let case =
                            format!("{old:?} {kinds:?}: {first} and {second} fail of {calls:?}");
                        let (results, calls) = run(&|n| n == first || n == second, &case);
                        kept_files += usize::from(matches!(calls[second], Call::Remove(_)));
                        not_restored += results.iter().filter(|r| is_not_restored(r)).count();
                    }
                    let case = format!("{old:?} {kinds:?}: everything fails from {first}");
                    run(&|n| n >= first, &case);
                }
            }
        }
        assert!(kept_files > 0 && not_restored > 0, "{old:?}");
    }
}

#[test]
fn a_failed_call_is_reported_with_its_path_and_reason() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Plain]);
    let path = &notes[0].path;
    let fail = |wanted: fn(&Call) -> bool| {
        let disk = ScriptedDisk::new(move |_, call| {
            if wanted(call) {
                Err(io::Error::from_raw_os_error(libc::ENOSPC))
            } else {
                Ok(())
            }
        });
        let expected = DiskHash::of_bytes(notes[0].old.as_bytes());
        let mut batch = SaveBatch::new(&disk);
        batch.prepare(path, expected, notes[0].new.as_bytes())?;
        let saves = batch.flush()?;
        assert_eq!(saves.len(), 1);
        saves.into_iter().try_for_each(|save| {
            save.put_in_place()?;
            Ok(())
        })
    };
    let reported = |result: Result<(), SaveError>| match result {
        Err(SaveError::Io { path, source }) => (path, source.raw_os_error()),
        other => panic!("{other:?}"),
    };
    let full = Some(libc::ENOSPC);
    let is_temp = |path: &Path| is_temp_file_name(path.file_name().expect("name"));
    assert_eq!(
        reported(fail(|call| matches!(call, Call::CreateNew(_)))),
        (path.clone(), full)
    );
    assert_eq!(
        reported(fail(|call| matches!(call, Call::Rename(..)))),
        (path.clone(), full)
    );
    for wanted in [
        (|call| *call == Call::Write) as fn(&Call) -> bool,
        |call| *call == Call::Fsync,
        |call| *call == Call::FullFlush,
    ] {
        let (temp, errno) = reported(fail(wanted));
        assert!(is_temp(&temp) && errno == full, "{temp:?} {errno:?}");
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Meddling {
    Edit,
    SafeSave,
    Delete,
    Rename,
    RenameAndReplace,
    Symlink,
    Folder,
}

const MEDDLING: [Meddling; 7] = [
    Meddling::Edit,
    Meddling::SafeSave,
    Meddling::Delete,
    Meddling::Rename,
    Meddling::RenameAndReplace,
    Meddling::Symlink,
    Meddling::Folder,
];

fn meddle(path: &Path, meddling: Meddling) {
    let aside = path.with_extension("aside");
    match meddling {
        Meddling::Edit => fs::write(path, OTHER).expect("edit"),
        Meddling::SafeSave => {
            let theirs = path.with_extension("theirs");
            fs::write(&theirs, OTHER).expect("their temporary file");
            fs::rename(&theirs, path).expect("safe save");
        }
        Meddling::Delete => fs::remove_file(path).expect("delete"),
        Meddling::Rename => fs::rename(path, aside).expect("rename"),
        Meddling::RenameAndReplace => {
            fs::rename(path, aside).expect("rename");
            fs::write(path, OTHER).expect("new file");
        }
        Meddling::Symlink => {
            fs::remove_file(path).expect("delete");
            symlink("elsewhere.md", path).expect("symlink");
        }
        Meddling::Folder => {
            fs::remove_file(path).expect("delete");
            fs::create_dir(path).expect("folder");
        }
    }
}

#[derive(Debug)]
struct Window {
    opened: usize,
    read: usize,
    done: usize,
}

fn final_check(calls: &[Call], note: &Note) -> Window {
    let is_note = |path: &Path| path.file_name() == note.path.file_name();
    let opened = calls
        .iter()
        .rposition(|call| match call {
            Call::Open(path) => note.kind == Kind::Plain && is_note(path),
            Call::OpenForUpdate(path) => is_note(path),
            _ => false,
        })
        .expect("the note is opened");
    let next = |wanted: fn(&Call) -> bool| {
        opened + calls[opened..].iter().position(wanted).expect("a call")
    };
    Window {
        opened,
        read: next(|call| *call == Call::Read),
        done: match note.kind {
            Kind::Plain => next(is_rename),
            Kind::Linked => next(|call| *call == Call::Write),
        },
    }
}

fn is_refused(placed: &Placed, meddling: Meddling) -> bool {
    match (meddling, placed) {
        (
            Meddling::Edit | Meddling::SafeSave | Meddling::RenameAndReplace,
            Err(SaveError::Conflict(conflict)),
        ) => conflict.disk_bytes == OTHER.as_bytes(),
        (Meddling::Delete | Meddling::Rename, Err(SaveError::NotFound { .. })) => true,
        (Meddling::Symlink, Err(SaveError::NotRegularFile { kind, .. })) => {
            *kind == NonRegularKind::Symlink
        }
        (Meddling::Folder, Err(SaveError::NotRegularFile { kind, .. })) => {
            *kind == NonRegularKind::Directory
        }
        _ => false,
    }
}

fn is_as_the_other_app_left_it(path: &Path, meddling: Meddling) -> bool {
    match (meddling, fs::symlink_metadata(path)) {
        (Meddling::Delete | Meddling::Rename, found) => found.is_err(),
        (Meddling::Symlink, found) => found.expect("note").is_symlink(),
        (Meddling::Folder, found) => found.expect("note").is_dir(),
        (_, found) => {
            found.expect("note").is_file() && fs::read(path).expect("note") == OTHER.as_bytes()
        }
    }
}

fn check_meddling(
    old: Old,
    kinds: &[Kind],
    calls: &[Call],
    victim: usize,
    meddling: Meddling,
    number: usize,
) -> bool {
    let dir = scratch();
    let notes = seed_over(dir.path(), kinds, old);
    let note = &notes[victim];
    let disk = ScriptedDisk::new(|n, _| {
        if n == number {
            meddle(&note.path, meddling);
        }
        Ok(())
    });
    let results = one_batch(&disk, &notes);
    let call = &calls[number];
    let case = format!("{old:?} {kinds:?}: {meddling:?} of {victim} before {number} {call:?}");

    let window = final_check(calls, note);
    let placed = &results[victim];
    if number <= window.opened {
        let unlinks = matches!(
            meddling,
            Meddling::SafeSave | Meddling::Symlink | Meddling::Folder
        );
        let seen_as_deleted =
            unlinks && *call == Call::Stat && matches!(placed, Err(SaveError::NotFound { .. }));
        assert!(
            is_refused(placed, meddling) || seen_as_deleted,
            "{case}: {placed:?}"
        );
        assert!(is_as_the_other_app_left_it(&note.path, meddling), "{case}");
    }
    if matches!(meddling, Meddling::Rename | Meddling::RenameAndReplace) {
        let aside = fs::read_to_string(note.path.with_extension("aside"));
        let aside = aside.expect("the file renamed by the other app");
        assert!(aside == note.old || aside == note.new, "{case}: {aside}");
    }
    if meddling == Meddling::Folder {
        assert!(note.path.is_dir(), "{case}");
    }
    for (other, result) in notes.iter().zip(&results) {
        if other.path != note.path {
            assert!(result.is_ok(), "{case}: {result:?}");
            let text = fs::read_to_string(&other.path).expect("other note");
            assert_eq!(text, other.new, "{case}");
        }
    }
    assert_eq!(leftovers(dir.path()), BTreeSet::new(), "{case}");

    let wrote_text = matches!(
        meddling,
        Meddling::Edit | Meddling::SafeSave | Meddling::RenameAndReplace
    );
    let lost = wrote_text && !texts(dir.path()).contains(OTHER);
    if lost {
        let gap_begins = match (note.kind, meddling) {
            (_, Meddling::Edit) => window.read,
            (Kind::Plain, Meddling::SafeSave) => window.opened + 1,
            (Kind::Plain, _) => window.opened,
            (Kind::Linked, _) => window.done,
        };
        assert!(number > gap_begins && number <= window.done, "{case}: lost");
    }
    lost
}

#[test]
fn another_app_between_any_two_calls_loses_text_only_in_the_gap_that_cannot_be_closed() {
    use Kind::{Linked, Plain};
    use Meddling::{Edit, RenameAndReplace, SafeSave};
    let known_gap = [
        (Plain, Edit, false),
        (Plain, SafeSave, true),
        (Plain, SafeSave, false),
        (Plain, RenameAndReplace, false),
        (Plain, RenameAndReplace, true),
        (Plain, RenameAndReplace, false),
        (Linked, Edit, false),
        (Linked, Edit, false),
    ];
    for (old, largest_batch) in OLD_TEXTS_AND_BATCH_SIZES {
        let mut lost = Vec::new();
        for len in 1..=largest_batch {
            for kinds in every_batch_of(len) {
                let calls = trace(&kinds);
                for victim in 0..len {
                    for meddling in MEDDLING {
                        for number in 0..calls.len() {
                            let is_lost =
                                check_meddling(old, &kinds, &calls, victim, meddling, number);
                            if is_lost && len == 1 {
                                lost.push((kinds[victim], meddling, calls[number] == Call::Read));
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(lost, known_gap, "{old:?}");
    }
}

fn gap_with_a_failure(
    calls: &[Call],
    failing: usize,
    note: &Note,
    meddling: Meddling,
    number: usize,
) -> bool {
    match note.kind {
        Kind::Linked => {
            meddling == Meddling::Edit && matches!(calls[number], Call::Empty | Call::Write)
        }
        Kind::Plain => {
            let replaced = calls.iter().position(is_rename);
            replaced.is_some_and(|done| {
                let window = final_check(calls, note);
                done != failing && number > window.opened && number <= done
            })
        }
    }
}

#[test]
fn another_app_around_a_failing_call_loses_text_only_in_the_gap_that_cannot_be_closed() {
    for old in OLD_TEXTS {
        check_another_app_around_a_failing_call(old);
    }
}

fn check_another_app_around_a_failing_call(old: Old) {
    let failure = |number, failing| match number == failing {
        true => Err(io::Error::from_raw_os_error(libc::EIO)),
        false => Ok(()),
    };
    let (mut runs, mut overtaken) = (0, 0);
    let mut lost_while_restoring = BTreeSet::new();
    for kind in [Kind::Plain, Kind::Linked] {
        for failing in 0..trace(&[kind]).len() {
            let policy = AfterFailedPrepare::KeepTheOthers;
            let fails = |n| n == failing;
            let (_, calls) = run_with_faults(old, &[kind], policy, libc::EIO, fails, "alone");
            let writes_in_place = positions(&calls, |call| *call == Call::Empty);
            let check = (failing..calls.len()).find(|n| calls[*n] == Call::Read);
            for number in 0..calls.len() {
                for meddling in MEDDLING {
                    for through_other_link in [false, true] {
                        if through_other_link && kind == Kind::Plain {
                            continue;
                        }
                        runs += 1;
                        let dir = scratch();
                        let notes = seed_over(dir.path(), &[kind], old);
                        let note = &notes[0];
                        let target = match through_other_link {
                            true => other_link(&note.path),
                            false => note.path.clone(),
                        };
                        let kept = RefCell::new(BTreeSet::new());
                        let disk = ScriptedDisk::new(|n, call| {
                            if n == number {
                                meddle(&target, meddling);
                            }
                            if let (true, Call::Remove(path)) = (n == failing, call) {
                                kept.borrow_mut().insert(path.clone());
                            }
                            failure(n, failing)
                        });
                        let results = run(&disk, &notes, policy);
                        let case = format!(
                            "{old:?} {kind:?}: {meddling:?} (other link: {through_other_link}) \
                             before {number}, {failing} fails, of {calls:?}: {results:?}"
                        );
                        assert_eq!(leftovers(dir.path()), kept.take(), "{case}");
                        if let Some(Err(SaveError::NotRestored(failure))) = &results[0] {
                            assert_eq!(failure.old_text, note.old.as_bytes(), "{case}");
                        }

                        let writes_text = matches!(
                            meddling,
                            Meddling::Edit | Meddling::SafeSave | Meddling::RenameAndReplace
                        );
                        if writes_text && !texts(dir.path()).contains(OTHER) {
                            let gap = gap_with_a_failure(&calls, failing, note, meddling, number);
                            assert!(gap, "{case}");
                            if number > failing && kind == Kind::Linked {
                                let around = (calls[failing].clone(), calls[number].clone());
                                lost_while_restoring.insert(format!("{around:?}"));
                            }
                        }

                        let after_our_write = writes_in_place.first().is_some_and(|empty| {
                            failing > *empty
                                && number > empty + 1
                                && check.is_some_and(|check| number <= check)
                        });
                        if after_our_write && meddling == Meddling::Edit {
                            overtaken += 1;
                            let Some(Err(SaveError::NotRestored(failure))) = &results[0] else {
                                panic!("{case}");
                            };
                            assert!(
                                matches!(failure.reason, RestoreError::ChangedMeanwhile),
                                "{case}"
                            );
                            assert_eq!(failure.source.raw_os_error(), Some(libc::EIO), "{case}");
                            assert_eq!(fs::read_to_string(&target).expect("note"), OTHER);
                        }
                    }
                }
            }
        }
    }
    assert!(runs > 2000 && overtaken == 6, "{runs} {overtaken}");
    let while_emptying = ["(FullFlush, Empty)", "(Write, Empty)"];
    let while_writing = ["(FullFlush, Write)", "(Write, Write)"];
    let known_gap = match old {
        Old::Empty => while_emptying.to_vec(),
        Old::Shorter | Old::SameLength | Old::Longer | Old::MuchLonger => {
            [while_emptying, while_writing].concat()
        }
    };
    let known_gap = known_gap.into_iter().map(str::to_owned).collect();
    assert_eq!(lost_while_restoring, known_gap, "{old:?}");
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Fault {
    Nothing,
    WriteOfNothing,
    WriteOfHalf,
    Flush,
}

struct TwoSteps {
    note: Note,
    placed: Placed,
    calls: Vec<Call>,
    at_the_second_check: Option<String>,
    text: String,
}

fn save_in_two_steps(
    kind: Kind,
    old: Old,
    fault: Fault,
    empties: usize,
    writes: usize,
    theirs: &str,
) -> TwoSteps {
    let dir = scratch();
    let notes = seed_over(dir.path(), &[kind], old);
    let path = &notes[0].path;
    let target = match kind {
        Kind::Plain => path.clone(),
        Kind::Linked => other_link(path),
    };
    let emptied = RefCell::new(None);
    let step = |number| {
        if number == empties {
            emptied.replace(Some(File::create(&target).expect("they empty it")));
        }
        if number == writes {
            let mut file = emptied.take().expect("they emptied it");
            file.write_all(theirs.as_bytes()).expect("they write");
        }
    };
    let faulty_call = match fault {
        Fault::Nothing => None,
        Fault::WriteOfNothing | Fault::WriteOfHalf => Some(Call::Write),
        Fault::Flush => Some(Call::FullFlush),
    };
    let failed = Cell::new(false);
    let (mut emptied_by_us, mut at_the_second_check) = (0, None);
    let disk = ScriptedDisk::new(|number, call| {
        step(number);
        emptied_by_us += usize::from(*call == Call::Empty);
        if emptied_by_us == 2 && *call == Call::Read {
            at_the_second_check = Some(fs::read_to_string(path).expect("note"));
        }
        if Some(call) == faulty_call.as_ref() && !failed.replace(true) {
            return Err(io::Error::from_raw_os_error(libc::ENOSPC));
        }
        Ok(())
    });
    if fault == Fault::WriteOfNothing {
        disk.written_by_a_failing_write.set(|_| 0);
    }
    let placed = one_batch(&disk, &notes).remove(0);
    let calls = disk.into_calls();
    (calls.len()..=writes).for_each(step);
    let text = fs::read_to_string(path).expect("note");
    if kind == Kind::Linked {
        assert_eq!(fs::read_to_string(&target).expect("link"), text);
    }
    assert_eq!(leftovers(dir.path()), BTreeSet::new());
    TwoSteps {
        note: notes[0].clone(),
        placed,
        calls,
        at_the_second_check,
        text,
    }
}

fn moment(calls: &[Call], number: usize) -> String {
    let name = |call: &Call| {
        let debug = format!("{call:?}");
        debug.split('(').next().expect("a name").to_owned()
    };
    let Some(call) = calls.get(number) else {
        return "the end".to_owned();
    };
    let opened = calls
        .iter()
        .rposition(|call| matches!(call, Call::Open(_) | Call::OpenForUpdate(_)))
        .expect("the note is opened");
    let checked = calls[opened..].iter().position(|call| *call == Call::Read);
    if checked.is_none_or(|checked| number <= opened + checked) {
        return UP_TO_THE_CHECK.to_owned();
    }
    let since = &calls[opened..=number];
    let times = since.iter().filter(|c| name(c) == name(call)).count();
    format!("{} {times}", name(call))
}

const UP_TO_THE_CHECK: &str = "the check or an earlier call";

type KnownGap = (
    Kind,
    Fault,
    &'static [&'static str],
    &'static [&'static str],
);

const KNOWN_GAPS: [KnownGap; 5] = [
    (
        Kind::Plain,
        Fault::Nothing,
        &["Rename 1"],
        &["Rename 1", "the end"],
    ),
    (
        Kind::Linked,
        Fault::Nothing,
        &["Empty 1", "Write 1"],
        &["Empty 1", "Write 1", "FullFlush 1", "Stat 2", "the end"],
    ),
    (
        Kind::Linked,
        Fault::WriteOfNothing,
        &["Empty 1", "Write 1", "Read 2", "Empty 2", "Write 2"],
        &["Empty 1", "Empty 2", "Write 2", "the end"],
    ),
    (
        Kind::Linked,
        Fault::WriteOfHalf,
        &["Empty 1", "Write 1", "Empty 2", "Write 2"],
        &["Empty 1", "Write 1", "Empty 2", "Write 2", "the end"],
    ),
    (
        Kind::Linked,
        Fault::Flush,
        &["Empty 1", "Write 1", "Empty 2", "Write 2"],
        &["Empty 1", "Write 1", "Empty 2", "Write 2", "the end"],
    ),
];

const KNOWN_GAPS_OF_AN_EMPTY_NOTE: [KnownGap; 5] = [
    (
        Kind::Plain,
        Fault::Nothing,
        &[UP_TO_THE_CHECK, "Rename 1"],
        &["Rename 1", "the end"],
    ),
    (
        Kind::Linked,
        Fault::Nothing,
        &[UP_TO_THE_CHECK, "Empty 1", "Write 1"],
        &["Empty 1", "Write 1", "FullFlush 1", "Stat 2", "the end"],
    ),
    (
        Kind::Linked,
        Fault::WriteOfNothing,
        &[UP_TO_THE_CHECK, "Empty 1", "Write 1", "Read 2", "Empty 2"],
        &["Empty 1", "Empty 2"],
    ),
    (
        Kind::Linked,
        Fault::WriteOfHalf,
        &[UP_TO_THE_CHECK, "Empty 1", "Write 1", "Empty 2"],
        &["Empty 1", "Write 1", "Empty 2"],
    ),
    (
        Kind::Linked,
        Fault::Flush,
        &[UP_TO_THE_CHECK, "Empty 1", "Write 1", "Empty 2"],
        &["Empty 1", "Write 1", "Empty 2"],
    ),
];

#[test]
fn another_app_that_saves_in_two_steps_is_damaged_unnoticed_only_in_the_known_gaps() {
    for old in OLD_TEXTS {
        let known_gaps = match old {
            Old::Empty => KNOWN_GAPS_OF_AN_EMPTY_NOTE,
            Old::Shorter | Old::SameLength | Old::Longer | Old::MuchLonger => KNOWN_GAPS,
        };
        check_two_steps(old, known_gaps);
    }
}

fn check_two_steps(old: Old, known_gaps: [KnownGap; 5]) {
    const THEIRS: &str = "theirs";
    const MORE_THAN_ALL_CALLS: usize = 20;
    let mut looks_like_our_text = 0;
    for (kind, fault, emptied_before, written_before) in known_gaps {
        let mut unnoticed = BTreeSet::new();
        let mut in_gap = BTreeSet::new();
        for theirs in [THEIRS, OTHER, "", "the new", "old text"] {
            for empties in 0..=MORE_THAN_ALL_CALLS {
                for writes in empties..=MORE_THAN_ALL_CALLS {
                    let TwoSteps {
                        note,
                        placed,
                        calls,
                        at_the_second_check,
                        text,
                    } = save_in_two_steps(kind, old, fault, empties, writes, theirs);
                    if writes > calls.len() && writes > empties {
                        break;
                    }
                    assert!(calls.len() < MORE_THAN_ALL_CALLS, "{calls:?}");
                    let emptied = moment(&calls, empties);
                    let written = moment(&calls, writes);
                    let case = format!(
                        "{old:?} {kind:?} {fault:?}: emptied before {emptied}, {theirs:?} written \
                         before {written}: {text:?} {placed:?}"
                    );
                    match &placed {
                        Ok(_) => assert_eq!(fault, Fault::Nothing, "{case}"),
                        Err(SaveError::Conflict(_)) => assert_eq!(text, theirs, "{case}"),
                        Err(SaveError::NotRestored(failure)) => {
                            assert_eq!(failure.old_text, note.old.as_bytes(), "{case}");
                            assert_eq!(failure.source.raw_os_error(), Some(libc::ENOSPC));
                            let changed = matches!(failure.reason, RestoreError::ChangedMeanwhile);
                            assert!(changed, "{case}");
                            assert_ne!(at_the_second_check.as_ref(), Some(&note.old), "{case}");
                            continue;
                        }
                        Err(SaveError::Io { source, .. }) => {
                            assert_eq!(source.raw_os_error(), Some(libc::ENOSPC), "{case}");
                            assert_eq!(at_the_second_check.as_ref(), Some(&note.old), "{case}");
                            let rest = note.old.get(theirs.len()..).unwrap_or_default();
                            let over_the_old_text = format!("{theirs}{rest}");
                            let expected = [theirs, &note.old, &over_the_old_text];
                            assert!(expected.contains(&text.as_str()), "{case}");
                        }
                        Err(_) => panic!("{case}"),
                    }
                    let is_known = emptied_before.contains(&emptied.as_str())
                        && written_before.contains(&written.as_str());
                    if is_known && theirs == THEIRS {
                        in_gap.insert((emptied.clone(), written.clone()));
                    }
                    if text == theirs {
                        continue;
                    }
                    if theirs == THEIRS {
                        unnoticed.insert((emptied, written));
                    } else if !is_known {
                        let same_start = [&note.old, &note.new]
                            .iter()
                            .any(|ours| ours.starts_with(theirs));
                        let known = emptied_before.contains(&emptied.as_str()) && same_start;
                        assert!(known, "{case}");
                        looks_like_our_text += 1;
                    }
                }
            }
        }
        assert_eq!(unnoticed, in_gap, "{old:?} {kind:?} {fault:?}");
        for moment in emptied_before {
            assert!(unnoticed.iter().any(|(m, _)| m == moment), "{moment}");
        }
        for moment in written_before {
            assert!(unnoticed.iter().any(|(_, m)| m == moment), "{moment}");
        }
    }
    assert!(looks_like_our_text > 0, "{old:?}");
}

#[test]
fn the_error_carries_the_old_text_if_every_link_of_the_note_disappears_while_it_is_written() {
    for old in OLD_TEXTS {
        for (failing, calls_to_try) in [(Call::Write, 7), (Call::FullFlush, 8)] {
            check_disappearing_links(old, &failing, calls_to_try);
        }
    }
}

fn check_disappearing_links(old: Old, failing: &Call, calls_to_try: usize) {
    let policy = AfterFailedPrepare::KeepTheOthers;
    let first = trace(&[Kind::Linked])
        .iter()
        .position(|call| call == failing)
        .expect("the call that fails");
    let fails = |number| number == first;
    let (_, calls) = run_with_faults(old, &[Kind::Linked], policy, libc::EIO, fails, "alone");
    let emptied = calls.iter().position(|call| *call == Call::Empty);
    let flushed_again = calls.iter().rposition(|call| *call == Call::FullFlush);
    let moments = emptied.expect("emptied")..=flushed_again.expect("flushed") + 1;
    assert_eq!(moments.clone().count(), calls_to_try, "{calls:?}");
    for number in moments {
        for every_link in [true, false] {
            let case = format!(
                "{old:?}: {failing:?} fails, every link deleted: {every_link}, before {number} of \
                 {calls:?}"
            );
            let dir = scratch();
            let notes = seed_over(dir.path(), &[Kind::Linked], old);
            let note = &notes[0];
            let deleted = Cell::new(false);
            let disk = ScriptedDisk::new(|n, _| {
                if n == number {
                    deleted.set(true);
                    fs::remove_file(&note.path).expect("delete");
                    if every_link {
                        fs::remove_file(other_link(&note.path)).expect("delete");
                    }
                }
                match fails(n) {
                    true => Err(io::Error::from_raw_os_error(libc::EIO)),
                    false => Ok(()),
                }
            });
            let error = one_batch(&disk, &notes).remove(0).expect_err("it failed");
            assert!(deleted.get(), "{case}");
            match (every_link, &error) {
                (true, SaveError::NotRestored(failure)) => {
                    assert!(matches!(failure.reason, RestoreError::Deleted), "{case}");
                    assert_eq!(failure.old_text, note.old.as_bytes(), "{case}");
                    assert_eq!(
                        error.to_string(),
                        format!(
                            "{} could not be written (Input/output error (os error 5)), and its \
                             old text was not put back (the note was deleted)",
                            note.path.display()
                        )
                    );
                    assert_eq!(names(dir.path()), BTreeSet::new(), "{case}");
                }
                (false, SaveError::Io { .. }) => {
                    let text = fs::read_to_string(other_link(&note.path)).expect("link");
                    assert_eq!(text, note.old, "{case}");
                }
                _ => panic!("{case}: {error:?}"),
            }
        }
    }
}

#[test]
fn an_old_text_that_is_put_back_gets_its_own_full_flush_and_is_checked_after_it() {
    for failing in [Call::Write, Call::FullFlush] {
        let calls = trace(&[Kind::Linked]);
        let number = calls.iter().position(|call| *call == failing);
        let fails = |n| Some(n) == number;
        let policy = AfterFailedPrepare::KeepTheOthers;
        let (_, calls) = run_with_faults(
            Old::Shorter,
            &[Kind::Linked],
            policy,
            libc::EIO,
            fails,
            "one",
        );
        let restoring = [
            failing,
            Call::Read,
            Call::Empty,
            Call::Write,
            Call::FullFlush,
            Call::Stat,
            Call::Read,
        ];
        assert!(calls.ends_with(&restoring), "{calls:?}");
    }
}

#[test]
fn the_old_text_is_put_back_only_over_exactly_what_anthology_wrote() {
    for old in OLD_TEXTS {
        let old_text = old_text(old, 0, "the new and longer text of 0");
        for (failing_call, theirs) in [
            (Call::Write, ""),
            (Call::Write, "the new"),
            (Call::Write, "the new and longer text of 0"),
            (Call::Write, "as long as our"),
            (Call::FullFlush, ""),
            (Call::FullFlush, "as long as all that we wrote"),
            (Call::FullFlush, "the new and longer text of"),
            (Call::FullFlush, "the new and longer text of 0 and more"),
            (Call::FullFlush, &old_text),
        ] {
            check_not_put_back(old, &failing_call, theirs);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LastChange {
    Append,
    MiddleByte,
}

fn change_before_the_last_look(path: &Path, change: LastChange) -> Vec<u8> {
    let mut text = fs::read(path).expect("note");
    match change {
        LastChange::Append => text.extend_from_slice(b" and what another app added"),
        LastChange::MiddleByte => {
            let middle = text.len() / 2;
            text[middle] = if text[middle] == b'#' { b'%' } else { b'#' };
        }
    }
    fs::write(other_link(path), &text).expect("another app");
    text
}

#[test]
fn a_put_back_text_that_another_app_changes_before_the_last_look_is_reported() {
    let changes = [LastChange::Append, LastChange::MiddleByte];
    let cases = OLD_TEXTS
        .into_iter()
        .flat_map(|old| changes.map(|change| (old, change)))
        .filter(|&case| case != (Old::Empty, LastChange::MiddleByte));
    for (old, change) in cases {
        let case = format!("{old:?} {change:?}");
        let dir = scratch();
        let notes = seed_over(dir.path(), &[Kind::Linked], old);
        let path = &notes[0].path;
        let failed = Cell::new(false);
        let reads_after_the_failure = Cell::new(0);
        let theirs = RefCell::new(None);
        let disk = ScriptedDisk::new(|_, call| {
            if failed.get() && *call == Call::Read {
                reads_after_the_failure.set(reads_after_the_failure.get() + 1);
                if reads_after_the_failure.get() == 2 {
                    *theirs.borrow_mut() = Some(change_before_the_last_look(path, change));
                }
            }
            if *call == Call::Write && !failed.get() {
                failed.set(true);
                return Err(io::Error::from_raw_os_error(libc::EIO));
            }
            Ok(())
        });
        let error = one_batch(&disk, &notes).remove(0).expect_err("it failed");
        let SaveError::NotRestored(failure) = &error else {
            panic!("{case}: {error:?}");
        };
        let changed = matches!(failure.reason, RestoreError::ChangedMeanwhile);
        assert!(changed, "{case}: {error:?}");
        assert_eq!(failure.old_text, notes[0].old.as_bytes(), "{case}");
        let restoring = [
            Call::Write,
            Call::Read,
            Call::Empty,
            Call::Write,
            Call::FullFlush,
            Call::Stat,
            Call::Read,
        ];
        assert!(disk.into_calls().ends_with(&restoring), "{case}");
        let theirs = theirs.into_inner().expect("the other app changed the note");
        assert_eq!(fs::read(path).expect("note"), theirs, "{case}");
    }
}

fn check_not_put_back(old: Old, failing_call: &Call, theirs: &str) {
    let case = format!("{old:?} {failing_call:?} {theirs:?}");
    let dir = scratch();
    let notes = seed_over(dir.path(), &[Kind::Linked], old);
    let path = &notes[0].path;
    let failed = Cell::new(false);
    let disk = ScriptedDisk::new(|_, call| {
        if failed.get() && *call == Call::Read {
            fs::write(other_link(path), theirs).expect("another app");
        }
        if call == failing_call {
            failed.set(true);
            return Err(io::Error::from_raw_os_error(libc::EIO));
        }
        Ok(())
    });
    let error = one_batch(&disk, &notes).remove(0).expect_err("it failed");
    let SaveError::NotRestored(failure) = &error else {
        panic!("{case}: {error:?}");
    };
    let changed = matches!(failure.reason, RestoreError::ChangedMeanwhile);
    assert!(changed, "{case}: {error:?}");
    assert_eq!(failure.old_text, notes[0].old.as_bytes(), "{case}");
    assert_eq!(
        error.to_string(),
        format!(
            "{} could not be written (Input/output error (os error 5)), and its old text was not \
             put back (the note no longer holds what Anthology wrote)",
            path.display()
        )
    );
    assert_eq!(fs::read_to_string(path).expect("note"), theirs, "{case}");
}

#[test]
fn a_hard_linked_note_that_cannot_be_emptied_is_unchanged_and_the_error_does_not_say_otherwise() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Linked]);
    let disk = ScriptedDisk::new(|_, call| match call {
        Call::Empty => Err(io::Error::from_raw_os_error(libc::EIO)),
        _ => Ok(()),
    });
    let results = one_batch(&disk, &notes);
    assert!(
        matches!(&results[0], Err(SaveError::Io { path, source })
            if *path == notes[0].path && source.raw_os_error() == Some(libc::EIO)),
        "{results:?}"
    );
    let text = fs::read_to_string(&notes[0].path).expect("note");
    assert_eq!(text, notes[0].old);
    assert_eq!(disk.into_calls().last(), Some(&Call::Empty));
}

#[test]
fn a_hard_linked_note_that_may_not_be_written_is_refused_while_preparing() {
    type Change = fn(&Path);
    let protections: [(Change, Change, i32); 3] = [
        (
            |path| chmod(&["444"], path),
            |path| chmod(&["644"], path),
            libc::EACCES,
        ),
        (
            |path| chmod(&["+a", "everyone deny write"], path),
            |path| chmod(&["-N"], path),
            libc::EACCES,
        ),
        (
            |path| chflags("uchg", path),
            |path| chflags("nouchg", path),
            libc::EPERM,
        ),
    ];
    for (protect, release, errno) in protections {
        let dir = scratch();
        let notes = seed(dir.path(), &[Kind::Linked]);
        let note = &notes[0];
        protect(&note.path);
        let expected = DiskHash::of_bytes(note.old.as_bytes());
        let mut batch = SaveBatch::new(&HostDisk);
        let refused = batch.prepare(&note.path, expected, note.new.as_bytes());
        let stale = batch.prepare(&note.path, DiskHash::of_bytes(b"stale"), b"new");
        release(&note.path);
        assert!(
            matches!(&refused, Err(SaveError::Io { path, source })
                if *path == note.path && source.raw_os_error() == Some(errno)),
            "{refused:?}"
        );
        assert!(matches!(stale, Err(SaveError::Conflict(_))), "{stale:?}");
        assert!(batch.flush().expect("nothing to flush").is_empty());
        assert_eq!(fs::read_to_string(&note.path).expect("note"), note.old);
    }
}

#[test]
fn a_note_that_is_already_different_is_refused_while_preparing_before_anything_is_written() {
    let dir = scratch();
    for note in seed(dir.path(), &[Kind::Plain, Kind::Linked]) {
        let disk = ScriptedDisk::new(|_, _| Ok(()));
        let mut batch = SaveBatch::new(&disk);
        let stale = DiskHash::of_bytes(b"what the caller last saw");
        let refused = batch.prepare(&note.path, stale, note.new.as_bytes());
        assert!(
            matches!(&refused, Err(SaveError::Conflict(conflict))
                if conflict.expected == stale && conflict.disk_bytes == note.old.as_bytes()),
            "{refused:?}"
        );
        assert!(batch.flush().expect("nothing to flush").is_empty());
        let calls = disk.into_calls();
        assert_eq!(calls, [Call::Open(note.path), Call::Stat, Call::Read]);
    }
}

#[test]
fn a_single_save_notices_what_another_app_did_after_its_first_look() {
    for meddling in MEDDLING {
        let dir = scratch();
        let notes = seed(dir.path(), &[Kind::Plain]);
        let note = &notes[0];
        let expected = DiskHash::of_bytes(note.old.as_bytes());
        let placed = save_guarded_with(&note.path, expected, note.new.as_bytes(), |_, _| {
            meddle(&note.path, meddling);
            Ok(())
        });
        let folder_in_the_way = meddling == Meddling::Folder
            && matches!(&placed, Err(SaveError::Io { source, .. })
                if source.raw_os_error() == Some(libc::EISDIR));
        assert!(
            is_refused(&placed, meddling) || folder_in_the_way,
            "{meddling:?}: {placed:?}"
        );
        assert!(
            is_as_the_other_app_left_it(&note.path, meddling),
            "{meddling:?}"
        );
        assert_eq!(leftovers(dir.path()), BTreeSet::new());
    }
}

fn chflags(flag: &str, path: &Path) {
    let status = Command::new("/usr/bin/chflags")
        .arg(flag)
        .arg(path)
        .status();
    assert!(status.expect("chflags").success(), "{flag}");
}

fn chmod(change: &[&str], path: &Path) {
    let status = Command::new("/bin/chmod").args(change).arg(path).status();
    assert!(status.expect("chmod").success(), "{change:?}");
}

fn one_batch<D: Disk>(disk: &D, notes: &[Note]) -> Vec<Placed> {
    run(disk, notes, AfterFailedPrepare::KeepTheOthers)
        .into_iter()
        .map(|result| result.expect("a result for every note"))
        .collect()
}

#[test]
fn a_note_that_may_not_be_replaced_is_refused_without_leaving_a_temporary_file() {
    type Change = fn(&Path);
    let protections: [(Change, Change, i32); 3] = [
        (
            |path| chflags("uchg", path),
            |path| chflags("nouchg", path),
            libc::EPERM,
        ),
        (
            |path| chflags("uappnd", path),
            |path| chflags("nouappnd", path),
            libc::EPERM,
        ),
        (
            |path| chmod(&["+a", "everyone deny delete"], path),
            |path| chmod(&["-N"], path),
            libc::EACCES,
        ),
    ];
    for (protect, release, errno) in protections {
        for after_flush in [false, true] {
            let dir = scratch();
            let notes = seed(dir.path(), &[Kind::Plain, Kind::Plain]);
            let locked = &notes[0].path;
            if !after_flush {
                protect(locked);
            }
            let disk = ScriptedDisk::new(|_, call| {
                if after_flush && *call == Call::FullFlush {
                    protect(locked);
                }
                Ok(())
            });
            let results = one_batch(&disk, &notes);
            let expected = DiskHash::of_bytes(notes[0].old.as_bytes());
            let alone = save_guarded(locked, expected, notes[0].new.as_bytes());
            let stale = save_guarded(locked, DiskHash::of_bytes(b"stale"), b"new");
            release(locked);
            for refused in [&results[0], &alone] {
                assert!(
                    matches!(refused, Err(SaveError::Io { path, source })
                        if path == locked && source.raw_os_error() == Some(errno)),
                    "{refused:?}"
                );
            }
            assert!(matches!(stale, Err(SaveError::Conflict(_))), "{stale:?}");
            assert_eq!(fs::read_to_string(locked).expect("note"), notes[0].old);
            assert!(results[1].is_ok());
            assert_eq!(leftovers(dir.path()), BTreeSet::new());
        }
    }
}

#[test]
fn a_note_without_write_permission_is_replaced_and_keeps_its_permissions() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Plain]);
    let path = &notes[0].path;
    fs::set_permissions(path, Permissions::from_mode(0o444)).expect("chmod");
    chmod(&["+a", "everyone deny write"], path);
    let results = one_batch(&HostDisk, &notes);
    assert!(results[0].as_ref().is_ok_and(|o| o.warnings.is_empty()));
    assert_eq!(fs::read_to_string(path).expect("note"), notes[0].new);
    let mode = fs::metadata(path).expect("metadata").permissions().mode();
    assert_eq!(mode & 0o777, 0o444);
    let listing = Command::new("/bin/ls").arg("-le").arg(path).output();
    let listing = String::from_utf8(listing.expect("ls").stdout).expect("text");
    assert!(listing.contains("group:everyone deny write"), "{listing}");
}

#[test]
fn metadata_that_cannot_be_copied_is_a_warning_for_that_note_only() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Plain, Kind::Plain]);
    let copies = Cell::new(0);
    let disk = ScriptedDisk::new(|_, call| {
        if *call == Call::CopyMetadata {
            copies.set(copies.get() + 1);
            if copies.get() == 2 {
                return Err(io::Error::from_raw_os_error(libc::EPERM));
            }
        }
        Ok(())
    });
    let warned: Vec<Vec<PathBuf>> = one_batch(&disk, &notes)
        .into_iter()
        .map(|result| result.expect("saved").warnings)
        .map(|warnings| warnings.into_iter().map(|w| w.path).collect())
        .collect();
    assert_eq!(warned, [vec![], vec![notes[1].path.clone()]]);
}

fn positions(calls: &[Call], wanted: fn(&Call) -> bool) -> Vec<usize> {
    let wanted = |(number, call)| wanted(call).then_some(number);
    calls.iter().enumerate().filter_map(wanted).collect()
}

fn is_rename(call: &Call) -> bool {
    matches!(call, Call::Rename(..))
}

#[test]
fn one_full_flush_after_every_fsync_and_before_the_first_replacement() {
    for len in 1..=3 {
        let calls = trace(&vec![Kind::Plain; len]);
        let fsyncs = positions(&calls, |call| *call == Call::Fsync);
        let writes = positions(&calls, |call| {
            matches!(call, Call::Write | Call::CopyMetadata | Call::SetModified)
        });
        let full = positions(&calls, |call| *call == Call::FullFlush);
        let renames = positions(&calls, is_rename);
        assert_eq!((fsyncs.len(), full.len(), renames.len()), (len, 1, len));
        assert_eq!(writes.len(), 3 * len);
        for (number, fsync) in fsyncs.iter().enumerate() {
            assert!(writes[3 * number + 2] < *fsync, "{calls:?}");
        }
        assert!(fsyncs[len - 1] < full[0] && full[0] < renames[0]);
    }
    assert_eq!(trace(&[]), []);
}

#[test]
fn a_hard_linked_note_is_written_with_its_own_full_flush_after_the_shared_one() {
    let calls = trace(&[Kind::Linked, Kind::Plain, Kind::Linked]);
    let full = positions(&calls, |call| *call == Call::FullFlush);
    let emptied = positions(&calls, |call| *call == Call::Empty);
    assert_eq!((full.len(), emptied.len()), (3, 2));
    assert!(full[0] < emptied[0] && emptied[0] < full[1]);
    assert!(full[1] < emptied[1] && emptied[1] < full[2]);
}

fn on_volume(image: &Image, name: &str) -> Vec<Note> {
    let dir = image.mount.join(name);
    fs::create_dir(&dir).expect("folder");
    seed(&dir, &[Kind::Plain; 3])
}

#[test]
fn each_volume_gets_the_flushes_that_apple_documents_for_it() {
    let base = scratch();
    let apfs = Image::attach(base.path(), "APFS", "apfs");
    let exfat = Image::attach(base.path(), "ExFAT", "exfat");
    let fat = Image::attach(base.path(), "MS-DOS", "fat");
    for (image, fsyncs, full_flushes) in [(&apfs, 3, 1), (&exfat, 0, 3), (&fat, 3, 1)] {
        let notes = on_volume(image, "flushes");
        let disk = ScriptedDisk::new(|_, _| Ok(()));
        assert!(one_batch(&disk, &notes).iter().all(Result::is_ok));
        let calls = disk.into_calls();
        let fsynced = positions(&calls, |call| *call == Call::Fsync);
        let flushed = positions(&calls, |call| *call == Call::FullFlush);
        let renamed = positions(&calls, is_rename);
        assert_eq!((fsynced.len(), flushed.len()), (fsyncs, full_flushes));
        assert!(flushed.iter().chain(&fsynced).all(|f| *f < renamed[0]));
    }

    let both = [
        on_volume(&apfs, "both"),
        seed(base.path(), &[Kind::Plain]),
        on_volume(&apfs, "again"),
    ]
    .concat();
    let disk = ScriptedDisk::new(|_, _| Ok(()));
    assert!(one_batch(&disk, &both).iter().all(Result::is_ok));
    let calls = disk.into_calls();
    let flushed = positions(&calls, |call| *call == Call::FullFlush);
    let fsynced = positions(&calls, |call| *call == Call::Fsync);
    assert_eq!((fsynced.len(), flushed.len()), (7, 2));
    assert!(fsynced[6] < flushed[0]);

    for image in [&apfs, &exfat, &fat] {
        let notes = on_volume(image, "real");
        assert!(one_batch(&HostDisk, &notes).iter().all(Result::is_ok));
        for note in &notes {
            assert_eq!(fs::read_to_string(&note.path).expect("note"), note.new);
        }
        let dir = image.mount.join("real");
        assert_eq!(leftovers(&dir), BTreeSet::new());
        chflags("uchg", &notes[0].path);
        let text = notes[0].new.as_bytes();
        let locked = save_guarded(&notes[0].path, DiskHash::of_bytes(text), b"newer");
        chflags("nouchg", &notes[0].path);
        assert!(matches!(locked, Err(SaveError::Io { .. })), "{locked:?}");
        assert_eq!(leftovers(&dir), BTreeSet::new());
    }
}

#[test]
fn an_unknown_volume_gets_a_full_flush_for_every_note() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Plain; 2]);
    let disk = ScriptedDisk::new(|_, call| match call {
        Call::FileSystem => Err(io::Error::from_raw_os_error(libc::EIO)),
        _ => Ok(()),
    });
    assert!(one_batch(&disk, &notes).iter().all(Result::is_ok));
    let calls = disk.into_calls();
    let full = positions(&calls, |call| *call == Call::FullFlush);
    assert_eq!(full.len(), 2);
    assert!(!calls.contains(&Call::Fsync));
    assert!(full[1] < positions(&calls, is_rename)[0]);
}

#[test]
fn both_flushes_reach_the_system_and_the_full_flush_is_more_than_an_fsync() {
    let (reader, _writer) = io::pipe().expect("pipe");
    let pipe = File::from(OwnedFd::from(reader));
    assert!(HostDisk.fsync(&pipe).is_err());
    assert!(HostDisk.full_flush(&pipe).is_err());

    let no_drive = File::open("/dev/null").expect("a device without a drive");
    HostDisk
        .fsync(&no_drive)
        .expect("an fsync does not ask a drive");
    let refused = HostDisk.full_flush(&no_drive).expect_err("no drive");
    assert_eq!(refused.raw_os_error(), Some(libc::ENODEV));
}

#[test]
fn the_volume_of_the_temporary_file_is_flushed_if_the_folder_is_exchanged_in_between() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let here = base.path().join("here");
    fs::create_dir(&here).expect("folder");
    let notes = [
        seed(base.path(), &[Kind::Plain]),
        seed(&here, &[Kind::Plain]),
    ]
    .concat();
    let there = image.mount.join("there");
    fs::create_dir(&there).expect("folder");
    seed(&there, &[Kind::Plain]);
    let disk = ScriptedDisk::new(|_, call| {
        if let Call::CreateNew(path) = call
            && path.starts_with(&here)
        {
            fs::rename(&here, base.path().join("aside")).expect("rename");
            symlink(&there, &here).expect("symlink");
        }
        Ok(())
    });
    let results = one_batch(&disk, &notes);
    assert!(results.iter().all(Result::is_ok), "{results:?}");
    let calls = disk.into_calls();
    let full = positions(&calls, |call| *call == Call::FullFlush);
    assert_eq!(full.len(), 2);
    assert_eq!(
        fs::read_to_string(there.join("0.md")).expect("note"),
        notes[1].new
    );
}

fn fill(dir: &Path) -> PathBuf {
    let path = dir.join("filler");
    let mut filler = File::options()
        .create(true)
        .append(true)
        .open(&path)
        .expect("filler");
    let mut quiet_rounds = 0;
    while quiet_rounds < 3 {
        let before = filler.metadata().expect("filler").len();
        for chunk in [1 << 20, 1 << 16, 1 << 12] {
            let bytes = vec![7; chunk];
            let full = loop {
                if let Err(error) = filler.write_all(&bytes) {
                    break error;
                }
            };
            assert_eq!(full.raw_os_error(), Some(libc::ENOSPC));
        }
        let _ = filler.sync_all();
        let grown = filler.metadata().expect("filler").len() - before;
        quiet_rounds = if grown < 1 << 14 { quiet_rounds + 1 } else { 0 };
    }
    path
}

fn free_space(dir: &Path) -> u64 {
    let volume = rustix::fs::statvfs(dir).expect("statvfs");
    volume.f_bavail * volume.f_frsize
}

fn delete_and_wait_until_no_spawned_process_keeps_its_space(path: &Path) {
    let dir = path.parent().expect("folder");
    let size = fs::metadata(path).expect("metadata").len();
    let wanted = free_space(dir) + size / 2;
    fs::remove_file(path).expect("make room");
    let deadline = Instant::now() + Duration::from_secs(20);
    while free_space(dir) < wanted {
        assert!(
            Instant::now() < deadline,
            "the space of a deleted file is still in use"
        );
        thread::sleep(Duration::from_millis(1));
    }
}

fn is_full(result: &Placed) -> bool {
    matches!(result, Err(SaveError::Io { source, .. })
        if source.raw_os_error() == Some(libc::ENOSPC))
}

#[test]
fn on_a_full_disk_every_note_keeps_its_text_and_no_temporary_file_is_left() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let mut notes = seed(&image.mount, &[Kind::Plain, Kind::Linked, Kind::Plain]);
    for note in &mut notes {
        note.new = note.new.repeat(1 << 14);
    }
    let unchanged = |case: &str| {
        for note in &notes {
            let text = fs::read_to_string(&note.path).expect("note");
            assert_eq!(text, note.old, "{case}");
        }
        assert_eq!(leftovers(&image.mount), BTreeSet::new(), "{case}");
    };

    let filler = fill(&image.mount);
    let results = one_batch(&HostDisk, &notes);
    assert!(results.iter().all(is_full), "{results:?}");
    unchanged("full from the start");
    for note in &notes {
        let expected = DiskHash::of_bytes(note.old.as_bytes());
        let alone = save_guarded(&note.path, expected, note.new.as_bytes());
        assert!(is_full(&alone), "{alone:?}");
    }
    unchanged("one at a time");

    delete_and_wait_until_no_spawned_process_keeps_its_space(&filler);
    let expected: Vec<DiskHash> = notes
        .iter()
        .map(|note| DiskHash::of_bytes(note.old.as_bytes()))
        .collect();
    let mut batch = SaveBatch::new(&HostDisk);
    batch
        .prepare(&notes[0].path, expected[0], notes[0].new.as_bytes())
        .expect("room for one");
    fill(&image.mount);
    match batch.prepare(&notes[2].path, expected[2], notes[2].new.as_bytes()) {
        Err(error) => assert!(is_full(&Err(error))),
        Ok(()) => panic!("the disk is full"),
    }
    drop(batch);
    unchanged("full after the first note");

    delete_and_wait_until_no_spawned_process_keeps_its_space(&filler);
    let saves = ready(&HostDisk, &notes);
    fill(&image.mount);
    for (note, save) in notes.iter().zip(saves) {
        let placed = save.put_in_place();
        let text = fs::read_to_string(&note.path).expect("note");
        match placed {
            Ok(_) => assert_eq!(text, note.new),
            Err(error) => assert!(is_full(&Err(error)) && text == note.old),
        }
    }
    assert_eq!(leftovers(&image.mount), BTreeSet::new());
}

fn sync(path: &Path) {
    let file = File::open(path).expect("file");
    file.sync_all().expect("sync");
}

fn fill_up_to_a_little_room(dir: &Path) {
    let spare = dir.join("spare");
    fs::write(&spare, vec![7; 1 << 20]).expect("spare");
    sync(&spare);
    fill(dir);
    delete_and_wait_until_no_spawned_process_keeps_its_space(&spare);
}

#[test]
fn the_old_text_is_put_back_when_the_disk_fills_up_during_a_write_in_place() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let mut notes = seed(&image.mount, &[Kind::Linked]);
    notes[0].new = notes[0].new.repeat(1 << 17);
    let note = &notes[0];
    fill_up_to_a_little_room(&image.mount);

    let results = one_batch(&HostDisk, &notes);
    assert!(results.iter().all(is_full), "{results:?}");
    for link in [&note.path, &other_link(&note.path)] {
        assert_eq!(fs::read_to_string(link).expect("note"), note.old);
    }

    let disk = ScriptedDisk::new(|_, _| Ok(()));
    let results = one_batch(&disk, &notes);
    assert!(results.iter().all(is_full), "{results:?}");
    let calls = disk.into_calls();
    assert_eq!(positions(&calls, |call| *call == Call::Write).len(), 2);
    assert_eq!(fs::read_to_string(&note.path).expect("note"), note.old);
}

fn summary(placed: &Placed) -> String {
    format!("{:?}", placed.as_ref().map_err(SaveError::to_string))
}

fn note_of_several_megabytes(dir: &Path) -> Note {
    let mut note = seed(dir, &[Kind::Linked]).remove(0);
    note.old = lines_after(&note.old, 6 << 20);
    note.new = lines_after(&note.new, 14 << 20);
    fs::write(&note.path, &note.old).expect("a large note");
    sync(&note.path);
    note
}

#[test]
fn several_megabytes_of_old_text_are_put_back_when_the_disk_fills_up_during_a_write_in_place() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let note = note_of_several_megabytes(&image.mount);
    fill_up_to_a_little_room(&image.mount);
    let results = one_batch(&HostDisk, slice::from_ref(&note));
    assert!(is_full(&results[0]), "{}", summary(&results[0]));
    for link in [&note.path, &other_link(&note.path)] {
        assert!(fs::read(link).expect("note") == note.old.as_bytes());
    }
}

#[test]
fn several_megabytes_are_put_back_or_carried_by_the_error_if_an_apfs_copy_keeps_their_space() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let note = note_of_several_megabytes(&image.mount);
    let copy = note.path.with_extension("copy");
    let original = File::open(&note.path).expect("note");
    fclonefileat(&original, CWD, &copy, CloneFlags::empty()).expect("an APFS copy");
    drop(original);
    sync(&copy);
    fill_up_to_a_little_room(&image.mount);
    let results = one_batch(&HostDisk, slice::from_ref(&note));
    match &results[0] {
        Err(SaveError::NotRestored(failure)) => {
            assert!(failure.old_text == note.old.as_bytes());
            assert_eq!(failure.source.raw_os_error(), Some(libc::ENOSPC));
        }
        put_back => {
            assert!(is_full(put_back), "{}", summary(put_back));
            for link in [&note.path, &other_link(&note.path)] {
                assert!(fs::read(link).expect("note") == note.old.as_bytes());
            }
        }
    }
    assert!(fs::read(&copy).expect("copy") == note.old.as_bytes());
}

#[test]
fn the_error_carries_several_megabytes_of_old_text_when_they_cannot_be_written_back() {
    let dir = scratch();
    let note = note_of_several_megabytes(dir.path());
    assert!(note.old.len() > 20_000);
    let disk = ScriptedDisk::new(|_, call| match call {
        Call::Write => Err(io::Error::from_raw_os_error(libc::EIO)),
        _ => Ok(()),
    });
    let results = one_batch(&disk, slice::from_ref(&note));
    let Err(SaveError::NotRestored(failure)) = &results[0] else {
        panic!("{}", summary(&results[0]));
    };
    assert!(
        failure.old_text == note.old.as_bytes(),
        "the error carries {} of {} bytes",
        failure.old_text.len(),
        note.old.len()
    );
    assert_eq!(failure.source.raw_os_error(), Some(libc::EIO));
    let failed_again = matches!(&failure.reason, RestoreError::Io(source)
        if source.raw_os_error() == Some(libc::EIO));
    assert!(failed_again, "{:?}", failure.reason);
    let calls = disk.into_calls();
    assert_eq!(positions(&calls, |call| *call == Call::Write).len(), 2);
}

#[test]
fn a_save_by_another_app_survives_when_the_disk_fills_up_during_a_write_in_place() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let mut notes = seed(&image.mount, &[Kind::Linked]);
    notes[0].new = notes[0].new.repeat(1 << 17);
    let note = &notes[0];
    fill_up_to_a_little_room(&image.mount);

    let wrote = Cell::new(false);
    let disk = ScriptedDisk::new(|_, call| {
        if wrote.get() && !matches!(call, Call::FullFlush) {
            wrote.set(false);
            fs::write(other_link(&note.path), OTHER).expect("the other app saves");
        }
        if *call == Call::Write {
            wrote.set(true);
        }
        Ok(())
    });
    let results = one_batch(&disk, &notes);
    let Err(SaveError::NotRestored(failure)) = &results[0] else {
        panic!("{results:?}");
    };
    assert_eq!(failure.source.raw_os_error(), Some(libc::ENOSPC));
    assert!(matches!(failure.reason, RestoreError::ChangedMeanwhile));
    assert_eq!(failure.old_text, note.old.as_bytes());
    assert_eq!(fs::read_to_string(&note.path).expect("note"), OTHER);
}

fn ready<'a, D: Disk>(disk: &'a D, notes: &'a [Note]) -> Vec<ReadySave<'a, D>> {
    let mut batch = SaveBatch::new(disk);
    for note in notes {
        let expected = DiskHash::of_bytes(note.old.as_bytes());
        batch
            .prepare(&note.path, expected, note.new.as_bytes())
            .expect("prepare");
    }
    batch.flush().expect("flush")
}

#[test]
fn a_dropped_batch_or_save_removes_its_temporary_file_and_a_crash_leaves_a_recognisable_one() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Plain, Kind::Linked, Kind::Plain]);
    let before = names(dir.path());

    let mut batch = SaveBatch::new(&HostDisk);
    for note in &notes {
        let expected = DiskHash::of_bytes(note.old.as_bytes());
        batch
            .prepare(&note.path, expected, note.new.as_bytes())
            .expect("prepare");
    }
    assert_eq!(leftovers(dir.path()).len(), 2);
    drop(batch);
    assert_eq!(names(dir.path()), before);

    drop(ready(&HostDisk, &notes));
    assert_eq!(names(dir.path()), before);

    std::mem::forget(ready(&HostDisk, &notes));
    let after = names(dir.path());
    let after_crash: Vec<&PathBuf> = after.difference(&before).collect();
    assert_eq!(after_crash.len(), 2);
    for path in after_crash {
        assert!(is_temp_file_name(path.file_name().expect("name")));
        let text = fs::read_to_string(path).expect("text");
        assert!(notes.iter().any(|note| note.new == text));
    }
}

#[test]
fn when_the_folder_prevents_the_clean_up_the_note_is_unchanged_and_the_file_is_recognisable() {
    type Change = fn(&Path, &Path);
    let obstacles: [(Change, Change); 3] = [
        (
            |folder, aside| fs::rename(folder, aside).expect("rename"),
            |folder, aside| fs::rename(aside, folder).expect("rename back"),
        ),
        (
            |folder, _| chmod(&["555"], folder),
            |folder, _| chmod(&["755"], folder),
        ),
        (
            |folder, _| chmod(&["+a", "everyone deny delete,file_inherit"], folder),
            |folder, _| chmod(&["-R", "-N"], folder),
        ),
    ];
    for (number, (obstruct, release)) in obstacles.into_iter().enumerate() {
        let dir = scratch();
        let (folder, aside) = (dir.path().join("folder"), dir.path().join("aside"));
        fs::create_dir(&folder).expect("folder");
        let notes = seed(&folder, &[Kind::Plain]);
        let rule_for_new_files = number == 2;
        if rule_for_new_files {
            obstruct(&folder, &aside);
        }
        let expected = DiskHash::of_bytes(notes[0].old.as_bytes());
        let text = notes[0].new.as_bytes();
        let placed = save_guarded_with(&notes[0].path, expected, text, |_, _| {
            if !rule_for_new_files {
                obstruct(&folder, &aside);
            }
            Ok(())
        });
        release(&folder, &aside);
        match number {
            0 => assert!(matches!(placed, Err(SaveError::NotFound { .. }))),
            _ => assert!(
                matches!(&placed, Err(SaveError::Io { source, .. })
                    if source.raw_os_error() == Some(libc::EACCES)),
                "{placed:?}"
            ),
        }
        let kept = fs::read_to_string(&notes[0].path).expect("note");
        assert_eq!(kept, notes[0].old);
        let left = leftovers(&folder);
        assert_eq!(left.len(), 1);
        assert!(
            left.iter()
                .all(|path| is_temp_file_name(path.file_name().expect("name")))
        );
    }
}

#[test]
fn only_the_names_of_temporary_files_are_recognised() {
    let hex = "0123456789abcdef0123456789abcdef";
    assert!(is_temp_file_name(format!(".anthology-tmp-{hex}").as_ref()));
    for name in [
        String::new(),
        ".anthology-tmp-".to_owned(),
        hex.to_owned(),
        format!("anthology-tmp-{hex}"),
        format!(".anthology-tmp-{hex}0"),
        format!(".anthology-tmp-{}", &hex[1..]),
        format!(".anthology-tmp-{}", hex.to_uppercase()),
        format!(".anthology-tmp-{}g", &hex[1..]),
        format!(".anthology-tmp-{hex}.md"),
        format!("a.anthology-tmp-{hex}"),
    ] {
        assert!(!is_temp_file_name(name.as_ref()), "{name}");
    }
}

#[test]
fn a_note_that_gets_a_second_link_after_it_was_prepared_is_written_in_place() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Plain]);
    let path = &notes[0].path;
    let inode = fs::metadata(path).expect("metadata").ino();
    let saves = ready(&HostDisk, &notes);
    assert_eq!(saves[0].strategy(), SaveStrategy::Atomic);
    fs::hard_link(path, other_link(path)).expect("link");
    for save in saves {
        let outcome = save.put_in_place().expect("saved");
        assert_eq!(outcome.strategy, SaveStrategy::InPlaceHardLink);
    }
    for link in [path, &other_link(path)] {
        assert_eq!(fs::read_to_string(link).expect("note"), notes[0].new);
        assert_eq!(fs::metadata(link).expect("metadata").ino(), inode);
    }
    assert_eq!(leftovers(dir.path()), BTreeSet::new());
}

#[test]
fn a_hard_linked_note_says_so_before_it_is_written() {
    let dir = scratch();
    let notes = seed(dir.path(), &[Kind::Linked, Kind::Plain]);
    let strategies: Vec<SaveStrategy> = ready(&HostDisk, &notes)
        .iter()
        .map(ReadySave::strategy)
        .collect();
    assert_eq!(
        strategies,
        [SaveStrategy::InPlaceHardLink, SaveStrategy::Atomic]
    );
}

#[test]
fn the_second_save_of_one_file_in_a_batch_is_a_conflict() {
    let dir = scratch();
    let mut notes = seed(dir.path(), &[Kind::Plain, Kind::Linked]);
    for (number, path) in [(0, notes[0].path.clone()), (1, other_link(&notes[1].path))] {
        let second = Note {
            path,
            new: "a different plan".to_owned(),
            ..notes[number].clone()
        };
        notes.push(second);
    }
    let results = one_batch(&HostDisk, &notes);
    assert!(results[..2].iter().all(Result::is_ok), "{results:?}");
    for (first, second) in [(0, 2), (1, 3)] {
        assert!(
            matches!(&results[second], Err(SaveError::Conflict(conflict))
                if conflict.disk_bytes == notes[first].new.as_bytes()),
            "{results:?}"
        );
        let text = fs::read_to_string(&notes[first].path).expect("note");
        assert_eq!(text, notes[first].new);
    }
    assert_eq!(leftovers(dir.path()), BTreeSet::new());
}

#[test]
fn saves_follow_a_note_or_folder_that_anthology_moves_before_they_are_put_in_place() {
    let dir = scratch();
    let root = dir.path();
    let mut notes = Vec::new();
    for (sub, kind) in [
        ("old", Kind::Plain),
        ("old/deep", Kind::Linked),
        ("old/deep/er", Kind::Plain),
        ("older", Kind::Plain),
    ] {
        fs::create_dir(root.join(sub)).expect("folder");
        notes.extend(seed(&root.join(sub), &[kind]));
    }
    fs::create_dir(root.join("target")).expect("folder");
    let moves = [
        ("old", "new"),
        ("new", "target/new"),
        ("older/0.md", "target/moved.md"),
    ]
    .map(|(from, to)| (root.join(from), root.join(to)));
    let places = [
        "target/new/0.md",
        "target/new/deep/0.md",
        "target/new/deep/er/0.md",
        "target/moved.md",
    ]
    .map(|place| root.join(place));

    for put_in_place in [false, true] {
        let mut saves = ready(&HostDisk, &notes);
        for (from, to) in &moves {
            move_without_overwriting(from, to).expect("move");
            for save in &mut saves {
                save.moved(from, to);
            }
        }
        for ((save, place), note) in saves.into_iter().zip(&places).zip(&notes) {
            assert_eq!(save.path(), place);
            let text = if put_in_place {
                save.put_in_place().expect("saved");
                &note.new
            } else {
                drop(save);
                &note.old
            };
            assert_eq!(&fs::read_to_string(place).expect("note"), text);
        }
        for sub in ["older", "target", "target/new", "target/new/deep/er"] {
            assert_eq!(leftovers(&root.join(sub)), BTreeSet::new(), "{sub}");
        }
        if !put_in_place {
            for (from, to) in moves.iter().rev() {
                move_without_overwriting(to, from).expect("move back");
            }
        }
    }
}

#[test]
fn a_batch_needs_few_open_files() {
    const NOTES: usize = 100;
    const CHILD: &str = "ANTHOLOGY_FEW_OPEN_FILES";
    if test_knobs::os(CHILD).is_some() {
        let dir = scratch();
        let notes = seed(dir.path(), &[Kind::Plain; NOTES]);
        assert!(one_batch(&HostDisk, &notes).iter().all(Result::is_ok));
        println!("saved {NOTES} notes");
        return;
    }
    let child = Command::new("/bin/sh")
        .args(["-c", "ulimit -n 40 && exec \"$0\" \"$@\""])
        .arg(std::env::current_exe().expect("this test"))
        .args(["a_batch_needs_few_open_files", "--exact", "--nocapture"])
        .env(CHILD, "1")
        .output()
        .expect("child");
    let printed = String::from_utf8_lossy(&child.stdout);
    assert!(
        child.status.success() && printed.contains("saved 100 notes"),
        "{printed}{}",
        String::from_utf8_lossy(&child.stderr)
    );
}
