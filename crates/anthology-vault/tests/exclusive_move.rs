use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::hint;
use std::io::{self, Write};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Barrier;
use std::thread;

use anthology_vault::exclusive_move::{MoveError, move_without_overwriting};

#[path = "support/image.rs"]
mod image;

use image::Image;

const COMPOSED: &str = "\u{e9}.md";
const DECOMPOSED: &str = "e\u{301}.md";
const RACES: usize = 400;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Moved,
    TargetExists,
    SourceMissing,
    ParentMissing,
    OtherVolume,
    Unsupported,
    Failed(i32),
}

use Verdict::{Moved, ParentMissing, SourceMissing, TargetExists, Unsupported};

fn verdict(result: Result<(), MoveError>) -> Verdict {
    match result {
        Ok(()) => Moved,
        Err(MoveError::TargetExists { .. }) => TargetExists,
        Err(MoveError::SourceMissing { .. }) => SourceMissing,
        Err(MoveError::ParentMissing { .. }) => ParentMissing,
        Err(MoveError::OtherVolume { .. }) => Verdict::OtherVolume,
        Err(MoveError::Unsupported { .. }) => Unsupported,
        Err(MoveError::Io { source, .. }) => {
            Verdict::Failed(source.raw_os_error().expect("an error of the system"))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Entry {
    Text(String),
    Link(PathBuf),
    Folder,
}

type Tree = BTreeMap<PathBuf, Entry>;

fn collect(root: &Path, dir: &Path, tree: &mut Tree) {
    for entry in fs::read_dir(dir).expect("list") {
        let path = entry.expect("entry").path();
        let kind = fs::symlink_metadata(&path).expect("lstat").file_type();
        let rel = path.strip_prefix(root).expect("below").to_path_buf();
        let name = path.file_name().expect("a name").as_encoded_bytes();
        if name.starts_with(b"._") {
            continue;
        }
        if kind.is_symlink() {
            tree.insert(rel, Entry::Link(fs::read_link(&path).expect("link")));
        } else if kind.is_dir() {
            tree.insert(rel, Entry::Folder);
            collect(root, &path, tree);
        } else {
            let text = fs::read_to_string(&path).expect("text");
            tree.insert(rel, Entry::Text(text));
        }
    }
}

fn tree(root: &Path) -> Tree {
    let mut tree = Tree::new();
    collect(root, root, &mut tree);
    tree
}

struct Case {
    name: &'static str,
    set_up: fn(&Path) -> io::Result<()>,
    from: &'static str,
    to: &'static str,
}

const CASES: [Case; 25] = [
    Case {
        name: "a file to a free name",
        set_up: |d| fs::write(d.join("a.md"), "A"),
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a file into another folder",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::create_dir(d.join("sub"))
        },
        from: "a.md",
        to: "sub/b.md",
    },
    Case {
        name: "a folder to a free name",
        set_up: |d| {
            fs::create_dir(d.join("a"))?;
            fs::write(d.join("a/in.md"), "IN")
        },
        from: "a",
        to: "b",
    },
    Case {
        name: "a symlink to a free name",
        set_up: |d| symlink("nowhere.md", d.join("a.md")),
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "only the letter case of a file",
        set_up: |d| fs::write(d.join("a.md"), "A"),
        from: "a.md",
        to: "A.md",
    },
    Case {
        name: "only the letter case of a folder",
        set_up: |d| {
            fs::create_dir(d.join("a"))?;
            fs::write(d.join("a/in.md"), "IN")
        },
        from: "a",
        to: "A",
    },
    Case {
        name: "a composed accent to a decomposed one",
        set_up: |d| fs::write(d.join(COMPOSED), "A"),
        from: COMPOSED,
        to: DECOMPOSED,
    },
    Case {
        name: "a decomposed accent to a composed one",
        set_up: |d| fs::write(d.join(DECOMPOSED), "A"),
        from: DECOMPOSED,
        to: COMPOSED,
    },
    Case {
        name: "to the same name",
        set_up: |d| fs::write(d.join("a.md"), "A"),
        from: "a.md",
        to: "a.md",
    },
    Case {
        name: "another file in another letter case",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::write(d.join("b.md"), "B")
        },
        from: "a.md",
        to: "B.md",
    },
    Case {
        name: "a file at the target",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::write(d.join("b.md"), "B")
        },
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "another path of the same file at the target",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::hard_link(d.join("a.md"), d.join("b.md"))
        },
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a file onto an empty folder",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::create_dir(d.join("b.md"))
        },
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a folder onto an empty folder",
        set_up: |d| {
            fs::create_dir(d.join("a"))?;
            fs::create_dir(d.join("b"))
        },
        from: "a",
        to: "b",
    },
    Case {
        name: "a folder onto a file",
        set_up: |d| {
            fs::create_dir(d.join("a"))?;
            fs::write(d.join("b"), "B")
        },
        from: "a",
        to: "b",
    },
    Case {
        name: "a symlink at the target",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::write(d.join("t.md"), "T")?;
            symlink("t.md", d.join("b.md"))
        },
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a dangling symlink at the target",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            symlink("nowhere.md", d.join("b.md"))
        },
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a symlink to the source at the target",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            symlink("a.md", d.join("b.md"))
        },
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a missing parent folder",
        set_up: |d| fs::write(d.join("a.md"), "A"),
        from: "a.md",
        to: "sub/b.md",
    },
    Case {
        name: "a file as the parent folder",
        set_up: |d| {
            fs::write(d.join("a.md"), "A")?;
            fs::write(d.join("sub"), "S")
        },
        from: "a.md",
        to: "sub/b.md",
    },
    Case {
        name: "a missing source",
        set_up: |_| Ok(()),
        from: "a.md",
        to: "b.md",
    },
    Case {
        name: "a file as the folder of the source",
        set_up: |d| fs::write(d.join("sub"), "S"),
        from: "sub/a.md",
        to: "b.md",
    },
    Case {
        name: "a file to a name with a slash at the end",
        set_up: |d| fs::write(d.join("a.md"), "A"),
        from: "a.md",
        to: "b.md/",
    },
    Case {
        name: "a file given with a slash at the end",
        set_up: |d| fs::write(d.join("a.md"), "A"),
        from: "a.md/",
        to: "b.md",
    },
    Case {
        name: "a folder into itself",
        set_up: |d| fs::create_dir(d.join("a")),
        from: "a",
        to: "a/b",
    },
];

fn expected(case: &str, file_system: &str) -> Verdict {
    match (case, file_system) {
        ("a missing parent folder" | "a file as the parent folder", _) => ParentMissing,
        (_, "ExFAT" | "MS-DOS") => Unsupported,
        ("a missing source" | "a file as the folder of the source", _) => SourceMissing,
        ("a folder into itself", _) => Verdict::Failed(libc::EINVAL),
        ("a file to a name with a slash at the end", _) => Verdict::Failed(libc::ENOENT),
        ("a file given with a slash at the end", _) => Verdict::Failed(libc::ENOTDIR),
        ("to the same name", "Case-sensitive APFS") => TargetExists,
        ("another file in another letter case", "Case-sensitive APFS") => Moved,
        (
            "a composed accent to a decomposed one" | "a decomposed accent to a composed one",
            "Case-sensitive APFS" | "HFS+",
        ) => TargetExists,
        (
            "a file to a free name"
            | "a file into another folder"
            | "a folder to a free name"
            | "a symlink to a free name"
            | "only the letter case of a file"
            | "only the letter case of a folder"
            | "a composed accent to a decomposed one"
            | "a decomposed accent to a composed one"
            | "to the same name",
            _,
        ) => Moved,
        _ => TargetExists,
    }
}

fn moved_tree(before: &Tree, from: &str, to: &str) -> Tree {
    before
        .iter()
        .map(|(path, entry)| {
            let now = match path.strip_prefix(from) {
                Ok(rest) => Path::new(to).iter().chain(rest).collect(),
                Err(_) => path.clone(),
            };
            (now, entry.clone())
        })
        .collect()
}

fn check_every_case(root: &Path, file_system: &str) {
    for (number, case) in CASES.iter().enumerate() {
        let dir = root.join(format!("case-{number}"));
        fs::create_dir(&dir).expect("case folder");
        let name = case.name;
        match (case.set_up)(&dir) {
            Ok(()) => {}
            Err(error) if error.raw_os_error() == Some(libc::ENOTSUP) => {
                assert!(
                    name == "another path of the same file at the target"
                        && expected(name, file_system) == Unsupported,
                    "{file_system}: {name}: {error}"
                );
                continue;
            }
            Err(error) => panic!("{file_system}: {name}: {error}"),
        }
        let before = tree(&dir);
        let got = verdict(move_without_overwriting(
            &dir.join(case.from),
            &dir.join(case.to),
        ));
        assert_eq!(got, expected(name, file_system), "{file_system}: {name}");
        let after = if got == Moved {
            moved_tree(&before, case.from, case.to)
        } else {
            before
        };
        assert_eq!(tree(&dir), after, "{file_system}: {name}");
    }
}

fn scratch() -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix("anthology-move-")
        .tempdir()
        .expect("temp dir")
}

fn create_elsewhere(path: &Path) -> bool {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .is_ok_and(|mut file| file.write_all(b"OTHER").is_ok())
}

fn check_races(root: &Path) -> (usize, usize) {
    let dir = root.join("races");
    fs::create_dir(&dir).expect("folder");
    let (mut moved, mut refused) = (0, 0);
    for race in 0..RACES {
        let from = dir.join(format!("{race}-from.md"));
        let to = dir.join(format!("{race}-to.md"));
        fs::write(&from, "MINE").expect("source");
        let start = Barrier::new(2);
        let (result, created) = thread::scope(|scope| {
            let other = scope.spawn(|| {
                start.wait();
                (0..race % 40 * 50).for_each(|_| hint::spin_loop());
                create_elsewhere(&to)
            });
            start.wait();
            let result = verdict(move_without_overwriting(&from, &to));
            (result, other.join().expect("other app"))
        });
        let text = fs::read_to_string(&to).expect("target");
        if created {
            assert_eq!((result, text.as_str()), (TargetExists, "OTHER"));
            assert_eq!(fs::read_to_string(&from).expect("source"), "MINE");
            refused += 1;
        } else {
            assert_eq!((result, text.as_str()), (Moved, "MINE"));
            assert!(!from.exists());
            moved += 1;
        }
    }
    (moved, refused)
}

#[test]
fn every_kind_of_disk_moves_or_refuses_without_changing_anything_else() {
    let base = scratch();
    for file_system in ["APFS", "Case-sensitive APFS", "HFS+", "ExFAT", "MS-DOS"] {
        let image = Image::attach(base.path(), file_system, "mnt");
        check_every_case(&image.mount, file_system);
        if expected("a file to a free name", file_system) == Moved {
            check_races(&image.mount);
        }
    }
}

#[test]
fn a_file_created_at_the_same_moment_is_never_overwritten() {
    let base = scratch();
    let (moved, refused) = check_races(base.path());
    eprintln!("the move was first {moved} times and the other app {refused} times");
}

#[test]
fn of_two_moves_to_one_name_exactly_one_succeeds() {
    let base = scratch();
    for race in 0..RACES {
        let to = base.path().join(format!("{race}-to.md"));
        let sources = [0, 1].map(|n| base.path().join(format!("{race}-{n}.md")));
        for from in &sources {
            fs::write(from, from.as_os_str().as_encoded_bytes()).expect("source");
        }
        let start = Barrier::new(2);
        let results = thread::scope(|scope| {
            let moves = sources.each_ref().map(|from| {
                let (start, to) = (&start, &to);
                scope.spawn(move || {
                    start.wait();
                    verdict(move_without_overwriting(from, to))
                })
            });
            moves.map(|one| one.join().expect("move"))
        });
        let winner = results.iter().position(|r| *r == Moved).expect("a winner");
        assert_eq!(results[1 - winner], TargetExists);
        assert!(!sources[winner].exists());
        let kept = &sources[1 - winner];
        assert_eq!(
            fs::read(kept).expect("kept"),
            kept.as_os_str().as_encoded_bytes()
        );
        assert_eq!(
            fs::read(&to).expect("moved"),
            sources[winner].as_os_str().as_encoded_bytes()
        );
    }
}

#[test]
fn a_move_to_another_volume_is_refused() {
    let base = scratch();
    let image = Image::attach(base.path(), "APFS", "mnt");
    let from = base.path().join("a.md");
    fs::write(&from, "A").expect("source");
    let to = image.mount.join("b.md");
    assert_eq!(
        verdict(move_without_overwriting(&from, &to)),
        Verdict::OtherVolume
    );
    assert_eq!(fs::read_to_string(&from).expect("source"), "A");
    assert!(!to.exists());
}

#[test]
fn a_locked_file_is_not_moved_and_the_reason_is_reported() {
    let base = scratch();
    let from = base.path().join("a.md");
    let to = base.path().join("b.md");
    fs::write(&from, "A").expect("source");
    let chflags = |flag: &str| {
        let status = Command::new("/usr/bin/chflags")
            .arg(flag)
            .arg(&from)
            .status();
        assert!(status.expect("chflags").success());
    };
    chflags("uchg");
    let result = move_without_overwriting(&from, &to);
    chflags("nouchg");
    assert_eq!(
        result.as_ref().expect_err("locked").to_string(),
        format!(
            "cannot move {} to {}: Operation not permitted (os error 1)",
            from.display(),
            to.display()
        )
    );
    assert_eq!(verdict(result), Verdict::Failed(libc::EPERM));
    assert!(from.exists() && !to.exists());
}
