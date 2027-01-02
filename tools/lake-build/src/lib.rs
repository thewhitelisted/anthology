use std::env;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io;
use std::path::Path;
use std::process::Command;

pub fn lake_build(lean_dir: &Path, targets: &[&str]) -> io::Result<()> {
    let lake = env::var_os("LAKE").unwrap_or_else(|| "lake".into());
    lake_build_with(&lake, lean_dir, targets)
}

pub fn lake_build_with(lake: &OsStr, lean_dir: &Path, targets: &[&str]) -> io::Result<()> {
    let lock_held_until_lake_exits = lock_file(lean_dir)?;
    lock_held_until_lake_exits.lock()?;
    let status = Command::new(lake)
        .arg("build")
        .args(targets)
        .current_dir(lean_dir)
        .stdin(lock_held_until_lake_exits)
        .status()?;
    if status.success() {
        Ok(())
    } else {
        let lean_dir = lean_dir.display();
        Err(io::Error::other(format!(
            "lake build {targets:?} in {lean_dir} failed: {status}"
        )))
    }
}

fn lock_file(lean_dir: &Path) -> io::Result<File> {
    let dir = lean_dir.join(".lake");
    fs::create_dir_all(&dir)?;
    File::options()
        .create(true)
        .write(true)
        .truncate(false)
        .open(dir.join("anthology-build.lock"))
}

#[cfg(test)]
mod tests {
    use std::fs::TryLockError;
    use std::process::{Child, Stdio};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::*;

    const CHILD: &str = "ANTHOLOGY_LAKE_BUILD_CHILD";
    const THREADS: usize = 4;

    fn fake_lake(dir: &Path, script: &str) {
        let written_by_a_child_so_no_fork_here_inherits_it = Command::new("sh")
            .args([
                "-c",
                "printf '#!/bin/sh\\n%s\\n' \"$1\" > \"$0\" && chmod 755 \"$0\"",
            ])
            .arg(dir.join("fake-lake"))
            .arg(script)
            .status()
            .expect("sh");
        assert!(written_by_a_child_so_no_fork_here_inherits_it.success());
    }

    fn build_in(dir: &Path) -> io::Result<()> {
        lake_build_with(dir.join("fake-lake").as_os_str(), dir, &["a-model"])
    }

    fn build_in_threads(dir: &Path) {
        thread::scope(|scope| {
            for _ in 0..THREADS {
                scope.spawn(|| build_in(dir).expect("no other build is running"));
            }
        });
    }

    fn this_test_in_another_process(test: &str, dir: &Path) -> Child {
        Command::new(env::current_exe().expect("this test"))
            .args([&format!("tests::{test}"), "--exact"])
            .env(CHILD, dir)
            .stdout(Stdio::null())
            .spawn()
            .expect("another process")
    }

    fn wait_for(path: &Path) {
        let deadline = Instant::now() + Duration::from_secs(60);
        while !path.exists() {
            assert!(Instant::now() < deadline, "{}", path.display());
            thread::sleep(Duration::from_millis(5));
        }
    }

    #[test]
    fn builds_of_several_threads_and_processes_never_overlap() {
        if let Some(dir) = test_knobs::os(CHILD) {
            return build_in_threads(Path::new(&dir));
        }
        let temp = tempfile::tempdir().expect("temp dir");
        let dir = temp.path();
        fake_lake(
            dir,
            "mkdir building || exit 1; sleep 0.05; rmdir building; echo \"$*\" >> built",
        );
        let name = "builds_of_several_threads_and_processes_never_overlap";
        let others = [(); 3].map(|()| this_test_in_another_process(name, dir));
        build_in_threads(dir);
        for mut other in others {
            assert!(other.wait().expect("another process").success());
        }
        let built = fs::read_to_string(dir.join("built")).expect("built");
        assert_eq!(built, "build a-model\n".repeat(4 * THREADS));
    }

    #[test]
    fn a_killed_holder_frees_the_lock_as_soon_as_its_lake_has_finished() {
        if let Some(dir) = test_knobs::os(CHILD) {
            return build_in(Path::new(&dir)).expect("killed before this");
        }
        let temp = tempfile::tempdir().expect("temp dir");
        let dir = temp.path();
        fake_lake(
            dir,
            "touch started; while [ -e started ] && [ ! -e finish ]; do sleep 0.01; done; touch finished",
        );
        let name = "a_killed_holder_frees_the_lock_as_soon_as_its_lake_has_finished";
        let mut holder = this_test_in_another_process(name, dir);
        wait_for(&dir.join("started"));
        holder.kill().expect("kill");
        holder.wait().expect("killed");
        let taken = lock_file(dir).expect("lock file").try_lock();
        assert!(matches!(taken, Err(TryLockError::WouldBlock)), "{taken:?}");
        assert!(!dir.join("finished").exists());
        fs::write(dir.join("finish"), "").expect("finish");
        build_in(dir).expect("the lock is free again");
        assert!(dir.join("finished").exists());
    }

    #[test]
    fn a_fake_lake_can_run_while_other_threads_start_processes() {
        thread::scope(|scope| {
            for _ in 0..THREADS {
                scope.spawn(|| {
                    for _ in 0..100 {
                        let temp = tempfile::tempdir().expect("temp dir");
                        fake_lake(temp.path(), "exit 0");
                        build_in(temp.path()).expect("the script is not open for writing");
                    }
                });
            }
        });
    }

    #[test]
    fn a_failed_or_missing_lake_is_an_error_and_frees_the_lock() {
        let temp = tempfile::tempdir().expect("temp dir");
        let dir = temp.path();
        let missing = build_in(dir).expect_err("there is no lake");
        assert_eq!(missing.kind(), io::ErrorKind::NotFound);
        fake_lake(dir, "exit 3");
        let failed = build_in(dir).expect_err("lake fails");
        assert_eq!(
            failed.to_string(),
            format!(
                "lake build [\"a-model\"] in {} failed: exit status: 3",
                dir.display()
            )
        );
        fake_lake(dir, "exit 0");
        build_in(dir).expect("lake succeeds");
    }
}
