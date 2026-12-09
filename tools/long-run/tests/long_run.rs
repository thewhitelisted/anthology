use std::fs;
use std::io::{BufRead, BufReader};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

fn fake_cargo(dir: &Path, script: &str) -> std::path::PathBuf {
    let cargo = dir.join("fake-cargo");
    fs::write(&cargo, format!("#!/bin/sh\n{script}\n")).expect("script");
    fs::set_permissions(&cargo, fs::Permissions::from_mode(0o755)).expect("chmod");
    cargo
}

fn fake_rustc(dir: &Path) -> std::path::PathBuf {
    let rustc = dir.join("fake-rustc");
    fs::write(&rustc, "#!/bin/sh\necho \"rustc 9.9.9 ($*)\"\n").expect("script");
    fs::set_permissions(&rustc, fs::Permissions::from_mode(0o755)).expect("chmod");
    rustc
}

fn long_run(dir: &Path, script: &str, env: &[(&str, &str)], args: &[&str]) -> Output {
    long_run_command(dir, script, env, args)
        .output()
        .expect("long-run starts")
}

fn long_run_command(dir: &Path, script: &str, env: &[(&str, &str)], args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_long-run"));
    for (name, _) in std::env::vars_os() {
        let name = name.to_string_lossy();
        if long_run::RECORDED_PREFIXES
            .iter()
            .any(|prefix| name.starts_with(prefix))
        {
            command.env_remove(name.as_ref());
        }
    }
    command
        .args(args)
        .envs(env.iter().copied())
        .env("CARGO", fake_cargo(dir, script))
        .env("RUSTC", fake_rustc(dir))
        .env("GITHUB_SHA", "0123abc")
        .current_dir(dir);
    command
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

#[test]
fn a_failing_test_leaves_its_seed_name_and_reproduction_in_the_run_folder() {
    let dir = tempfile::tempdir().expect("temp dir");
    let script = "echo \"args $*\"\necho 'test lean_diff::fails ... FAILED' >&2\nexit 101";
    let env = [("ANTHOLOGY_SEED", "77"), ("ANTHOLOGY_SCALE", "3")];
    let args = [
        "parse",
        "--",
        "test",
        "-p",
        "anthology-parse",
        "--",
        "--include-ignored",
    ];
    let output = long_run(dir.path(), script, &env, &args);
    assert!(!output.status.success());
    let run = dir.path().join("long-run/parse");
    let header = read(&run.join("run.txt"));
    assert_eq!(
        header,
        "long run: parse\ncommit: 0123abc\ntoolchain: rustc 9.9.9 (-V)\nANTHOLOGY_SCALE=3\nANTHOLOGY_SEED=77\ncommand: \
         ANTHOLOGY_SCALE=3 ANTHOLOGY_SEED=77 cargo test -p anthology-parse -- --include-ignored\n"
    );
    let log = read(&run.join("output.log"));
    assert_eq!(
        log,
        "args test -p anthology-parse -- --include-ignored\ntest lean_diff::fails ... FAILED\n"
    );
    let failures = read(&run.join("failures.txt"));
    assert!(failures.starts_with(&header), "{failures}");
    assert!(
        failures.contains(
            "\nfailed: lean_diff::fails\nreproduce: ANTHOLOGY_SCALE=3 ANTHOLOGY_SEED=77 cargo test \
             -p anthology-parse -- --include-ignored --exact lean_diff::fails\n"
        ),
        "{failures}"
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("failed: lean_diff::fails"));
}

#[test]
fn a_run_passes_only_with_every_expected_line() {
    let line = "large exhaustive: 2349710 questions compared";
    let args = ["links", "--expect", line, "--", "test"];
    let env = [("ANTHOLOGY_SEED", "5")];
    for (printed, clean) in [
        (line.to_owned(), true),
        (line.replace("2349710", "323584"), false),
        (
            "small exhaustive: 323584 questions compared".to_owned(),
            false,
        ),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let output = long_run(dir.path(), &format!("echo '{printed}'"), &env, &args);
        assert_eq!(output.status.success(), clean, "{printed}");
        let failures = dir.path().join("long-run/links/failures.txt");
        assert_eq!(failures.exists(), !clean, "{printed}");
        if clean {
            let shown = String::from_utf8_lossy(&output.stdout);
            assert!(shown.ends_with("long run links: clean\n"), "{shown}");
        } else {
            assert!(read(&failures).contains(&format!("the output does not have: {line}")));
        }
    }
}

#[test]
fn a_run_without_a_seed_or_with_an_unknown_knob_does_not_start() {
    for (env, message) in [
        (&[][..], "a long run needs ANTHOLOGY_SEED"),
        (
            &[("ANTHOLOGY_SEED", "1"), ("ANTHOLOGY_LINK_CASES", "9")][..],
            "unknown test knobs are set",
        ),
        (
            &[("ANTHOLOGY_SEED", "1"), ("OTHER_LINKS_SIZE", "large")][..],
            "unknown test knobs are set",
        ),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let output = long_run(dir.path(), "touch started", env, &["parse", "--", "test"]);
        assert!(!output.status.success(), "{env:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.starts_with(message), "{stderr}");
        assert!(!dir.path().join("started").exists(), "{env:?}");
        assert!(!dir.path().join("long-run").exists(), "{env:?}");
    }
}

#[test]
fn cargo_is_started_without_colour_whatever_the_environment_says() {
    let dir = tempfile::tempdir().expect("temp dir");
    let script = "echo \"${CARGO_TERM_COLOR-unset}\" > colour";
    let env = [("ANTHOLOGY_SEED", "1"), ("CARGO_TERM_COLOR", "always")];
    let output = long_run(dir.path(), script, &env, &["parse", "--", "test"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(read(&dir.path().join("colour")), "never\n");
}

#[test]
fn coloured_errors_from_cargo_name_every_failed_binary() {
    let dir = tempfile::tempdir().expect("temp dir");
    let red = r"\033[1m\033[91merror\033[0m";
    let script = format!(
        "printf 'test a::one ... FAILED\\n' >&2\n\
         printf '{red}: test failed, to rerun pass `-p anthology-vault --test a`\\n' >&2\n\
         printf '{red}: test failed, to rerun pass `-p anthology-vault --test crashes`\\n' >&2\n\
         printf '{red}: 2 targets failed:\\n' >&2\n\
         printf '    `-p anthology-vault --test a`\\n    `-p anthology-vault --test crashes`\\n' >&2\n\
         exit 101"
    );
    let env = [("ANTHOLOGY_SEED", "1")];
    let output = long_run(dir.path(), &script, &env, &["vault", "--", "test"]);
    assert!(!output.status.success());
    let failures = read(&dir.path().join("long-run/vault/failures.txt"));
    assert!(failures.contains("\nfailed: a::one\n"), "{failures}");
    assert!(
        failures.ends_with(
            "\ncargo's errors:\n\
             error: test failed, to rerun pass `-p anthology-vault --test a`\n\
             error: test failed, to rerun pass `-p anthology-vault --test crashes`\n\
             error: 2 targets failed:\n    \
             `-p anthology-vault --test a`\n    \
             `-p anthology-vault --test crashes`\n"
        ),
        "{failures}"
    );
}

fn alive(pid: &str) -> bool {
    Command::new("kill")
        .args(["-0", pid])
        .stderr(std::process::Stdio::null())
        .status()
        .expect("kill runs")
        .success()
}

#[test]
fn cargo_is_stopped_when_its_output_cannot_be_kept() {
    let dir = tempfile::tempdir().expect("temp dir");
    fs::create_dir_all(dir.path().join("long-run/stop/output.log")).expect("a folder in the way");
    let script = "echo $$ > pid.tmp && mv pid.tmp pid\nexec sleep 30";
    let env = [("ANTHOLOGY_SEED", "1")];
    let output = long_run(dir.path(), script, &env, &["stop", "--", "test"]);
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("output.log"), "{stderr}");
    assert!(stderr.contains("cargo was stopped"), "{stderr}");
    let pid_file = dir.path().join("pid");
    let started = Instant::now();
    while !pid_file.exists() && started.elapsed() < Duration::from_secs(3) {
        thread::sleep(Duration::from_millis(20));
    }
    if pid_file.exists() {
        let pid = read(&pid_file);
        let pid = pid.trim();
        while alive(pid) && started.elapsed() < Duration::from_secs(10) {
            thread::sleep(Duration::from_millis(20));
        }
        assert!(!alive(pid), "cargo {pid} still runs after long-run gave up");
    }
}

const CARGO_WITH_A_CHILD: &str = "sleep 30 &\n\
    echo \"$$ $!\" > pids.tmp && mv pids.tmp pids\n\
    echo 'Running tests/slow'\n\
    while :; do echo tick; sleep 0.1; done";

fn read_until_running(output: impl std::io::Read) {
    let mut lines = BufReader::new(output).lines();
    loop {
        let line = lines
            .next()
            .expect("long-run shows cargo's output")
            .expect("a line");
        if line.contains("Running tests/slow") {
            return;
        }
    }
}

fn finished_in_time(mut long_run: Child) -> Output {
    let started = Instant::now();
    while long_run.try_wait().expect("try_wait").is_none() {
        if started.elapsed() > Duration::from_secs(20) {
            long_run.kill().expect("kill long-run");
            panic!("long-run did not give up after its output broke");
        }
        thread::sleep(Duration::from_millis(20));
    }
    long_run.wait_with_output().expect("long-run's output")
}

fn left_running(dir: &Path) -> Vec<String> {
    let pids: Vec<String> = read(&dir.join("pids"))
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    let started = Instant::now();
    while pids.iter().any(|pid| alive(pid)) && started.elapsed() < Duration::from_secs(5) {
        thread::sleep(Duration::from_millis(20));
    }
    let running: Vec<String> = pids.into_iter().filter(|pid| alive(pid)).collect();
    for pid in &running {
        Command::new("kill")
            .args(["-KILL", pid])
            .status()
            .expect("kill runs");
    }
    running
}

#[test]
fn cargo_and_its_children_are_stopped_when_the_log_breaks() {
    let dir = tempfile::tempdir().expect("temp dir");
    let log = dir.path().join("long-run/fifo/output.log");
    fs::create_dir_all(log.parent().expect("a folder")).expect("folder");
    assert!(
        Command::new("mkfifo")
            .arg(&log)
            .status()
            .expect("mkfifo runs")
            .success()
    );
    let reader = thread::spawn(move || read_until_running(fs::File::open(&log).expect("fifo")));
    let long_run = long_run_command(
        dir.path(),
        CARGO_WITH_A_CHILD,
        &[("ANTHOLOGY_SEED", "1")],
        &["fifo", "--", "test"],
    )
    .stdout(Stdio::null())
    .stderr(Stdio::piped())
    .spawn()
    .expect("long-run starts");
    reader.join().expect("the reader saw cargo start");
    let output = finished_in_time(long_run);
    let running = left_running(dir.path());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("output.log"), "{stderr}");
    assert!(stderr.contains("cargo was stopped"), "{stderr}");
    assert_eq!(running, [""; 0], "still running after long-run gave up");
}

#[test]
fn cargo_and_its_children_are_stopped_when_long_runs_own_output_breaks() {
    let dir = tempfile::tempdir().expect("temp dir");
    let mut long_run = long_run_command(
        dir.path(),
        CARGO_WITH_A_CHILD,
        &[("ANTHOLOGY_SEED", "1")],
        &["headpipe", "--", "test"],
    )
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .expect("long-run starts");
    read_until_running(long_run.stdout.take().expect("stdout"));
    let output = finished_in_time(long_run);
    let running = left_running(dir.path());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("long-run's own output"), "{stderr}");
    assert!(stderr.contains("cargo was stopped"), "{stderr}");
    assert_eq!(running, [""; 0], "still running after long-run gave up");
}
