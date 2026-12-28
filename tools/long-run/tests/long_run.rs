use std::fs;
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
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
    let mut long_run = long_run_command(dir, script, env, args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("long-run starts");
    let mut stdout_pipe = long_run.stdout.take().expect("stdout pipe");
    let mut stderr_pipe = long_run.stderr.take().expect("stderr pipe");
    let stdout_thread = thread::spawn(move || {
        let mut buf = Vec::new();
        stdout_pipe.read_to_end(&mut buf).expect("read stdout");
        buf
    });
    let stderr_thread = thread::spawn(move || {
        let mut buf = Vec::new();
        stderr_pipe.read_to_end(&mut buf).expect("read stderr");
        buf
    });
    let pid = long_run.id().to_string();
    let status = loop {
        if let Some(status) = long_run.try_wait().expect("try_wait") {
            break status;
        }
        if cpu_seconds(&pid) >= 2.0 {
            long_run.kill().expect("kill long-run");
            long_run.wait().expect("wait for long-run");
            panic!("long-run used 2 s of CPU time without ending, so it never will");
        }
        thread::sleep(Duration::from_millis(50));
    };
    let stdout = stdout_thread.join().expect("stdout reader");
    let stderr = stderr_thread.join().expect("stderr reader");
    Output {
        status,
        stdout,
        stderr,
    }
}

fn cpu_seconds(pid: &str) -> f64 {
    let ps = Command::new("ps")
        .args(["-o", "time=", "-p", pid])
        .output()
        .expect("ps runs");
    let time = String::from_utf8_lossy(&ps.stdout);
    time.trim()
        .split(':')
        .filter(|part| !part.is_empty())
        .fold(0.0, |seconds, part| {
            seconds * 60.0
                + part
                    .parse::<f64>()
                    .unwrap_or_else(|error| panic!("ps time {time:?}: {error}"))
        })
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
    let script = "echo $$ > pids.tmp && mv pids.tmp pids\nexec sleep 10";
    let env = [("ANTHOLOGY_SEED", "1")];
    let output = long_run(dir.path(), script, &env, &["stop", "--", "test"]);
    let pid_file = dir.path().join("pids");
    let started = Instant::now();
    while !pid_file.exists() && started.elapsed() < Duration::from_secs(3) {
        thread::sleep(Duration::from_millis(20));
    }
    let running = left_running(dir.path());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("output.log"), "{stderr}");
    assert!(
        stderr.contains("cargo was stopped (signal: 9"),
        "expected SIGKILL in {stderr}"
    );
    assert_eq!(running, [""; 0], "still running after long-run gave up");
}

const CARGO_WITH_A_CHILD: &str = "sleep 30 &\n\
    echo \"$$ $!\" > pids.tmp && mv pids.tmp pids\n\
    echo 'Running tests/slow'\n\
    while :; do echo tick; sleep 0.1; done";

const LONG_RUN_EXITED: &str = "the test saw long-run exit";

fn read_until_running(output: impl Read) -> bool {
    for line in BufReader::new(output).lines() {
        let line = line.expect("a line");
        if line.contains("Running tests/slow") {
            return true;
        }
        if line == LONG_RUN_EXITED {
            return false;
        }
    }
    false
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
    let pids: Vec<String> = match fs::read_to_string(dir.join("pids")) {
        Ok(pids) => pids.split_whitespace().map(str::to_owned).collect(),
        Err(error) if error.kind() == ErrorKind::NotFound => Vec::new(),
        Err(error) => panic!("pids: {error}"),
    };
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

fn fifo_in_place_of_the_log(dir: &Path, name: &str) -> PathBuf {
    let log = dir.join("long-run").join(name).join("output.log");
    fs::create_dir_all(log.parent().expect("a folder")).expect("folder");
    assert!(
        Command::new("mkfifo")
            .arg(&log)
            .status()
            .expect("mkfifo runs")
            .success()
    );
    log
}

fn open_without_waiting(fifo: &Path) -> fs::File {
    fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(fifo)
        .expect("the fifo")
}

#[test]
fn cargo_and_its_children_are_stopped_when_the_log_breaks() {
    let dir = tempfile::tempdir().expect("temp dir");
    let log = fifo_in_place_of_the_log(dir.path(), "fifo");
    let fifo = open_without_waiting(&log);
    let reader = thread::spawn(move || read_until_running(fifo));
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
    let output = finished_in_time(long_run);
    open_without_waiting(&log)
        .write_all(format!("{LONG_RUN_EXITED}\n").as_bytes())
        .expect("write to the fifo");
    let saw_running = reader.join().expect("the reader");
    let running = left_running(dir.path());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        saw_running,
        "long-run exited without writing cargo's output to output.log: {stderr}"
    );
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("output.log"), "{stderr}");
    assert!(
        stderr.contains("cargo was stopped (signal: 9"),
        "expected SIGKILL in {stderr}"
    );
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
    let saw_running = read_until_running(long_run.stdout.take().expect("stdout"));
    let output = finished_in_time(long_run);
    let running = left_running(dir.path());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        saw_running,
        "long-run's output ended before cargo's tests started: {stderr}"
    );
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("long-run's own output"), "{stderr}");
    assert!(stderr.contains("cargo was stopped"), "{stderr}");
    assert_eq!(running, [""; 0], "still running after long-run gave up");
}

fn process_state(pid: &str) -> String {
    let ps = Command::new("ps")
        .args(["-o", "stat=", "-p", pid])
        .output()
        .expect("ps runs");
    String::from_utf8_lossy(&ps.stdout).trim().to_owned()
}

#[test]
fn cargo_that_has_already_ended_is_reaped_when_long_runs_output_breaks() {
    let dir = tempfile::tempdir().expect("temp dir");
    let log = fifo_in_place_of_the_log(dir.path(), "ended");
    let script = "echo $$ > pids.tmp && mv pids.tmp pids\necho 'last line'\nexit 3";
    let mut long_run = long_run_command(
        dir.path(),
        script,
        &[("ANTHOLOGY_SEED", "1")],
        &["ended", "--", "test"],
    )
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .expect("long-run starts");
    let shown = BufReader::new(long_run.stdout.take().expect("stdout"));
    let seed_shown = shown.lines().any(|line| line.expect("a line") == "seed 1");
    let pid_file = dir.path().join("pids");
    while seed_shown && !pid_file.exists() && long_run.try_wait().expect("try_wait").is_none() {
        thread::sleep(Duration::from_millis(20));
    }
    let mut state = String::new();
    if pid_file.exists() {
        let pid = read(&pid_file);
        state = process_state(pid.trim());
        while !state.is_empty() && !state.starts_with('Z') {
            thread::sleep(Duration::from_millis(20));
            state = process_state(pid.trim());
        }
    }
    let fifo = open_without_waiting(&log);
    let output = finished_in_time(long_run);
    drop(fifo);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        state.starts_with('Z'),
        "cargo was not left ended and unreaped while long-run waited for output.log \
         (state {state:?}): {stderr}"
    );
    assert!(!output.status.success(), "{stderr}");
    assert!(stderr.contains("long-run's own output"), "{stderr}");
    let stopped = if cfg!(target_os = "macos") {
        "cargo had already ended (exit status: 3)"
    } else {
        "cargo was stopped (exit status: 3)"
    };
    assert!(stderr.ends_with(&format!("; {stopped}\n")), "{stderr}");
}

#[test]
fn large_output_does_not_deadlock_the_test_helper() {
    let dir = tempfile::tempdir().expect("temp dir");
    let script = "i=0; while [ $i -lt 2000 ]; do printf '%0128d\\n' $i; i=$((i + 1)); done";
    let output = long_run(
        dir.path(),
        script,
        &[("ANTHOLOGY_SEED", "1")],
        &["big", "--", "test"],
    );
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.len() > 200_000);
}

#[test]
fn failing_or_missing_rustc_is_recorded_in_the_header() {
    let dir = tempfile::tempdir().expect("temp dir");
    let bad_rustc = dir.path().join("bad-rustc");
    fs::write(&bad_rustc, "#!/bin/sh\necho 'bad flag' >&2\nexit 2\n").expect("bad rustc");
    fs::set_permissions(&bad_rustc, fs::Permissions::from_mode(0o755)).expect("chmod");
    let output = long_run_command(
        dir.path(),
        "echo ok",
        &[("ANTHOLOGY_SEED", "1")],
        &["bad-rustc", "--", "test"],
    )
    .env("RUSTC", &bad_rustc)
    .output()
    .expect("long-run runs");
    assert!(output.status.success(), "{output:?}");
    let header = read(&dir.path().join("long-run/bad-rustc/run.txt"));
    assert!(
        header.contains("toolchain: unknown: rustc -V failed with exit status: 2: bad flag\n"),
        "{header}"
    );

    let missing_output = long_run_command(
        dir.path(),
        "echo ok",
        &[("ANTHOLOGY_SEED", "1")],
        &["missing-rustc", "--", "test"],
    )
    .env("RUSTC", dir.path().join("no-such-rustc"))
    .output()
    .expect("long-run runs");
    assert!(missing_output.status.success(), "{missing_output:?}");
    let missing_header = read(&dir.path().join("long-run/missing-rustc/run.txt"));
    assert!(
        missing_header.contains("toolchain: unknown: rustc -V did not start:"),
        "{missing_header}"
    );
}

#[test]
fn closed_stdout_before_header_exits_without_panicking() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (reader, writer) = std::io::pipe().expect("pipe");
    drop(reader);
    let output = long_run_command(
        dir.path(),
        "touch started",
        &[("ANTHOLOGY_SEED", "1")],
        &["closed", "--", "test"],
    )
    .stdout(Stdio::from(writer))
    .stderr(Stdio::piped())
    .output()
    .expect("long-run runs");
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("long-run's own output"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
    assert!(!dir.path().join("started").exists());
}
