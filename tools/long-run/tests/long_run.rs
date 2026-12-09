use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Output};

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
        .current_dir(dir)
        .output()
        .expect("long-run starts")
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
