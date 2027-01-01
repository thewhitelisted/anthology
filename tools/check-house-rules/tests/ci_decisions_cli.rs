use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const HEAD: &str = "2222222222222222222222222222222222222222";
const PUSHED: &str = "3333333333333333333333333333333333333333";
const TESTED: &str = "4444444444444444444444444444444444444444";
const TREE: &str = "5555555555555555555555555555555555555555";

struct Runner {
    dir: PathBuf,
}

impl Runner {
    fn new(name: &str, event: &str, gh: &str) -> Self {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("ci_decisions_{}_{name}", std::process::id()));
        fs::create_dir_all(&dir).expect("temp dir");
        fs::write(dir.join("event.json"), event).expect("event");
        fs::write(dir.join("output"), "").expect("output");
        let program = dir.join("gh");
        fs::write(&program, format!("#!/bin/sh\n{gh}\n")).expect("gh");
        fs::set_permissions(&program, fs::Permissions::from_mode(0o755)).expect("chmod");
        Self { dir }
    }

    fn run(&self, args: &[&str], env: &[(&str, &str)]) -> Output {
        let path = std::env::var("PATH").expect("PATH");
        Command::new(env!("CARGO_BIN_EXE_check-house-rules"))
            .args(args)
            .env("PATH", format!("{}:{path}", self.dir.display()))
            .env("GITHUB_REPOSITORY", "o/r")
            .env("GITHUB_SHA", PUSHED)
            .env("GITHUB_RUN_ID", "20")
            .env("GITHUB_REF", "refs/heads/main")
            .env("GITHUB_EVENT_NAME", "push")
            .env("GITHUB_EVENT_PATH", self.dir.join("event.json"))
            .env("GITHUB_OUTPUT", self.dir.join("output"))
            .envs(env.iter().copied())
            .output()
            .expect("check-house-rules runs")
    }

    fn output(&self) -> String {
        fs::read_to_string(self.dir.join("output")).expect("output")
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn gh_that_knows_a_passed_run() -> String {
    let commit = |sha: &str| {
        format!(
            r#"{{"sha":"{sha}","tree":{{"sha":"{TREE}"}},"parents":[{{"sha":"{TESTED}"}},{{"sha":"{HEAD}"}}]}}"#
        )
    };
    let job = |name: &str| {
        format!(
            r#"{{"name":"{name}","status":"completed","conclusion":"success","runner_id":3,"started_at":"2026-12-31T14:00:00Z","steps":[{{}}]}}"#
        )
    };
    format!(
        r#"case "$2" in
*/git/commits/{PUSHED}) echo '{}' ;;
*/git/commits/{TESTED}) echo '{}' ;;
*/ci.yml/runs*) echo '{{"workflow_runs":[{{"id":9,"run_number":1,"event":"pull_request","path":".github/workflows/ci.yml","head_sha":"{HEAD}","head_repository":{{"full_name":"o/r"}},"status":"completed","conclusion":"success","display_title":"fix: a [tested {TESTED}]"}}]}}' ;;
*/actions/runs/20) echo '{{"run_started_at":"2026-12-31T15:00:00Z"}}' ;;
*/runs/9/jobs*) echo '{{"total_count":2,"jobs":[{},{}]}}' ;;
*) exit 1 ;;
esac"#,
        commit(PUSHED),
        commit(TESTED),
        job("Rust on macOS"),
        job("Rust-Lean on macOS"),
    )
}

#[test]
fn the_same_tree_output_is_written_only_after_a_proof() {
    let good = Runner::new("proof", "{}", &gh_that_knows_a_passed_run());
    let output = good.run(&["--same-tree"], &[]);
    assert!(output.status.success(), "{output:?}");
    assert!(stdout(&output).starts_with("the macOS jobs are not needed: run 9"));
    assert_eq!(good.output(), "proved=true\n");

    for (name, gh) in [
        ("forbidden", "echo 'HTTP 403' >&2; exit 1"),
        ("not_json", "echo '<html>'"),
        ("empty", "exit 0"),
        ("wrong", "echo '{}'"),
    ] {
        let bad = Runner::new(name, "{}", gh);
        let output = bad.run(&["--same-tree"], &[]);
        assert!(output.status.success(), "{name}: {output:?}");
        assert!(
            stdout(&output).starts_with("the macOS jobs run in full: "),
            "{name}: {output:?}"
        );
        assert_eq!(bad.output(), "", "{name}");
    }

    for env in [
        ("GITHUB_EVENT_NAME", "merge_group"),
        ("GITHUB_REF", "refs/heads/other"),
    ] {
        let other = Runner::new("other_event", "{}", &gh_that_knows_a_passed_run());
        let output = other.run(&["--same-tree"], &[env]);
        assert!(!output.status.success(), "{env:?}");
        assert_eq!(other.output(), "", "{env:?}");
    }
}

fn needs(macos: &str) -> String {
    let passed = ["fast", "rust-linux", "rust-lean-linux", "lean"]
        .map(|job| format!(r#""{job}":{{"result":"success","outputs":{{}}}}"#))
        .join(",");
    let macos = ["rust-macos", "rust-lean-macos"]
        .map(|job| format!(r#""{job}":{{"result":"{macos}","outputs":{{}}}}"#))
        .join(",");
    format!(r#"{{{passed},{macos},"same-tree":{{"result":"skipped","outputs":{{}}}}}}"#)
}

#[test]
fn the_merge_gate_exits_with_the_verdict() {
    let pull_request = |draft: bool| format!(r#"{{"pull_request":{{"draft":{draft}}}}}"#);
    for (name, event, needs, passes) in [
        ("draft", pull_request(true), needs("skipped"), true),
        (
            "ready_skipped",
            pull_request(false),
            needs("skipped"),
            false,
        ),
        ("ready", pull_request(false), needs("success"), true),
        ("dropped", pull_request(false), needs("cancelled"), false),
        ("no_event", String::new(), needs("success"), false),
        ("no_needs", pull_request(false), String::new(), false),
    ] {
        let runner = Runner::new(name, &event, "exit 1");
        let output = runner.run(
            &["--merge-gate"],
            &[("NEEDS", &needs), ("GITHUB_EVENT_NAME", "pull_request")],
        );
        assert_eq!(output.status.success(), passes, "{name}: {output:?}");
    }
}

fn gh_with_a_dropped_job(dir: &Path, attempt: u32) -> String {
    let posted = dir.display();
    format!(
        r#"case "$*" in
"api --method POST repos/o/r/actions/runs/10/rerun-failed-jobs") echo again >> '{posted}/posted' ;;
*/runs/10/jobs*) echo '{{"total_count":1,"jobs":[{{"id":2,"name":"Rust on macOS","conclusion":"cancelled","runner_id":0,"steps":[]}}]}}' ;;
*/check-runs/2/annotations*) echo '[{{"annotation_level":"failure","message":"The job was not acquired by Runner of type hosted even after multiple attempts"}}]' ;;
*/ci.yml/runs*) echo '{{"workflow_runs":[{{"id":10,"run_number":1,"run_attempt":{attempt},"head_branch":"main","path":".github/workflows/ci.yml","status":"completed","conclusion":"failure","head_repository":{{"full_name":"o/r"}}}}]}}' ;;
*) exit 1 ;;
esac"#
    )
}

#[test]
fn a_dropped_job_is_started_again_exactly_once() {
    for (name, attempt, posted) in [("first", 1, Some("again\n")), ("second", 2, None)] {
        let runner = Runner::new(name, "{}", "");
        let gh = gh_with_a_dropped_job(&runner.dir, attempt);
        fs::write(runner.dir.join("gh"), format!("#!/bin/sh\n{gh}\n")).expect("gh");
        let output = runner.run(&["--retry-dropped", "10"], &[]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            fs::read_to_string(runner.dir.join("posted"))
                .ok()
                .as_deref(),
            posted,
            "{name}: {output:?}"
        );
    }
    let runner = Runner::new("not_a_number", "{}", "exit 0");
    let output = runner.run(&["--retry-dropped", "10/../11"], &[]);
    assert!(!output.status.success());
}
