use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

use serde_json::json;

fn run_cli(args: &[&str], env: &[(&str, &str)], remove_env: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_check-house-rules"));
    command.env_remove("CARGO_MANIFEST_DIR");
    for key in remove_env {
        command.env_remove(key);
    }
    for (key, value) in env {
        command.env(key, value);
    }
    command.args(args).output().expect("check-house-rules runs")
}

fn write_event(name: &str, content: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(&dir).expect("temp dir exists");
    let path = dir.join(format!("pr_event_{}_{name}.json", std::process::id()));
    fs::write(&path, content).expect("temp pr event written");
    path
}

const VALID_BODY: &str = "\
## What & Why
- Enforce PR metadata in CI.

## Decisions & Risks
None

## Verified
- `cargo test -p check-house-rules --locked`
";

#[test]
fn valid_pr_event_exits_zero() {
    let payload = json!({
        "pull_request": {
            "title": "feat(check-house-rules): enforce PR metadata checks",
            "body": VALID_BODY,
        }
    })
    .to_string();
    let path = write_event("valid", &payload);
    let output = run_cli(
        &["--pr-event", path.to_str().expect("UTF-8 path")],
        &[],
        &["GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH"],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[test]
fn invalid_pr_event_exits_nonzero_with_diagnostics() {
    let payload = json!({
        "pull_request": {
            "title": "Bad PR title.",
            "body": "## What & Why\n- detail\n",
        }
    })
    .to_string();
    let path = write_event("invalid", &payload);
    let output = run_cli(
        &["--pr-event", path.to_str().expect("UTF-8 path")],
        &[],
        &["GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH"],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("PR title:"), "{stderr}");
    assert!(
        stderr.contains("missing required section \"## Decisions & Risks\""),
        "{stderr}"
    );
    assert!(
        stderr.contains("missing required section \"## Verified\""),
        "{stderr}"
    );
    assert!(stderr.contains("## What & Why\n- ..."), "{stderr}");
}

#[test]
fn pr_check_validates_pull_request_event_from_env() {
    let valid_payload = json!({
        "pull_request": {
            "title": "feat(check-house-rules): enforce PR metadata checks",
            "body": VALID_BODY,
        }
    })
    .to_string();
    let valid_path = write_event("env_valid", &valid_payload);
    let output = run_cli(
        &["--pr-check"],
        &[
            ("GITHUB_EVENT_NAME", "pull_request"),
            (
                "GITHUB_EVENT_PATH",
                valid_path.to_str().expect("UTF-8 path"),
            ),
        ],
        &[],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(output.stderr.is_empty());

    let invalid_payload = json!({
        "pull_request": {
            "title": "feat(check-house-rules): enforce PR metadata checks",
            "body": null,
        }
    })
    .to_string();
    let invalid_path = write_event("env_invalid", &invalid_payload);
    let output = run_cli(
        &["--pr-check"],
        &[
            ("GITHUB_EVENT_NAME", "pull_request"),
            (
                "GITHUB_EVENT_PATH",
                invalid_path.to_str().expect("UTF-8 path"),
            ),
        ],
        &[],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(
        stderr.contains("missing required section \"## What & Why\""),
        "{stderr}"
    );
}

#[test]
fn pr_check_errors_when_event_path_missing_for_pull_request() {
    let output = run_cli(
        &["--pr-check"],
        &[("GITHUB_EVENT_NAME", "pull_request")],
        &["GITHUB_EVENT_PATH"],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("GITHUB_EVENT_PATH"), "{stderr}");
}

#[test]
fn pr_check_skips_non_pull_request_events() {
    let output = run_cli(
        &["--pr-check"],
        &[("GITHUB_EVENT_NAME", "push")],
        &["GITHUB_EVENT_PATH"],
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(
        stdout.contains("PR check skipped (event: push)"),
        "{stdout}"
    );
    assert!(stderr.is_empty());

    let unset = run_cli(
        &["--pr-check"],
        &[],
        &["GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH"],
    );
    let stdout = String::from_utf8_lossy(&unset.stdout);
    let stderr = String::from_utf8_lossy(&unset.stderr);
    assert!(unset.status.success(), "{stderr}");
    assert!(
        stdout.contains("PR check skipped (event: unset)"),
        "{stdout}"
    );
}

#[test]
fn bad_pr_cli_arguments_exit_nonzero_with_usage() {
    for args in [
        &["--pr-event"][..],
        &["--pr-check", "extra"][..],
        &["--pr-event", "a", "b"][..],
    ] {
        let output = run_cli(args, &[], &["GITHUB_EVENT_NAME", "GITHUB_EVENT_PATH"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{args:?}");
        assert!(stderr.contains("usage:"), "{args:?}: {stderr}");
        assert!(stderr.contains("--pr-check"), "{args:?}: {stderr}");
        assert!(stderr.contains("--pr-event"), "{args:?}: {stderr}");
    }
}
