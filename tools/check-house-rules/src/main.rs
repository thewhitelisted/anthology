use std::env;
use std::ffi::OsStr;
use std::process::{Command, ExitCode, Stdio};

use check_house_rules::commits::{
    allowed_scopes, message_attribution_violations, message_format_violations,
    strip_commit_msg_comments,
};
use check_house_rules::lean_suites::{
    COMPARISONS, LINKS_SIZE, comparison_command, comparisons_not_passed, links_size,
};
use check_house_rules::pr::pr_event_violations;
use check_house_rules::{repository_root, resolve_repository_root, workflow};
use lake_build::lake_build_with;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        [] => match check() {
            Ok(size) => {
                println!(
                    "{} Lean comparisons passed, the links comparison with {LINKS_SIZE}={size}",
                    COMPARISONS.len()
                );
                ExitCode::SUCCESS
            }
            Err(message) => {
                eprintln!("{message}");
                ExitCode::FAILURE
            }
        },
        ["--commit-msg", path] => match check_commit_msg(path) {
            Ok(()) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("{message}");
                ExitCode::FAILURE
            }
        },
        ["--pr-check"] => match check_pr_from_env() {
            Ok(Some(skipped)) => {
                println!("{skipped}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("{message}");
                ExitCode::FAILURE
            }
        },
        ["--pr-event", path] => match check_pr_event(path) {
            Ok(()) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("{message}");
                ExitCode::FAILURE
            }
        },
        _ => {
            eprintln!(
                "usage: check-house-rules [--commit-msg <path> | --pr-check | --pr-event <path>]"
            );
            ExitCode::FAILURE
        }
    }
}

fn check_pr_from_env() -> Result<Option<String>, String> {
    let event_name = env::var("GITHUB_EVENT_NAME").ok();
    if event_name.as_deref() != Some("pull_request") {
        let label = event_name.as_deref().unwrap_or("unset");
        return Ok(Some(format!("PR check skipped (event: {label})")));
    }
    let event_path = env::var("GITHUB_EVENT_PATH")
        .map_err(|_| "GITHUB_EVENT_PATH is not set for pull_request event".to_owned())?;
    check_pr_event(&event_path)?;
    Ok(None)
}

fn check_pr_event(path: &str) -> Result<(), String> {
    let root = resolve_repository_root()?;
    let event_json = std::fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    let scopes = allowed_scopes(&root)?;
    let violations = pr_event_violations(&event_json, &scopes)?;
    if !violations.is_empty() {
        return Err(violations.join("\n\n"));
    }
    Ok(())
}

fn check_commit_msg(path: &str) -> Result<(), String> {
    let root = resolve_repository_root()?;
    let raw = std::fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    let message = strip_commit_msg_comments(&raw);
    let is_merge = Command::new("git")
        .args(["rev-parse", "-q", "--verify", "MERGE_HEAD"])
        .current_dir(&root)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());
    let scopes = allowed_scopes(&root)?;
    let mut violations = message_attribution_violations(&message);
    violations.extend(message_format_violations(&message, is_merge, &scopes));
    if !violations.is_empty() {
        return Err(violations.join("\n\n"));
    }
    Ok(())
}

fn check() -> Result<&'static str, String> {
    let unknown = test_knobs::unknown_knobs(env::vars_os().map(|(name, _)| name));
    if !unknown.is_empty() {
        return Err(format!(
            "unknown test knobs are set, so the comparisons would not be the ones asked for:\n{}",
            unknown.join("\n")
        ));
    }
    let size = links_size(env::var_os(LINKS_SIZE))?;
    let root = repository_root();
    let ci = std::fs::read_to_string(root.join(workflow::PATH))
        .map_err(|error| format!("{}: {error}", workflow::PATH))?;
    let unchecked = workflow::violations(&ci);
    if !unchecked.is_empty() {
        return Err(unchecked.join("\n"));
    }
    lake_build_with(OsStr::new("lake"), &root.join("lean"), &[]).map_err(|error| {
        format!("the Lean models were not built, so nothing was compared: {error}")
    })?;
    let output = comparison_command(&root, COMPARISONS, size)
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| format!("cargo did not start: {error}"))?;
    let report = String::from_utf8_lossy(&output.stdout);
    println!("{report}");
    let missing = comparisons_not_passed(COMPARISONS, &report);
    if !missing.is_empty() {
        return Err(format!(
            "these tests did not pass exactly once, see COMPARISONS in lean_suites.rs:\n{}",
            missing.join("\n")
        ));
    }
    if !output.status.success() {
        return Err("every Lean comparison passed, but cargo test failed".to_owned());
    }
    Ok(size)
}
