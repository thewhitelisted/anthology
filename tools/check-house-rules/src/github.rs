use std::process::Command;

use jiff::Timestamp;
use serde_json::Value;

pub const MACOS_JOBS: &[&str] = &["Rust on macOS", "Rust-Lean on macOS"];

const NOT_ACQUIRED: &str = "The job was not acquired by Runner of type hosted";

pub fn api(path: &str) -> Result<Value, String> {
    let output = Command::new("gh")
        .args(["api", path])
        .output()
        .map_err(|error| format!("gh did not start: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "gh api {path} failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    serde_json::from_slice(&output.stdout).map_err(|error| format!("gh api {path}: {error}"))
}

pub fn rerun_failed_jobs(repository: &str, run: u64) -> Result<(), String> {
    let path = format!("repos/{repository}/actions/runs/{run}/rerun-failed-jobs");
    let status = Command::new("gh")
        .args(["api", "--method", "POST", &path])
        .status()
        .map_err(|error| format!("gh did not start: {error}"))?;
    status
        .success()
        .then_some(())
        .ok_or_else(|| format!("gh api {path} failed: {status}"))
}

pub fn must_be(value: &Value, key: &str, wanted: &str) -> Result<(), String> {
    let found = value.pointer(key);
    if found.and_then(Value::as_str) == Some(wanted) {
        return Ok(());
    }
    let found = found.map_or_else(|| "missing".to_owned(), Value::to_string);
    Err(format!("{key} is {found}, not {wanted:?}"))
}

pub fn time(value: &Value, key: &str) -> Result<Timestamp, String> {
    let text = value[key].as_str().unwrap_or_default();
    text.parse()
        .map_err(|error| format!("{key} is not a time: {error}"))
}

pub fn list<'a>(answer: &'a Value, key: &str) -> Result<&'a [Value], String> {
    answer[key]
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| format!("the answer has no list {key}"))
}

pub fn latest_jobs(
    repository: &str,
    run: u64,
    get: &dyn Fn(&str) -> Result<Value, String>,
) -> Result<Vec<Value>, String> {
    let path = format!("repos/{repository}/actions/runs/{run}/jobs?filter=latest&per_page=100");
    let answer = get(&path)?;
    let jobs = list(&answer, "jobs")?;
    if jobs.is_empty() || answer["total_count"].as_u64() != Some(jobs.len() as u64) {
        return Err(format!("the list of jobs of run {run} is not complete"));
    }
    Ok(jobs.to_vec())
}

pub fn has_steps(job: &Value) -> bool {
    job["steps"]
        .as_array()
        .is_none_or(|steps| !steps.is_empty())
}

pub fn has_runner(job: &Value) -> bool {
    job["runner_id"].as_u64().is_some_and(|runner| runner > 0)
}

pub fn says_not_acquired(annotations: &Value) -> bool {
    annotations.as_array().into_iter().flatten().any(|note| {
        note["annotation_level"] == "failure"
            && note["message"]
                .as_str()
                .is_some_and(|message| message.starts_with(NOT_ACQUIRED))
    })
}
