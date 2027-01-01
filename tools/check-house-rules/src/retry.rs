use serde_json::Value;

use crate::github::{
    MACOS_JOBS, has_runner, has_steps, latest_jobs, list, must_be, says_not_acquired,
};
use crate::workflow;

pub const FOLLOWERS: &[&str] = &["Merge gate", "Rust", "Rust-Lean"];

pub fn dropped_jobs(
    repository: &str,
    run: u64,
    get: &dyn Fn(&str) -> Result<Value, String>,
) -> Result<Vec<String>, String> {
    let mut dropped = Vec::new();
    for job in latest_jobs(repository, run, get)? {
        let name = job["name"].as_str().unwrap_or("a job without a name");
        let conclusion = job["conclusion"].as_str().unwrap_or("no conclusion");
        match conclusion {
            "success" | "skipped" => {}
            "failure" if FOLLOWERS.contains(&name) => {}
            "cancelled" if MACOS_JOBS.contains(&name) && !has_runner(&job) && !has_steps(&job) => {
                let id = job["id"].as_u64().ok_or("the job has no id")?;
                let notes = get(&format!(
                    "repos/{repository}/check-runs/{id}/annotations?per_page=100"
                ))?;
                if !says_not_acquired(&notes) {
                    return Err(format!("{name} was cancelled, not dropped"));
                }
                dropped.push(name.to_owned());
            }
            _ => return Err(format!("{name} ended with {conclusion}")),
        }
    }
    if dropped.is_empty() {
        return Err("no macOS job was dropped".to_owned());
    }
    let answer = get(&format!(
        "repos/{repository}/actions/workflows/ci.yml/runs?per_page=100"
    ))?;
    let runs = list(&answer, "workflow_runs")?;
    let this = runs
        .iter()
        .find(|other| other["id"].as_u64() == Some(run))
        .ok_or("the run is not among the newest runs")?;
    must_be(this, "/path", workflow::PATH)?;
    must_be(this, "/head_repository/full_name", repository)?;
    must_be(this, "/status", "completed")?;
    must_be(this, "/conclusion", "failure")?;
    if this["run_attempt"].as_u64() != Some(1) {
        return Err("the run was already tried again".to_owned());
    }
    let number = this["run_number"].as_u64().ok_or("the run has no number")?;
    let superseded = this["event"] != "push"
        && runs.iter().any(|other| {
            other["head_branch"] == this["head_branch"]
                && other["run_number"].as_u64().is_none_or(|n| n > number)
        });
    if superseded {
        return Err("the branch has a newer run".to_owned());
    }
    Ok(dropped)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn world() -> Value {
        let job = |id: u64, name: &str, conclusion: &str| {
            json!({
                "id": id, "name": name, "status": "completed", "conclusion": conclusion,
                "runner_id": 5, "steps": [{"name": "Set up job"}],
            })
        };
        let mut jobs = vec![
            job(1, "Lean", "success"),
            job(2, MACOS_JOBS[0], "cancelled"),
            job(3, MACOS_JOBS[1], "success"),
            job(4, "Same tree", "skipped"),
        ];
        jobs.extend(FOLLOWERS.iter().map(|name| job(5, name, "failure")));
        jobs[1]["runner_id"] = json!(0);
        jobs[1]["steps"] = json!([]);
        json!({
            "jobs": {"total_count": jobs.len(), "jobs": jobs},
            "notes": [
                {
                    "annotation_level": "failure",
                    "message": "The job was not acquired by Runner of type hosted even after multiple attempts",
                },
                {"annotation_level": "notice", "message": "Due to capacity constraints"},
            ],
            "runs": {"workflow_runs": [
                {"id": 11, "run_number": 7, "head_branch": "other"},
                {
                    "id": 10, "run_number": 6, "run_attempt": 1, "head_branch": "fix",
                    "event": "pull_request",
                    "path": workflow::PATH, "status": "completed", "conclusion": "failure",
                    "head_repository": {"full_name": "o/r"},
                },
                {"id": 9, "run_number": 5, "head_branch": "fix"},
            ]},
        })
    }

    fn found(world: &Value) -> Result<Vec<String>, String> {
        dropped_jobs("o/r", 10, &|path| match path {
            "repos/o/r/actions/runs/10/jobs?filter=latest&per_page=100" => {
                Ok(world["jobs"].clone())
            }
            "repos/o/r/check-runs/2/annotations?per_page=100" => match &world["notes"] {
                Value::Null => Err("HTTP 403".to_owned()),
                notes => Ok(notes.clone()),
            },
            "repos/o/r/actions/workflows/ci.yml/runs?per_page=100" => Ok(world["runs"].clone()),
            _ => Err(format!("unexpected request {path}")),
        })
    }

    #[test]
    fn a_macos_job_that_never_got_a_runner_is_tried_again() {
        assert_eq!(found(&world()), Ok(vec![MACOS_JOBS[0].to_owned()]));
        let mut no_runner = world();
        no_runner["jobs"]["jobs"][1]["runner_id"] = json!(null);
        assert!(found(&no_runner).is_ok());
    }

    #[test]
    fn a_newer_push_to_main_does_not_stop_the_retry() {
        let mut newer = world();
        newer["runs"]["workflow_runs"][0]["head_branch"] = json!("fix");
        assert!(found(&newer).is_err());
        newer["runs"]["workflow_runs"][1]["event"] = json!("push");
        assert!(found(&newer).is_ok());
    }

    #[test]
    fn a_run_of_the_same_branch_without_a_number_counts_as_newer() {
        let mut unclear = world();
        unclear["runs"]["workflow_runs"][2]["run_number"] = json!(null);
        assert_eq!(
            found(&unclear),
            Err("the branch has a newer run".to_owned())
        );
    }

    #[test]
    fn a_dropped_job_that_is_not_on_macos_is_not_tried_again() {
        for name in ["Lean", "Rust on Linux", FOLLOWERS[0]] {
            let mut other = world();
            other["jobs"]["jobs"][1]["name"] = json!(name);
            assert_eq!(found(&other), Err(format!("{name} ended with cancelled")));
        }
    }

    #[test]
    fn nothing_else_is_tried_again() {
        for (at, value, reason) in [
            ("/jobs/jobs/0/conclusion", json!("failure"), "Lean ended"),
            ("/jobs/jobs/0/conclusion", json!("cancelled"), "Lean ended"),
            (
                "/jobs/jobs/2/conclusion",
                json!("failure"),
                "Rust-Lean on macOS ended",
            ),
            (
                "/jobs/jobs/2/conclusion",
                json!("cancelled"),
                "Rust-Lean on macOS ended",
            ),
            (
                "/jobs/jobs/1/conclusion",
                json!("failure"),
                "Rust on macOS ended",
            ),
            (
                "/jobs/jobs/1/conclusion",
                json!("timed_out"),
                "Rust on macOS ended",
            ),
            ("/jobs/jobs/1/conclusion", json!(null), "no conclusion"),
            ("/jobs/jobs/1/conclusion", json!("skipped"), "no macOS job"),
            ("/jobs/jobs/1/runner_id", json!(5), "Rust on macOS ended"),
            (
                "/jobs/jobs/1/steps",
                json!([{"name": "Set up job"}]),
                "Rust on macOS ended",
            ),
            ("/jobs/jobs/1/steps", json!(null), "Rust on macOS ended"),
            ("/jobs/jobs/4/conclusion", json!("cancelled"), "ended"),
            ("/jobs/total_count", json!(100), "not complete"),
            ("/notes", json!(null), "HTTP 403"),
            ("/notes", json!([]), "not dropped"),
            ("/notes/0/annotation_level", json!("notice"), "not dropped"),
            (
                "/notes/0/message",
                json!("The operation was canceled."),
                "not dropped",
            ),
            ("/runs/workflow_runs", json!([]), "not among"),
            (
                "/runs/workflow_runs/1/run_attempt",
                json!(2),
                "already tried",
            ),
            (
                "/runs/workflow_runs/1/run_attempt",
                json!(null),
                "already tried",
            ),
            (
                "/runs/workflow_runs/1/status",
                json!("in_progress"),
                "/status",
            ),
            (
                "/runs/workflow_runs/1/conclusion",
                json!("cancelled"),
                "/conclusion",
            ),
            (
                "/runs/workflow_runs/1/head_repository/full_name",
                json!("fork/r"),
                "full_name",
            ),
            (
                "/runs/workflow_runs/1/path",
                json!(".github/workflows/nightly.yml"),
                "/path",
            ),
            (
                "/runs/workflow_runs/0/head_branch",
                json!("fix"),
                "newer run",
            ),
        ] {
            let mut changed = world();
            *changed.pointer_mut(at).expect("the field exists") = value;
            let refused = found(&changed).expect_err(at);
            assert!(refused.contains(reason), "{at}: {refused}");
        }
    }
}
