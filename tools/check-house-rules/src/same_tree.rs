use jiff::SignedDuration;
use serde_json::Value;

use crate::github::{MACOS_JOBS, has_runner, has_steps, latest_jobs, list, must_be, time};
use crate::workflow;

const TESTED: &str = " [tested ";

const OLDEST: SignedDuration = SignedDuration::from_hours(24);

pub fn proof(
    repository: &str,
    pushed: &str,
    this_run: u64,
    get: &dyn Fn(&str) -> Result<Value, String>,
) -> Result<String, String> {
    let pushed = commit(repository, pushed, get)?;
    let [_, head] = &pushed.parents[..] else {
        return Err("the pushed commit is not a merge of one pull request".to_owned());
    };
    let answer = get(&format!(
        "repos/{repository}/actions/workflows/ci.yml/runs?event=pull_request&head_sha={head}&per_page=100"
    ))?;
    let run = list(&answer, "workflow_runs")?
        .iter()
        .max_by_key(|run| run["run_number"].as_u64())
        .ok_or_else(|| format!("no pull request run tested {head}"))?;
    let id = run["id"].as_u64().ok_or("the run has no id")?;
    check_run(repository, head, run).map_err(|reason| format!("run {id}: {reason}"))?;
    let tested = tested_commit(run["display_title"].as_str().unwrap_or_default())
        .ok_or_else(|| format!("run {id} does not name the commit it tested"))?;
    let tested = commit(repository, tested, get)?;
    if tested.parents.get(1) != Some(head) || tested.parents.len() != 2 {
        return Err(format!("run {id} did not test a merge of {head}"));
    }
    if tested.tree != pushed.tree {
        return Err(format!(
            "run {id} tested the tree {}, not {}",
            tested.tree, pushed.tree
        ));
    }
    let now = time(
        &get(&format!("repos/{repository}/actions/runs/{this_run}"))?,
        "run_started_at",
    )?;
    let jobs = latest_jobs(repository, id, get)?;
    for name in MACOS_JOBS {
        let named: Vec<&Value> = jobs.iter().filter(|job| job["name"] == *name).collect();
        let [job] = named[..] else {
            return Err(format!("run {id} has {} jobs named {name}", named.len()));
        };
        must_be(job, "/status", "completed")
            .and_then(|()| must_be(job, "/conclusion", "success"))
            .map_err(|reason| format!("{name} in run {id}: {reason}"))?;
        if !has_runner(job) || !job["steps"].is_array() || !has_steps(job) {
            return Err(format!("{name} in run {id} never ran"));
        }
        let age = now.duration_since(time(job, "started_at")?);
        if age.is_negative() || age > OLDEST {
            return Err(format!(
                "{name} in run {id} started {age:#} before this run"
            ));
        }
    }
    Ok(format!("run {id} passed on the same tree {}", pushed.tree))
}

fn check_run(repository: &str, head: &str, run: &Value) -> Result<(), String> {
    must_be(run, "/event", "pull_request")?;
    must_be(run, "/path", workflow::PATH)?;
    must_be(run, "/head_sha", head)?;
    must_be(run, "/head_repository/full_name", repository)?;
    must_be(run, "/status", "completed")?;
    must_be(run, "/conclusion", "success")
}

struct Commit {
    tree: String,
    parents: Vec<String>,
}

fn commit(
    repository: &str,
    sha: &str,
    get: &dyn Fn(&str) -> Result<Value, String>,
) -> Result<Commit, String> {
    let answer = get(&format!("repos/{repository}/git/commits/{sha}"))?;
    must_be(&answer, "/sha", sha)?;
    let object = |value: &Value| {
        value["sha"]
            .as_str()
            .filter(|sha| is_object_name(sha))
            .map(str::to_owned)
            .ok_or_else(|| format!("commit {sha} has an unreadable tree or parent"))
    };
    Ok(Commit {
        tree: object(&answer["tree"])?,
        parents: list(&answer, "parents")?
            .iter()
            .map(object)
            .collect::<Result<_, _>>()?,
    })
}

fn tested_commit(title: &str) -> Option<&str> {
    let (_, sha) = title.strip_suffix(']')?.rsplit_once(TESTED)?;
    is_object_name(sha).then_some(sha)
}

fn is_object_name(text: &str) -> bool {
    text.len() == 40 && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    const BASE: &str = "1111111111111111111111111111111111111111";
    const HEAD: &str = "2222222222222222222222222222222222222222";
    const PUSHED: &str = "3333333333333333333333333333333333333333";
    const TESTED_SHA: &str = "4444444444444444444444444444444444444444";
    const TREE: &str = "5555555555555555555555555555555555555555";
    const OTHER: &str = "6666666666666666666666666666666666666666";

    fn job(name: &str) -> Value {
        json!({
            "name": name, "status": "completed", "conclusion": "success", "runner_id": 7,
            "started_at": "2026-12-31T14:00:00Z",
            "steps": [{"name": "Set up job", "conclusion": "success"}],
        })
    }

    fn world() -> Value {
        json!({
            "pushed": {"sha": PUSHED, "tree": {"sha": TREE}, "parents": [{"sha": BASE}, {"sha": HEAD}]},
            "tested": {"sha": TESTED_SHA, "tree": {"sha": TREE}, "parents": [{"sha": BASE}, {"sha": HEAD}]},
            "runs": {"workflow_runs": [
                {
                    "id": 9, "run_number": 2, "event": "pull_request", "path": workflow::PATH,
                    "head_sha": HEAD, "head_repository": {"full_name": "o/r"},
                    "status": "completed", "conclusion": "success",
                    "display_title": format!("fix: a [tested {OTHER}] [tested {TESTED_SHA}]"),
                },
                {"id": 8, "run_number": 1, "conclusion": "failure"},
            ]},
            "now": {"run_started_at": "2027-01-01T14:00:00Z"},
            "jobs": {"total_count": 3, "jobs": [job("Lean"), job(MACOS_JOBS[0]), job(MACOS_JOBS[1])]},
        })
    }

    fn answer(world: &Value, path: &str) -> Result<Value, String> {
        let runs = format!(
            "repos/o/r/actions/workflows/ci.yml/runs?event=pull_request&head_sha={HEAD}&per_page=100"
        );
        let key = if path == format!("repos/o/r/git/commits/{PUSHED}") {
            "pushed"
        } else if path == format!("repos/o/r/git/commits/{TESTED_SHA}") {
            "tested"
        } else if path == runs {
            "runs"
        } else if path == "repos/o/r/actions/runs/20" {
            "now"
        } else if path == "repos/o/r/actions/runs/9/jobs?filter=latest&per_page=100" {
            "jobs"
        } else {
            return Err(format!("unexpected request {path}"));
        };
        Ok(world[key].clone())
    }

    fn proved(world: &Value) -> Result<String, String> {
        proof("o/r", PUSHED, 20, &|path| answer(world, path))
    }

    #[test]
    fn the_same_tree_that_passed_every_macos_job_is_proved() {
        assert_eq!(
            proved(&world()),
            Ok(format!("run 9 passed on the same tree {TREE}"))
        );
    }

    #[test]
    fn anything_but_a_real_pass_of_the_same_tree_is_not_proved() {
        for (at, value, reason) in [
            ("/pushed/tree/sha", json!(OTHER), "tested the tree"),
            ("/tested/tree/sha", json!(OTHER), "tested the tree"),
            ("/pushed/sha", json!(OTHER), "/sha is"),
            ("/pushed/tree/sha", json!(null), "unreadable tree"),
            ("/pushed/parents", json!([{"sha": HEAD}]), "not a merge"),
            ("/pushed/parents", json!(null), "no list parents"),
            (
                "/pushed/parents",
                json!([{"sha": BASE}, {"sha": HEAD}, {"sha": OTHER}]),
                "not a merge",
            ),
            (
                "/tested/parents",
                json!([{"sha": HEAD}, {"sha": BASE}]),
                "did not test a merge",
            ),
            (
                "/tested/parents",
                json!([{"sha": BASE}, {"sha": HEAD}, {"sha": OTHER}]),
                "did not test a merge",
            ),
            ("/runs", json!({}), "no list workflow_runs"),
            ("/runs/workflow_runs", json!([]), "no pull request run"),
            ("/runs/workflow_runs/0/event", json!("push"), "/event"),
            (
                "/runs/workflow_runs/0/path",
                json!(".github/workflows/other.yml"),
                "/path",
            ),
            ("/runs/workflow_runs/0/head_sha", json!(OTHER), "/head_sha"),
            (
                "/runs/workflow_runs/0/head_repository/full_name",
                json!("fork/r"),
                "full_name",
            ),
            (
                "/runs/workflow_runs/0/head_repository",
                json!(null),
                "full_name is missing",
            ),
            (
                "/runs/workflow_runs/0/status",
                json!("in_progress"),
                "/status",
            ),
            (
                "/runs/workflow_runs/0/conclusion",
                json!("failure"),
                "/conclusion",
            ),
            (
                "/runs/workflow_runs/0/conclusion",
                json!(null),
                "/conclusion",
            ),
            (
                "/runs/workflow_runs/0/display_title",
                json!("fix: a"),
                "does not name",
            ),
            (
                "/runs/workflow_runs/0/display_title",
                json!("fix: a [tested 44]"),
                "does not name",
            ),
            (
                "/runs/workflow_runs/1/run_number",
                json!(3),
                "run 8: /event is missing",
            ),
            ("/jobs/total_count", json!(4), "not complete"),
            ("/jobs/jobs", json!([]), "not complete"),
            ("/jobs/jobs/1/name", json!("Other"), "0 jobs named"),
            ("/jobs/jobs/0/name", json!(MACOS_JOBS[0]), "2 jobs named"),
            ("/jobs/jobs/1/conclusion", json!("skipped"), "/conclusion"),
            ("/jobs/jobs/2/conclusion", json!("skipped"), "/conclusion"),
            ("/jobs/jobs/1/conclusion", json!("cancelled"), "/conclusion"),
            ("/jobs/jobs/1/conclusion", json!("failure"), "/conclusion"),
            ("/jobs/jobs/1/conclusion", json!("neutral"), "/conclusion"),
            ("/jobs/jobs/1/conclusion", json!(null), "/conclusion"),
            ("/jobs/jobs/1/status", json!("queued"), "/status"),
            ("/jobs/jobs/1/runner_id", json!(0), "never ran"),
            ("/jobs/jobs/1/runner_id", json!(null), "never ran"),
            ("/jobs/jobs/1/steps", json!([]), "never ran"),
            ("/jobs/jobs/1/steps", json!(null), "never ran"),
            (
                "/jobs/jobs/1/started_at",
                json!("2026-12-31T13:59:59Z"),
                "before this run",
            ),
            (
                "/jobs/jobs/2/started_at",
                json!("2026-12-31T13:59:59Z"),
                "before this run",
            ),
            (
                "/jobs/jobs/1/started_at",
                json!("2027-01-01T14:00:01Z"),
                "before this run",
            ),
            ("/jobs/jobs/1/started_at", json!(null), "not a time"),
            ("/now/run_started_at", json!("today"), "not a time"),
            (
                "/now/run_started_at",
                json!("2027-01-01T14:00:01Z"),
                "before this run",
            ),
        ] {
            let mut changed = world();
            *changed.pointer_mut(at).expect("the field exists") = value;
            let refused = proved(&changed).expect_err(at);
            assert!(refused.contains(reason), "{at}: {refused}");
        }
    }

    #[test]
    fn an_error_in_any_request_is_not_a_proof() {
        for broken in ["pushed", "tested", "runs", "now", "jobs"] {
            let good = world();
            let get = |path: &str| {
                let found = answer(&good, path)?;
                if found == good[broken] {
                    return Err("HTTP 403".to_owned());
                }
                Ok(found)
            };
            assert_eq!(
                proof("o/r", PUSHED, 20, &get),
                Err("HTTP 403".to_owned()),
                "{broken}"
            );
            let mut empty = world();
            empty[broken] = json!(null);
            assert!(proved(&empty).is_err(), "{broken}");
        }
    }

    #[test]
    fn the_run_name_in_ci_ends_with_the_commit_that_was_tested() {
        let ci = std::fs::read_to_string(crate::repository_root().join(workflow::PATH))
            .expect("ci.yml is readable");
        assert!(ci.contains(&format!("format('{{0}}{TESTED}{{1}}]'")));
    }
}
