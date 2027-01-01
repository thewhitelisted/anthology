use serde_json::Value;

pub const LINUX: &[&str] = &["fast", "rust-linux", "rust-lean-linux", "lean"];
pub const MACOS: &[&str] = &["rust-macos", "rust-lean-macos"];
pub const SAME_TREE: &str = "same-tree";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event {
    DraftPullRequest,
    PullRequest,
    PushToMain,
    Other,
}

pub fn event(name: &str, git_ref: &str, payload: &Value) -> Result<Event, String> {
    match (name, git_ref) {
        ("pull_request", _) => match payload["pull_request"]["draft"].as_bool() {
            Some(true) => Ok(Event::DraftPullRequest),
            Some(false) => Ok(Event::PullRequest),
            None => Err("the event does not say whether the pull request is a draft".to_owned()),
        },
        ("push", "refs/heads/main") => Ok(Event::PushToMain),
        _ => Ok(Event::Other),
    }
}

pub fn verdict(event: Event, needs: &Value) -> Result<String, String> {
    let result = |job: &str| needs[job]["result"].as_str().unwrap_or("missing");
    let not_passed = |jobs: &[&str]| -> Vec<String> {
        jobs.iter()
            .filter(|job| result(job) != "success")
            .map(|job| format!("{job}: {}", result(job)))
            .collect()
    };
    let linux = not_passed(LINUX);
    if !linux.is_empty() {
        return Err(format!("not passed: {}", linux.join(", ")));
    }
    if event == Event::DraftPullRequest {
        return Ok(
            "the Linux jobs passed; the macOS jobs wait until the draft is ready".to_owned(),
        );
    }
    let macos = not_passed(MACOS);
    if macos.is_empty() {
        return Ok("every Linux and macOS job passed".to_owned());
    }
    let proved = event == Event::PushToMain
        && result(SAME_TREE) == "success"
        && needs[SAME_TREE]["outputs"]["proved"] == "true"
        && MACOS.iter().all(|job| result(job) == "skipped");
    if proved {
        return Ok("the macOS jobs passed on the same tree in a pull request run".to_owned());
    }
    Err(format!("not passed: {}", macos.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn needs(macos: &str, same_tree: &str, proved: Value) -> Value {
        json!({
            "fast": {"result": "success", "outputs": {}},
            "rust-linux": {"result": "success", "outputs": {}},
            "rust-lean-linux": {"result": "success", "outputs": {}},
            "lean": {"result": "success", "outputs": {}},
            "rust-macos": {"result": macos, "outputs": {}},
            "rust-lean-macos": {"result": macos, "outputs": {}},
            "same-tree": {"result": same_tree, "outputs": {"proved": proved}},
        })
    }

    const EVENTS: [Event; 4] = [
        Event::DraftPullRequest,
        Event::PullRequest,
        Event::PushToMain,
        Event::Other,
    ];

    #[test]
    fn a_draft_needs_the_linux_jobs_and_the_run_after_it_is_ready_the_macos_jobs_too() {
        let draft = json!({"pull_request": {"draft": true}});
        let ready = json!({"pull_request": {"draft": false}});
        let draft = event("pull_request", "refs/pull/197/merge", &draft).expect("draft");
        let ready = event("pull_request", "refs/pull/197/merge", &ready).expect("ready");
        let skipped = needs("skipped", "skipped", json!(null));
        assert!(verdict(draft, &skipped).is_ok());
        assert!(verdict(ready, &skipped).is_err());
        assert!(verdict(ready, &needs("success", "skipped", json!(null))).is_ok());
    }

    #[test]
    fn an_event_that_does_not_say_whether_it_is_a_draft_is_an_error() {
        for payload in [
            json!({}),
            json!(null),
            json!({"pull_request": {"draft": "false"}}),
        ] {
            assert!(event("pull_request", "refs/heads/main", &payload).is_err());
        }
        assert_eq!(
            event("push", "refs/heads/main", &json!({})),
            Ok(Event::PushToMain)
        );
        for (name, git_ref) in [
            ("push", "refs/heads/other"),
            ("merge_group", "refs/heads/main"),
            ("", ""),
        ] {
            assert_eq!(event(name, git_ref, &json!({})), Ok(Event::Other));
        }
    }

    #[test]
    fn every_job_must_have_passed() {
        let good = needs("success", "skipped", json!(null));
        for event in [Event::PullRequest, Event::PushToMain, Event::Other] {
            assert!(verdict(event, &good).is_ok(), "{event:?}");
        }
        for event in EVENTS {
            for job in LINUX.iter().chain(MACOS) {
                if event == Event::DraftPullRequest && MACOS.contains(job) {
                    continue;
                }
                for bad in ["failure", "cancelled", "skipped", "", "Success"] {
                    let mut changed = good.clone();
                    changed[*job]["result"] = json!(bad);
                    assert!(verdict(event, &changed).is_err(), "{event:?} {job} {bad}");
                    changed[SAME_TREE] =
                        json!({"result": "success", "outputs": {"proved": "true"}});
                    assert!(verdict(event, &changed).is_err(), "{event:?} {job} {bad}");
                }
                let mut without = good.clone();
                without.as_object_mut().expect("an object").remove(*job);
                assert!(verdict(event, &without).is_err(), "{event:?} {job}");
            }
            assert!(verdict(event, &json!(null)).is_err());
        }
    }

    #[test]
    fn skipped_macos_jobs_pass_only_on_main_with_a_proof() {
        let proved = needs("skipped", "success", json!("true"));
        for event in [Event::PullRequest, Event::PushToMain, Event::Other] {
            assert_eq!(
                verdict(event, &proved).is_ok(),
                event == Event::PushToMain,
                "{event:?}"
            );
        }
        for (macos, same_tree, output) in [
            ("skipped", "success", json!("")),
            ("skipped", "success", json!("false")),
            ("skipped", "success", json!(null)),
            ("skipped", "success", json!(true)),
            ("skipped", "failure", json!("true")),
            ("skipped", "cancelled", json!("true")),
            ("skipped", "skipped", json!("true")),
            ("cancelled", "success", json!("true")),
            ("failure", "success", json!("true")),
        ] {
            let needs = needs(macos, same_tree, output);
            assert!(verdict(Event::PushToMain, &needs).is_err(), "{needs}");
        }
        let failed_check = needs("success", "failure", json!(null));
        assert!(verdict(Event::PushToMain, &failed_check).is_ok());
    }
}
