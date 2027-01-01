use std::collections::{BTreeMap, BTreeSet};

use yaml_rust2::{ScanError, Yaml, YamlLoader};

use crate::required_jobs::{HEADER, Job, REQUIRED_JOBS, RETRY_HEADER, RETRY_JOB};

pub const PATH: &str = ".github/workflows/ci.yml";

pub const RETRY_PATH: &str = ".github/workflows/retry.yml";

const TRIGGERS: &str = "pull_request:\n  types: [opened, synchronize, reopened, ready_for_review]\n\
     push:\n  branches:\n    - main\n";

const EXTRA_TRIGGERS: &[&str] = &["workflow_dispatch", "merge_group"];

const HARMLESS_STEP_KEYS: &[&str] = &["name", "id", "timeout-minutes"];

const HARMLESS_JOB_KEYS: &[&str] = &["name", "timeout-minutes", "steps", "env"];

const HARMLESS_VARIABLES: &[&str] = &["CARGO_NET_OFFLINE", "CARGO_TERM_COLOR", "RUST_BACKTRACE"];

const RULE: &str = "tools/check-house-rules/src/workflow.rs";

const JOBS_RULE: &str = "tools/check-house-rules/src/required_jobs.rs";

const PROTECTION: &str = "A merge waits only for the job Merge gate, which the jobs Rust and \
     Rust-Lean repeat, and that waits only for the jobs in REQUIRED_JOBS.";

pub fn violations(workflow: &str) -> Vec<String> {
    let workflow = match parse(workflow) {
        Ok(workflow) => workflow,
        Err(error) => return vec![format!("{PATH} is not valid YAML: {error}")],
    };
    let mut found = Vec::new();
    if parse(TRIGGERS).is_ok_and(|required| {
        entries_except(&workflow["on"], EXTRA_TRIGGERS) != entries_except(&required, &[])
    }) {
        found.push(format!(
            "{PATH} must have these triggers with no other filter, so that every pull request is \
             checked and marking a draft ready runs the merge gate. Only {EXTRA_TRIGGERS:?} may be \
             added. The rule is TRIGGERS in {RULE}:\n\
             {TRIGGERS}"
        ));
    }
    found.extend(header_violations(PATH, "HEADER", &workflow, HEADER));
    for required in REQUIRED_JOBS {
        let jobs: Vec<(&Yaml, &Yaml)> = workflow["jobs"]
            .as_hash()
            .into_iter()
            .flatten()
            .filter(|(key, job)| shown_name(key, job) == Some(required.name))
            .collect();
        if let [(key, job)] = jobs[..] {
            if key.as_str() != Some(required.key) {
                found.push(format!(
                    "{PATH}: the job {} must have the key `{}`, which the merge gate waits for",
                    required.name, required.key
                ));
            }
            if job["name"] != Yaml::String(required.yaml_name()) {
                found.push(format!(
                    "{PATH}: the job {} must have this name, so that a draft does not report the \
                     check that a merge waits for: {}",
                    required.name,
                    required.yaml_name()
                ));
            }
            found.extend(job_violations(PATH, required, job));
        } else {
            found.push(format!(
                "{PATH} must have exactly one job with `name: {}`. A job without `name` is \
                 named after its key. {PROTECTION}",
                required.name
            ));
        }
    }
    found
}

pub fn retry_violations(workflow: &str) -> Vec<String> {
    let workflow = match parse(workflow) {
        Ok(workflow) => workflow,
        Err(error) => return vec![format!("{RETRY_PATH} is not valid YAML: {error}")],
    };
    let mut found = header_violations(RETRY_PATH, "RETRY_HEADER", &workflow, RETRY_HEADER);
    let jobs = workflow["jobs"].as_hash().map_or(0, |jobs| jobs.len());
    if jobs != 1 {
        found.push(format!(
            "{RETRY_PATH}: only the job {} may use its write permission, but there are {jobs} jobs",
            RETRY_JOB.key
        ));
    }
    let job = &workflow["jobs"][RETRY_JOB.key];
    found.extend(job_violations(RETRY_PATH, &RETRY_JOB, job));
    let steps = job["steps"].as_vec().map_or(0, Vec::len);
    if steps != RETRY_JOB.steps.len() {
        found.push(format!(
            "{RETRY_PATH}: the job {} holds a write token, so it may have only its {} steps, not \
             {steps}",
            RETRY_JOB.key,
            RETRY_JOB.steps.len()
        ));
    }
    found
}

fn header_violations(path: &str, rule: &str, workflow: &Yaml, header: &str) -> Vec<String> {
    let Ok(header) = parse(header) else {
        return vec![format!("{rule} in {JOBS_RULE} is not valid YAML")];
    };
    let mut found: Vec<String> = entries_except(&header, &[])
        .into_iter()
        .filter_map(|(key, value)| Some((key?, value)))
        .filter(|(key, value)| workflow[*key] != **value)
        .map(|(key, _)| format!("{path}: `{key}` must be as in {rule} in {JOBS_RULE}"))
        .collect();
    if is_set(workflow, "defaults") {
        found.push(format!(
            "{path}: `defaults` can hide the failure of a required step: remove it"
        ));
    }
    found.extend(variable_violations(path, "the workflow", &workflow["env"]));
    found
}

fn shown_name<'a>(key: &'a Yaml, job: &'a Yaml) -> Option<&'a str> {
    match &job["name"] {
        Yaml::BadValue | Yaml::Null => key.as_str(),
        name => name.as_str().map(|name| {
            REQUIRED_JOBS
                .iter()
                .find(|required| required.yaml_name() == name)
                .map_or(name, |required| required.name)
        }),
    }
}

fn job_violations(path: &str, required: &Job, job: &Yaml) -> Vec<String> {
    let name = required.name;
    let mut found = variable_violations(path, &format!("the job {name}"), &job["env"]);
    let wanted = parse(required.keys).unwrap_or(Yaml::BadValue);
    let wanted = entries_except(&wanted, &[]);
    let present = entries_except(job, HARMLESS_JOB_KEYS);
    let keys: BTreeSet<Option<&str>> = wanted.keys().chain(present.keys()).copied().collect();
    for key in keys {
        if wanted.get(&key) != present.get(&key) {
            let key = key.unwrap_or("a key that is not text");
            found.push(format!(
                "{path}: `{key}` on the job {name} can skip its required steps, hide their failure \
                 or move them to another platform. These keys and {HARMLESS_JOB_KEYS:?} are \
                 allowed. The rule is in {JOBS_RULE}:\n{}",
                required.keys
            ));
        }
    }
    for step in required.steps {
        if !has_step(job, step) {
            found.push(format!(
                "{path}: the job {name} must have a step with these keys. Only \
                 {HARMLESS_STEP_KEYS:?} may be added. {PROTECTION} If the check itself changes, \
                 change it in {JOBS_RULE} too:\n{step}"
            ));
        }
    }
    found
}

fn variable_violations(path: &str, place: &str, env: &Yaml) -> Vec<String> {
    let refused: Vec<&str> = match env {
        Yaml::BadValue | Yaml::Null => Vec::new(),
        Yaml::Hash(variables) => variables
            .keys()
            .map(|name| name.as_str().unwrap_or("a name that is not text"))
            .filter(|name| !HARMLESS_VARIABLES.contains(name))
            .collect(),
        _ => vec!["an expression"],
    };
    refused
        .into_iter()
        .map(|name| {
            format!(
                "{path}: {name} in `env` of {place} can change how much the required steps test. \
                 Remove it, or set it only on an extra step. If it has no effect on the tests and \
                 lints, add it to HARMLESS_VARIABLES in {RULE}."
            )
        })
        .collect()
}

fn parse(source: &str) -> Result<Yaml, ScanError> {
    let mut documents = YamlLoader::load_from_str(source)?;
    Ok(documents.pop().unwrap_or(Yaml::BadValue))
}

fn is_set(parent: &Yaml, key: &str) -> bool {
    let value = &parent[key];
    !value.is_badvalue() && !is_off(key, value)
}

fn is_off(key: &str, value: &Yaml) -> bool {
    key == "continue-on-error" && value.as_bool() == Some(false)
}

fn has_step(job: &Yaml, required: &str) -> bool {
    parse(required).is_ok_and(|required| {
        let required = entries_except(&required, &[]);
        job["steps"]
            .as_vec()
            .into_iter()
            .flatten()
            .any(|step| entries_except(step, HARMLESS_STEP_KEYS) == required)
    })
}

fn entries_except<'a>(parent: &'a Yaml, ignored: &[&str]) -> BTreeMap<Option<&'a str>, &'a Yaml> {
    parent
        .as_hash()
        .into_iter()
        .flatten()
        .map(|(key, value)| (key.as_str(), value))
        .filter(|(key, value)| !key.is_some_and(|key| ignored.contains(&key) || is_off(key, value)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gate;
    use crate::github::MACOS_JOBS;
    use crate::required_jobs::{
        FAST_CLIPPY, HOUSE_RULES_TESTS, LAYERING_TESTS, LINUX_CLIPPY, LINUX_TESTS, MACOS_CLIPPY,
        MACOS_KEYS, MACOS_TESTS, REPEAT_KEYS,
    };
    use crate::retry::FOLLOWERS;

    fn read(path: &str) -> String {
        std::fs::read_to_string(crate::repository_root().join(path)).expect("it is readable")
    }

    fn ci() -> String {
        read(PATH)
    }

    fn changed(from: &str, to: &str) -> Vec<String> {
        let good = ci();
        assert_eq!(good.matches(from).count(), 1, "{from}");
        violations(&good.replace(from, to))
    }

    fn name_line(job_name: &str) -> String {
        let job = REQUIRED_JOBS.iter().find(|job| job.name == job_name);
        let name = job.expect("a required job").yaml_name();
        format!("    name: {name}\n")
    }

    fn section(job_name: &str) -> String {
        let good = ci();
        let start = good.find(&name_line(job_name)).expect("job header exists");
        let mut lines = good[start..].split_inclusive('\n');
        lines
            .by_ref()
            .take_while(|line| line.starts_with("    ") || *line == "\n")
            .collect()
    }

    fn changed_in_job(job_name: &str, from: &str, to: &str) -> Vec<String> {
        let section = section(job_name);
        assert_eq!(section.matches(from).count(), 1, "{job_name}: {from}");
        changed(&section, &section.replace(from, to))
    }

    fn step_text(section: &str, required: &str) -> String {
        let found: Vec<&str> = section
            .split("      - ")
            .skip(1)
            .map(str::trim_end)
            .filter(|step| {
                let job = parse(&format!("steps:\n      - {step}\n")).expect("the step is YAML");
                has_step(&job, required)
            })
            .collect();
        let [step] = found[..] else {
            panic!("{required}: {found:?}");
        };
        step.to_owned()
    }

    fn required_steps() -> impl Iterator<Item = (&'static str, &'static str, String)> {
        REQUIRED_JOBS.iter().flat_map(|job| {
            let section = section(job.name);
            job.steps
                .iter()
                .map(move |step| (job.name, *step, step_text(&section, step)))
        })
    }

    fn weakened(step: &str) -> Vec<String> {
        let mut found = vec![
            "run: cargo test -p anthology-text --locked".to_owned(),
            format!("{step} || true"),
        ];
        for keys in [
            "if: failure()",
            "\"if\": failure()",
            "continue-on-error: true",
            "continue-on-error: ${{ always() }}",
            "shell: bash {0} || true",
        ] {
            found.push(format!("{step}\n        {keys}"));
        }
        if !step.contains("env:") {
            found.push(format!(
                "{step}\n        env:\n          RUSTFLAGS: --cap-lints allow"
            ));
        }
        found
    }

    fn job_name_violation(job: &str) -> String {
        format!(
            "{PATH} must have exactly one job with `name: {job}`. A job without `name` is named \
             after its key. {PROTECTION}"
        )
    }

    #[test]
    fn the_workflows_in_the_repository_pass() {
        assert_eq!(violations(&ci()), [""; 0]);
        assert_eq!(retry_violations(&read(RETRY_PATH)), [""; 0]);
    }

    #[test]
    fn every_required_step_must_run_as_it_is() {
        for (job, required, step) in required_steps() {
            for to in weakened(&step) {
                let found = changed_in_job(job, &step, &to);
                assert_eq!(found.len(), 1, "{step} -> {to}: {found:?}");
                assert!(found[0].ends_with(required), "{}", found[0]);
            }
            for harmless in [
                "timeout-minutes: 20",
                "continue-on-error: false",
                "id: checked",
            ] {
                if step.contains("id: ") && harmless.starts_with("id") {
                    continue;
                }
                let found = changed_in_job(job, &step, &format!("{step}\n        {harmless}"));
                assert_eq!(found, [""; 0], "{step} {harmless}");
            }
        }
        assert_eq!(changed("        working-directory: lean\n", "").len(), 1);
    }

    #[test]
    fn a_required_step_in_another_job_does_not_count() {
        for (job, required, step) in required_steps() {
            let section = section(job);
            let mut workflow = ci().replace(&section, &section.replace(&step, "run: echo moved"));
            workflow.push_str(&format!(
                "\n  moved:\n    name: Moved\n    runs-on: macos-latest\n    steps:\n      - {step}\n"
            ));
            let found = violations(&workflow);
            assert_eq!(found.len(), 1, "{required}: {found:?}");
            assert!(found[0].contains(PROTECTION), "{}", found[0]);
            assert!(found[0].ends_with(required), "{}", found[0]);
        }
    }

    #[test]
    fn the_required_jobs_keep_their_names_and_keys() {
        for Job { name: job, key, .. } in REQUIRED_JOBS {
            let name = name_line(job);
            for to in [
                format!("    name: {job} checks\n"),
                format!("    name: {}\n", job.to_uppercase()),
                format!("    name: {job} ${{{{ matrix.os }}}}\n"),
                format!("{name}    steps: []\n  copy:\n    name: {job}\n"),
                format!("{name}    steps: []\n  copy:\n{name}"),
            ] {
                assert_eq!(changed(&name, &to), [job_name_violation(job)], "{to}");
            }
            let found = changed(&format!("  {key}:\n{name}"), &format!("  other:\n{name}"));
            assert_eq!(found.len(), 1, "{found:?}");
            assert!(found[0].contains(&format!("must have the key `{key}`")));
        }
    }

    #[test]
    fn a_draft_never_reports_a_check_that_a_merge_waits_for() {
        let on_drafts: Vec<&Job> = REQUIRED_JOBS
            .iter()
            .filter(|job| job.draft_name.is_some())
            .collect();
        assert_eq!(
            on_drafts.iter().map(|job| job.name).collect::<Vec<_>>(),
            FOLLOWERS
        );
        for job in on_drafts {
            let draft = job.draft_name.expect("a name for drafts");
            assert!(REQUIRED_JOBS.iter().all(|other| other.name != draft));
            let plain = format!("    name: {}\n", job.name);
            let found = changed(&name_line(job.name), &plain);
            assert_eq!(found.len(), 1, "{found:?}");
            assert!(found[0].contains("must have this name"), "{}", found[0]);
        }
    }

    #[test]
    fn a_job_without_a_name_is_named_after_its_key() {
        for Job { name: job, .. } in REQUIRED_JOBS {
            let second = |keys: &str| {
                changed(
                    "jobs:\n",
                    &format!("jobs:\n  {job}:\n{keys}    steps: []\n"),
                )
            };
            for no_name in ["", "    name:\n"] {
                assert_eq!(
                    second(no_name),
                    [job_name_violation(job)],
                    "{job} {no_name}"
                );
            }
            for other_name in ["    name: Other\n", "    name: 5\n"] {
                assert_eq!(second(other_name), [""; 0], "{job} {other_name}");
            }
        }
    }

    #[test]
    fn a_job_with_required_steps_must_not_be_skipped_moved_or_renamed() {
        for Job { name: job, .. } in REQUIRED_JOBS {
            let section = section(job);
            let (keys, steps) = section
                .split_once("    steps:\n")
                .expect("the job has steps");
            for (key, value) in [
                ("if", "failure()"),
                ("continue-on-error", "true"),
                ("needs", "other"),
                ("defaults", "{ run: { shell: \"bash {0} || true\" } }"),
                ("strategy", "{ matrix: { os: [a, b] } }"),
                ("runs-on", "self-hosted"),
                ("container", "alpine"),
                ("permissions", "write-all"),
                ("outputs", "{ proved: \"true\" }"),
            ] {
                let mut kept = String::new();
                let mut inside = false;
                for line in keys.split_inclusive('\n') {
                    if !line.starts_with("     ") {
                        inside = line.starts_with(&format!("    {key}:"));
                    }
                    if !inside {
                        kept.push_str(line);
                    }
                }
                let to = format!("{kept}    {key}: {value}\n    steps:\n{steps}");
                let found = changed(&section, &to);
                assert_eq!(found.len(), 1, "{job} {key}: {found:?}");
                let start = format!("{PATH}: `{key}` on the job {job} can skip");
                assert!(found[0].starts_with(&start), "{}", found[0]);
                if kept != keys {
                    let without = changed(&section, &format!("{kept}    steps:\n{steps}"));
                    assert_eq!(without.len(), 1, "{job} without {key}: {without:?}");
                }
            }
            let off = format!("{keys}    continue-on-error: false\n    steps:\n{steps}");
            assert_eq!(changed(&section, &off), [""; 0]);
        }
    }

    #[test]
    fn the_run_name_permissions_and_concurrency_are_fixed() {
        for (from, to, key) in [
            ("github.sha) ||", "github.ref) ||", "run-name"),
            (
                "permissions:\n  contents: read\n\nconcurrency",
                "permissions:\n  contents: write\n\nconcurrency",
                "permissions",
            ),
            (
                "  cancel-in-progress: ${{ github.ref != 'refs/heads/main' }}\n",
                "  cancel-in-progress: true\n",
                "concurrency",
            ),
            (
                "(github.ref == 'refs/heads/main' || github.run_attempt > 1)",
                "github.run_attempt > 1",
                "concurrency",
            ),
            (
                "(github.ref == 'refs/heads/main' || github.run_attempt > 1)",
                "github.ref == 'refs/heads/main'",
                "concurrency",
            ),
        ] {
            let found = changed(from, to);
            assert_eq!(found.len(), 1, "{to}: {found:?}");
            assert!(
                found[0].contains(&format!("`{key}` must be")),
                "{}",
                found[0]
            );
        }
        let defaults = "defaults:\n  run:\n    shell: bash {0} || true\njobs:\n";
        assert_eq!(changed("jobs:\n", defaults).len(), 1);
    }

    #[test]
    fn the_retry_keeps_its_guards() {
        let good = read(RETRY_PATH);
        for step in RETRY_JOB.steps {
            let text = step_text(&good, step);
            assert_eq!(
                retry_violations(&good.replace(&text, "run: echo moved")).len(),
                1
            );
        }
        for (from, to) in [
            ("run_attempt == 1", "run_attempt < 5"),
            ("conclusion == 'failure'", "conclusion != 'success'"),
            ("permissions: {}", "permissions: write-all"),
            ("      checks: read\n", "      checks: write\n"),
            ("workflows: [CI]", "workflows: [CI, Nightly]"),
            (
                "cancel-in-progress: false",
                "cancel-in-progress: ${{ true }}",
            ),
            ("jobs:\n", "jobs:\n  other:\n    steps: []\n"),
            (
                "    steps:\n",
                "    steps:\n      - uses: dtolnay/rust-toolchain@stable\n",
            ),
        ] {
            assert_eq!(good.matches(from).count(), 1, "{from}");
            let found = retry_violations(&good.replace(from, to));
            assert_eq!(found.len(), 1, "{to}: {found:?}");
        }
        for (added, place) in [
            (
                "defaults:\n  run:\n    shell: bash {0} || true\n",
                "`defaults`",
            ),
            (
                "env:\n  CARGO_BUILD_RUSTC_WRAPPER: ./wrap\n",
                "`env` of the workflow",
            ),
            ("env: ${{ fromJSON(vars.ENV) }}\n", "`env` of the workflow"),
        ] {
            let found = retry_violations(&good.replace("jobs:\n", &format!("{added}jobs:\n")));
            assert_eq!(found.len(), 1, "{added}: {found:?}");
            assert!(found[0].starts_with(RETRY_PATH), "{}", found[0]);
            assert!(found[0].contains(place), "{}", found[0]);
        }
        let harmless = good.replace("jobs:\n", "env:\n  CARGO_TERM_COLOR: always\njobs:\n");
        assert_eq!(retry_violations(&harmless), [""; 0]);
        assert_eq!(retry_violations("a: [").len(), 1);
        assert!(!retry_violations("").is_empty());
    }

    #[test]
    fn every_crate_left_out_on_macos_is_checked_on_linux() {
        let named = |command: &'static str, option: &str| -> BTreeSet<&'static str> {
            let words: Vec<&str> = command.split_whitespace().collect();
            words
                .windows(2)
                .filter(|pair| pair[0] == option)
                .map(|pair| pair[1])
                .collect()
        };
        let left_out = named(MACOS_TESTS, "--exclude");
        assert_eq!(named(MACOS_CLIPPY, "--exclude"), left_out);
        let tested: BTreeSet<&str> = [LINUX_TESTS, HOUSE_RULES_TESTS, LAYERING_TESTS]
            .into_iter()
            .flat_map(|command| named(command, "-p"))
            .collect();
        let linted: BTreeSet<&str> = [LINUX_CLIPPY, FAST_CLIPPY]
            .into_iter()
            .flat_map(|command| named(command, "-p"))
            .collect();
        assert_eq!(tested, linted);
        assert!(left_out.is_subset(&tested), "{left_out:?} {tested:?}");
        for platform_dependent in [
            "anthology-app",
            "anthology-cli",
            "anthology-git",
            "anthology-text",
            "anthology-vault",
            "gen-vault",
            "lake-build",
            "long-run",
        ] {
            assert!(!left_out.contains(platform_dependent));
        }
    }

    #[test]
    fn the_merge_gate_waits_for_every_other_required_job() {
        let gate = REQUIRED_JOBS
            .iter()
            .find(|job| job.key == "gate")
            .expect("there is a gate");
        let keys = parse(gate.keys).expect("the keys are YAML");
        let waits_for: BTreeSet<&str> = keys["needs"]
            .as_vec()
            .expect("a list")
            .iter()
            .filter_map(Yaml::as_str)
            .collect();
        let judged: BTreeSet<&str> = gate::LINUX
            .iter()
            .chain(gate::MACOS)
            .chain([&gate::SAME_TREE])
            .copied()
            .collect();
        let others: BTreeSet<&str> = REQUIRED_JOBS
            .iter()
            .filter(|job| job.key != "gate" && job.keys != REPEAT_KEYS)
            .map(|job| job.key)
            .collect();
        assert_eq!(waits_for, others);
        assert_eq!(judged, others);
        let names = |of: &dyn Fn(&Job) -> bool| -> Vec<&str> {
            REQUIRED_JOBS
                .iter()
                .filter(|job| of(job))
                .map(|job| job.name)
                .collect()
        };
        assert_eq!(names(&|job| job.keys == MACOS_KEYS), MACOS_JOBS);
        assert_eq!(
            names(&|job| job.key == "gate" || job.keys == REPEAT_KEYS),
            FOLLOWERS
        );
        assert_eq!(names(&|job| gate::MACOS.contains(&job.key)), MACOS_JOBS);
    }

    #[test]
    fn variables_that_can_change_the_tests_are_refused() {
        let places = [
            ("jobs:\n", "", "the workflow"),
            ("    name: Rust on macOS\n", "    ", "the job Rust on macOS"),
            (&name_line("Merge gate"), "    ", "the job Merge gate"),
            ("    name: Lean\n", "    ", "the job Lean"),
        ];
        for (at, indent, place) in places {
            let with = |env: &str| changed(at, &format!("{indent}env:{env}\n{at}"));
            for name in [
                "PROPTEST_CASES",
                "PROPTEST_RNG_SEED",
                "ANTHOLOGY_CASES",
                "ANTHOLOGY_WATCH_CASES",
                "ANTHOLOGY_LINKS_CASES",
                "ANTHOLOGY_LINKS_SIZE",
                "RUSTFLAGS",
                "CARGO_ENCODED_RUSTFLAGS",
            ] {
                let found = with(&format!(
                    "\n{indent}  CARGO_TERM_COLOR: always\n{indent}  {name}: 1"
                ));
                assert_eq!(found.len(), 1, "{place} {name}: {found:?}");
                let start = format!("{PATH}: {name} in `env` of {place} can change");
                assert!(found[0].starts_with(&start), "{}", found[0]);
            }
            assert_eq!(with(" ${{ fromJSON(vars.ENV) }}").len(), 1);
            assert_eq!(with(""), [""; 0]);
            for name in HARMLESS_VARIABLES {
                assert_eq!(with(&format!("\n{indent}  {name}: 1")), [""; 0]);
            }
        }
    }

    #[test]
    fn only_triggers_that_check_more_may_be_added() {
        let request =
            "  pull_request:\n    types: [opened, synchronize, reopened, ready_for_review]\n";
        let base = ci().replace("  merge_group:\n", "");
        assert_eq!(violations(&base), [""; 0]);
        for harmless in ["workflow_dispatch:", "merge_group:"] {
            assert_eq!(
                violations(&base.replace(request, &format!("{request}  {harmless}\n"))),
                [""; 0]
            );
        }
        for to in [
            "  workflow_dispatch:\n".to_owned(),
            format!("{request}    branches:\n      - main\n"),
            format!("{request}  pull_request_target:\n"),
            format!("{request}  schedule:\n    - cron: \"0 3 * * *\"\n"),
        ] {
            let found = changed(request, &to);
            assert_eq!(found.len(), 1, "{to}");
            assert!(found[0].contains(&format!("The rule is TRIGGERS in {RULE}")));
        }
    }

    #[test]
    fn pull_requests_run_on_exactly_the_four_types() {
        let types = "    types: [opened, synchronize, reopened, ready_for_review]\n";
        assert_eq!(changed(types, types), [""; 0]);
        let block = "    types:\n      - opened\n      - synchronize\n      - reopened\n      - \
                     ready_for_review\n";
        assert_eq!(changed(types, block), [""; 0]);
        for to in [
            "",
            "    types: [synchronize, reopened, ready_for_review]\n",
            "    types: [opened, reopened, ready_for_review]\n",
            "    types: [opened, synchronize, ready_for_review]\n",
            "    types: [opened, synchronize, reopened]\n",
            "    types: [opened, synchronize, reopened, ready_for_review, labeled]\n",
            "    types: [opened, synchronize, reopened, ready_for_review, ready_for_review]\n",
            "    types: [ready_for_review, opened, synchronize, reopened]\n",
            "    types: []\n",
            "    types: opened\n",
            "    types: [opened, synchronize, reopened, ready_for_review]\n    branches:\n      - main\n",
            "    types: [opened, synchronize, reopened, ready_for_review]\n    paths:\n      - lean/**\n",
            "    types: [opened, synchronize, reopened, ready_for_review]\n    branches-ignore:\n      - \
             draft/**\n",
        ] {
            let found = changed(types, to);
            assert_eq!(found.len(), 1, "{to}");
            assert!(found[0].contains(&format!("The rule is TRIGGERS in {RULE}")));
        }
    }

    #[test]
    fn extra_steps_and_jobs_may_have_conditions() {
        let step = "      - name: Save failing seeds\n        if: failure()\n        \
                    continue-on-error: true\n        env:\n          PROPTEST_CASES: 1\n        \
                    uses: actions/upload-artifact@v4\n\n";
        let audit = "      - name: Audit Lean axioms\n";
        for (from, to) in [
            (audit, format!("{step}{audit}")),
            (
                "jobs:\n",
                format!(
                    "jobs:\n  extra:\n    if: github.ref == 'refs/heads/main'\n    needs: rust\n    \
                     env:\n      PROPTEST_CASES: 100000\n    strategy:\n      matrix:\n        os: \
                     [a, b]\n    steps:\n{step}      - run: cargo test --workspace --locked\n\n"
                ),
            ),
        ] {
            assert_eq!(changed(from, &to), [""; 0], "{to}");
        }
    }

    #[test]
    fn a_broken_or_empty_workflow_is_reported() {
        assert_eq!(violations("a: [").len(), 1);
        assert_eq!(violations("").len(), REQUIRED_JOBS.len() + 4);
    }
}
