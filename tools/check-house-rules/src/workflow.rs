use std::collections::BTreeMap;

use yaml_rust2::{ScanError, Yaml, YamlLoader};

pub const PATH: &str = ".github/workflows/ci.yml";

const REQUIRED_JOBS: &[(&str, &[&str])] = &[
    (
        "Rust",
        &[
            "run: cargo run --locked -p check-house-rules -- --pr-check",
            "run: cargo fmt --all --check",
            "run: cargo clippy --workspace --all-targets --locked -- -D warnings",
            "run: cargo test --workspace --locked",
            "run: cargo test -p check-layering --locked",
        ],
    ),
    (
        "Rust-Lean",
        &["run: cargo run --locked -p check-house-rules"],
    ),
    (
        "Lean",
        &[
            "run: lake build\nworking-directory: lean",
            "run: tools/lean-audit.sh",
        ],
    ),
];

const TRIGGERS: &str = "pull_request:\n  types: [opened, synchronize, reopened, ready_for_review]\n\
     push:\n  branches:\n    - main\n";

const EXTRA_TRIGGERS: &[&str] = &["workflow_dispatch", "merge_group"];

const HARMLESS_STEP_KEYS: &[&str] = &["name", "id", "timeout-minutes"];

const REFUSED_JOB_KEYS: &[&str] = &["if", "continue-on-error", "needs", "defaults", "strategy"];

const ALLOWED_DRAFT_SKIP_IF: &str =
    "github.event_name != 'pull_request' || !github.event.pull_request.draft";

const DRAFT_SKIP_JOBS: &[&str] = &["Rust", "Rust-Lean"];

const HARMLESS_VARIABLES: &[&str] = &["CARGO_NET_OFFLINE", "CARGO_TERM_COLOR", "RUST_BACKTRACE"];

const RULE: &str = "tools/check-house-rules/src/workflow.rs";

const PROTECTION: &str = "Branch protection on main waits only for the jobs named Rust, Rust-Lean, \
     and Lean, so a check that fails in any other job does not stop a merge.";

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
    if is_set(&workflow, "defaults") {
        found.push(format!(
            "{PATH}: `defaults` can hide the failure of a required step: remove it"
        ));
    }
    found.extend(variable_violations("the workflow", &workflow["env"]));
    for (name, steps) in REQUIRED_JOBS {
        let jobs: Vec<&Yaml> = workflow["jobs"]
            .as_hash()
            .into_iter()
            .flatten()
            .filter(|(key, job)| shown_name(key, job) == Some(name))
            .map(|(_, job)| job)
            .collect();
        if let [job] = jobs[..] {
            found.extend(job_violations(name, job, steps));
        } else {
            found.push(format!(
                "{PATH} must have exactly one job with `name: {name}`. A job without `name` is \
                 named after its key. {PROTECTION}"
            ));
        }
    }
    found
}

fn shown_name<'a>(key: &'a Yaml, job: &'a Yaml) -> Option<&'a str> {
    match &job["name"] {
        Yaml::BadValue | Yaml::Null => key.as_str(),
        name => name.as_str(),
    }
}

fn job_violations(name: &str, job: &Yaml, steps: &[&str]) -> Vec<String> {
    let mut found = variable_violations(&format!("the job {name}"), &job["env"]);
    for key in REFUSED_JOB_KEYS.iter().filter(|key| {
        is_set(job, key)
            && !(**key == "if"
                && DRAFT_SKIP_JOBS.contains(&name)
                && job["if"].as_str() == Some(ALLOWED_DRAFT_SKIP_IF))
    }) {
        found.push(format!(
            "{PATH}: `{key}` on the job {name} can skip its required steps, hide their failure or \
             change the name of the job. Remove `{key}`. The required steps must stay in this job; \
             only other work may move to a job of its own."
        ));
    }
    for required in steps {
        if !has_step(job, required) {
            found.push(format!(
                "{PATH}: the job {name} must have a step with these keys. Only \
                 {HARMLESS_STEP_KEYS:?} may be added. {PROTECTION} If the check itself changes, \
                 change REQUIRED_JOBS in {RULE} too:\n{required}"
            ));
        }
    }
    found
}

fn variable_violations(place: &str, env: &Yaml) -> Vec<String> {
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
                "{PATH}: {name} in `env` of {place} can change how much the required steps test. \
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

    fn ci() -> String {
        std::fs::read_to_string(crate::repository_root().join(PATH)).expect("ci.yml is readable")
    }

    fn changed(from: &str, to: &str) -> Vec<String> {
        let good = ci();
        assert_eq!(good.matches(from).count(), 1, "{from}");
        violations(&good.replace(from, to))
    }

    fn changed_in_job(job_name: &str, from: &str, to: &str) -> Vec<String> {
        let good = ci();
        let header = format!("    name: {job_name}\n");
        let start = good.find(&header).expect("job header exists");
        let rest = &good[start..];
        let end = rest[header.len()..]
            .match_indices("\n  ")
            .find(|&(offset, _)| {
                rest[header.len() + offset + 3..]
                    .chars()
                    .next()
                    .is_some_and(|ch| ch != ' ' && ch != '\n')
            })
            .map_or(good.len(), |(offset, _)| start + header.len() + offset);
        let section = &good[start..end];
        assert_eq!(section.matches(from).count(), 1, "{job_name}: {from}");
        let mut mutated = String::with_capacity(good.len() + to.len());
        mutated.push_str(&good[..start]);
        mutated.push_str(&section.replace(from, to));
        mutated.push_str(&good[end..]);
        violations(&mutated)
    }

    fn job_name_violation(job: &str) -> String {
        format!(
            "{PATH} must have exactly one job with `name: {job}`. A job without `name` is named \
             after its key. {PROTECTION}"
        )
    }

    fn required_lines() -> Vec<(&'static str, &'static str, String)> {
        REQUIRED_JOBS
            .iter()
            .flat_map(|(job, steps)| steps.iter().map(move |required| (*job, *required)))
            .map(|(job, required)| {
                let command = required.lines().next().expect("the command comes first");
                (job, required, format!("        {command}\n"))
            })
            .collect()
    }

    #[test]
    fn ci_must_run_the_comparisons_on_every_pull_request() {
        assert_eq!(violations(&ci()), [""; 0]);
        let run = "        run: cargo run --locked -p check-house-rules\n";
        let job = "    name: Rust-Lean\n";
        for (from, to) in [
            (
                run,
                "        run: cargo test -p anthology-parse -- --ignored\n".to_owned(),
            ),
            (run, run.replace("rules\n", "rules -- --skip watch\n")),
            (run, run.replace("rules\n", "rules || true\n")),
            (
                run,
                format!("{run}        if: github.ref == 'refs/heads/main'\n"),
            ),
            (run, format!("{run}        continue-on-error: true\n")),
            (
                run,
                format!("{run}        env:\n          LAKE: \"true\"\n"),
            ),
            (run, String::new()),
            (
                &format!("{job}    if: {ALLOWED_DRAFT_SKIP_IF}\n"),
                format!("{job}    if: false\n"),
            ),
            (job, format!("{job}    \"continue-on-error\": true\n")),
            (
                "jobs:\n",
                "defaults:\n  run:\n    shell: bash {0} || true\njobs:\n".to_owned(),
            ),
            ("  pull_request:\n", String::new()),
            (
                "  pull_request:\n",
                "  pull_request:\n    paths:\n      - crates/**\n".to_owned(),
            ),
        ] {
            assert!(!changed(from, &to).is_empty(), "{from} -> {to}");
        }
    }

    #[test]
    fn every_required_step_must_run_as_it_is() {
        for (job, required, line) in required_lines() {
            let command = line.trim();
            for to in [
                String::new(),
                "        run: cargo test -p anthology-text --locked\n".to_owned(),
                format!("        {command} || true\n"),
                format!("{line}        if: failure()\n"),
                format!("{line}        \"if\": failure()\n"),
                format!("{line}        continue-on-error: true\n"),
                format!("{line}        continue-on-error: ${{{{ always() }}}}\n"),
                format!("{line}        shell: bash {{0}} || true\n"),
                format!("{line}        env:\n          RUSTFLAGS: --cap-lints allow\n"),
            ] {
                let found = changed_in_job(job, &line, &to);
                assert_eq!(found.len(), 1, "{command} -> {to}");
                assert!(found[0].ends_with(required), "{}", found[0]);
            }
            for harmless in [
                "timeout-minutes: 20",
                "continue-on-error: false",
                "id: checked",
            ] {
                let found = changed_in_job(job, &line, &format!("{line}        {harmless}\n"));
                assert_eq!(found, [""; 0], "{command} {harmless}");
            }
        }
        assert_eq!(changed("        working-directory: lean\n", "").len(), 1);
    }

    #[test]
    fn a_required_step_in_another_job_does_not_count() {
        for (_, required, line) in required_lines() {
            let mut workflow = ci().replace(&line, "        run: echo moved\n");
            workflow
                .push_str("\n  moved:\n    name: Moved\n    runs-on: macos-latest\n    steps:\n");
            let step = required.replace('\n', "\n        ");
            workflow.push_str(&format!("      - {step}\n"));
            let found = violations(&workflow);
            assert_eq!(found.len(), 1, "{required}: {found:?}");
            assert!(found[0].contains(PROTECTION), "{}", found[0]);
            assert!(found[0].ends_with(required), "{}", found[0]);
        }
    }

    #[test]
    fn the_required_jobs_keep_the_names_that_branch_protection_uses() {
        for job in ["Rust", "Rust-Lean", "Lean"] {
            let name = format!("    name: {job}\n");
            for to in [
                String::new(),
                format!("    name: {job} checks\n"),
                format!("    name: {}\n", job.to_lowercase()),
                format!("    name: {job} ${{{{ matrix.os }}}}\n"),
                format!("{name}    steps: []\n  copy:\n{name}"),
            ] {
                assert_eq!(changed(&name, &to), [job_name_violation(job)], "{to}");
            }
        }
    }

    #[test]
    fn a_job_without_a_name_is_named_after_its_key() {
        for job in ["Rust", "Rust-Lean", "Lean"] {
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
            let with_name = format!("  {}:\n    name: {job}\n", job.to_lowercase());
            assert_eq!(changed(&with_name, &format!("  {job}:\n")), [""; 0]);
        }
    }

    #[test]
    fn a_job_with_required_steps_must_not_be_skipped_or_renamed() {
        for job in ["Rust", "Rust-Lean", "Lean"] {
            let name = format!("    name: {job}\n");
            let draft_if = format!("{name}    if: {ALLOWED_DRAFT_SKIP_IF}\n");
            for (key, value) in [
                ("if", "failure()"),
                ("continue-on-error", "true"),
                ("needs", "other"),
                ("defaults", "{ run: { shell: \"bash {0} || true\" } }"),
                ("strategy", "{ matrix: { os: [a, b] } }"),
            ] {
                let found = if key == "if" && DRAFT_SKIP_JOBS.contains(&job) {
                    changed(&draft_if, &format!("{name}    if: {value}\n"))
                } else {
                    changed(&name, &format!("{name}    {key}: {value}\n"))
                };
                assert_eq!(found.len(), 1, "{job} {key}: {found:?}");
                let start = format!("{PATH}: `{key}` on the job {job} can skip");
                assert!(found[0].starts_with(&start), "{}", found[0]);
                assert!(found[0].contains("The required steps must stay in this job"));
            }
            if !DRAFT_SKIP_JOBS.contains(&job) {
                let found = changed(&name, &draft_if);
                assert_eq!(found.len(), 1, "{job} draft skip: {found:?}");
            }
            let off = format!("{name}    continue-on-error: false\n");
            assert_eq!(changed(&name, &off), [""; 0]);
        }
    }

    #[test]
    fn variables_that_can_change_the_tests_are_refused() {
        let places = [
            ("jobs:\n", "", "the workflow"),
            ("    name: Rust\n", "    ", "the job Rust"),
            ("    name: Rust-Lean\n", "    ", "the job Rust-Lean"),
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
        let layering = "      - name: Check crate layering\n";
        let compare = "      - name: Compare Rust with the Lean models\n";
        let audit = "      - name: Audit Lean axioms\n";
        for (from, to) in [
            (layering, format!("{step}{layering}")),
            (compare, format!("{step}{compare}")),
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
        assert_eq!(violations("").len(), REQUIRED_JOBS.len() + 1);
    }
}
