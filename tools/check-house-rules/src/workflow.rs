use std::collections::{BTreeMap, BTreeSet};

use yaml_rust2::{ScanError, Yaml, YamlLoader};

pub const PATH: &str = ".github/workflows/ci.yml";

const REQUIRED_STEPS: &[&str] = &[
    "run: cargo fmt --all --check",
    "run: cargo clippy --workspace --all-targets --locked -- -D warnings",
    "run: cargo test --workspace --locked",
    "run: cargo test -p check-layering --locked",
    "run: cargo run --locked -p check-house-rules",
    "run: lake build\nworking-directory: lean",
    "run: tools/lean-audit.sh",
];

const TRIGGERS: &str = "pull_request:\npush:\n  branches:\n    - main\n";

const LABEL_KEYS: &[&str] = &["name", "id"];

const SKIPPING_JOB_KEYS: &[&str] = &["if", "continue-on-error", "needs", "defaults"];

pub fn violations(workflow: &str) -> Vec<String> {
    let workflow = match parse(workflow) {
        Ok(workflow) => workflow,
        Err(error) => return vec![format!("{PATH} is not valid YAML: {error}")],
    };
    let mut found = BTreeSet::new();
    if Ok(&workflow["on"]) != parse(TRIGGERS).as_ref() {
        found.insert(format!(
            "{PATH} must have exactly these triggers, so that every pull request is checked:\n\
             {TRIGGERS}"
        ));
    }
    if !workflow["defaults"].is_badvalue() {
        found.insert(format!(
            "{PATH}: `defaults` can hide the failure of a required step: remove it"
        ));
    }
    for required in REQUIRED_STEPS {
        let jobs: Vec<(&str, &Yaml)> = workflow["jobs"]
            .as_hash()
            .into_iter()
            .flatten()
            .filter(|(_, job)| has_step(job, required))
            .map(|(name, job)| (name.as_str().unwrap_or_default(), job))
            .collect();
        if jobs.is_empty() {
            found.insert(format!(
                "{PATH} must have a step with these keys and no others except {LABEL_KEYS:?}. If \
                 the check itself changes, change REQUIRED_STEPS in workflow.rs too:\n{required}"
            ));
        }
        if jobs.iter().all(|(_, job)| !skipping_keys(job).is_empty()) {
            for (name, job) in jobs {
                found.insert(format!(
                    "{PATH}: {:?} on the job {name:?} can skip its required steps or hide their \
                     failure: remove it, or move the steps that need it to another job",
                    skipping_keys(job)
                ));
            }
        }
    }
    found.into_iter().collect()
}

fn parse(source: &str) -> Result<Yaml, ScanError> {
    let mut documents = YamlLoader::load_from_str(source)?;
    Ok(documents.pop().unwrap_or(Yaml::BadValue))
}

fn has_step(job: &Yaml, required: &str) -> bool {
    parse(required).is_ok_and(|required| {
        job["steps"]
            .as_vec()
            .into_iter()
            .flatten()
            .any(|step| keys_but_labels(step) == keys_but_labels(&required))
    })
}

fn keys_but_labels(step: &Yaml) -> BTreeMap<&Yaml, &Yaml> {
    step.as_hash()
        .into_iter()
        .flatten()
        .filter(|(key, _)| !key.as_str().is_some_and(|key| LABEL_KEYS.contains(&key)))
        .collect()
}

fn skipping_keys(job: &Yaml) -> Vec<&'static str> {
    SKIPPING_JOB_KEYS
        .iter()
        .copied()
        .filter(|key| !job[*key].is_badvalue())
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

    #[test]
    fn ci_must_run_the_comparisons_on_every_pull_request() {
        assert_eq!(violations(&ci()), [""; 0]);
        let run = "        run: cargo run --locked -p check-house-rules\n";
        let job = "    name: Rust\n";
        for (from, to) in [
            (
                run,
                "        run: cargo test -p strata-parse -- --ignored\n".to_owned(),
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
            (job, format!("{job}    if: false\n")),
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
        for required in REQUIRED_STEPS {
            let command = required
                .lines()
                .find(|line| line.starts_with("run: "))
                .expect("a required step runs a command");
            let line = format!("        {command}\n");
            for to in [
                String::new(),
                "        run: cargo test -p strata-text --locked\n".to_owned(),
                format!("        {command} || true\n"),
                format!("{line}        if: failure()\n"),
                format!("{line}        \"if\": failure()\n"),
                format!("{line}        continue-on-error: true\n"),
                format!("{line}        shell: bash {{0}} || true\n"),
                format!("{line}        env:\n          RUSTFLAGS: --cap-lints allow\n"),
            ] {
                let found = changed(&line, &to);
                assert_eq!(found.len(), 1, "{command} -> {to}");
                assert!(found[0].ends_with(required), "{}", found[0]);
            }
        }
        assert_eq!(changed("        working-directory: lean\n", "").len(), 1);
    }

    #[test]
    fn a_job_with_required_steps_must_not_be_skipped() {
        for job in ["Rust", "Lean"] {
            for key in [
                "if: failure()",
                "continue-on-error: true",
                "needs: other",
                "defaults: { run: { shell: \"bash {0} || true\" } }",
            ] {
                let name = format!("    name: {job}\n");
                let found = changed(&name, &format!("{name}    {key}\n"));
                assert_eq!(found.len(), 1, "{job} {key}: {found:?}");
                let (key, _) = key.split_once(':').expect("a key");
                let (expected, _) = found[0].split_once(" can skip").expect("says why");
                let job = job.to_lowercase();
                assert_eq!(expected, format!("{PATH}: [{key:?}] on the job {job:?}"));
            }
        }
    }

    #[test]
    fn extra_steps_and_jobs_may_have_conditions() {
        let step = "      - name: Save failing seeds\n        if: failure()\n        \
                    continue-on-error: true\n        uses: actions/upload-artifact@v4\n\n";
        let layering = "      - name: Check crate layering\n";
        let audit = "      - name: Audit Lean axioms\n";
        for (from, to) in [
            (layering, format!("{step}{layering}")),
            (audit, format!("{step}{audit}")),
            (layering, format!("{layering}        id: layering\n")),
            (
                "jobs:\n",
                format!(
                    "jobs:\n  extra:\n    if: github.ref == 'refs/heads/main'\n    needs: rust\n    \
                     steps:\n{step}      - run: cargo test --workspace --locked\n\n"
                ),
            ),
        ] {
            assert_eq!(changed(from, &to), [""; 0], "{to}");
        }
    }

    #[test]
    fn a_broken_or_empty_workflow_is_reported() {
        assert_eq!(violations("a: [").len(), 1);
        assert_eq!(violations("").len(), REQUIRED_STEPS.len() + 1);
    }
}
