use crate::required_jobs::{MACOS_TESTS, NIGHTLY_MACOS_KEYS, NIGHTLY_PORTABLE_KEYS};
use crate::workflow::{entries_except, has_step, parse};

pub const PATH: &str = ".github/workflows/nightly.yml";

const JOB: &str = "macos";

const HARMLESS_JOB_KEYS: &[&str] = &["name", "timeout-minutes", "steps", "env"];

const CHECKS_OF_THE_REPOSITORY: &[&str] = &["check-house-rules", "check-layering"];

pub(crate) fn named<'a>(command: &'a str, option: &str) -> Vec<&'a str> {
    let words: Vec<&str> = command.split_whitespace().collect();
    words
        .windows(2)
        .filter(|pair| pair[0] == option)
        .map(|pair| pair[1])
        .collect()
}

pub fn violations(workflow: &str) -> Vec<String> {
    violations_for(workflow, MACOS_TESTS)
}

fn violations_for(workflow: &str, macos_tests: &str) -> Vec<String> {
    let (workflow, keys) = match (parse(workflow), parse(NIGHTLY_MACOS_KEYS)) {
        (Ok(workflow), Ok(keys)) => (workflow, keys),
        (Err(error), _) | (_, Err(error)) => {
            return vec![format!("{PATH} is not valid YAML: {error}")];
        }
    };
    let job = &workflow["jobs"][JOB];
    let mut found = Vec::new();
    if entries_except(job, HARMLESS_JOB_KEYS) != entries_except(&keys, &[]) {
        found.push(format!(
            "{PATH}: the job `{JOB}` may have only {HARMLESS_JOB_KEYS:?} and these keys, so that \
             it always runs on macOS:\n{NIGHTLY_MACOS_KEYS}"
        ));
    }
    let step = portable_step(macos_tests);
    if !has_step(job, &step) {
        found.push(format!(
            "{PATH}: the job `{JOB}` must test every crate that the job Rust on macOS leaves out, \
             except {CHECKS_OF_THE_REPOSITORY:?}, in a step with these keys:\n{step}"
        ));
    }
    found
}

fn portable_step(macos_tests: &str) -> String {
    let crates: String = named(macos_tests, "--exclude")
        .into_iter()
        .filter(|name| !CHECKS_OF_THE_REPOSITORY.contains(name))
        .map(|name| format!(" -p {name}"))
        .collect();
    format!("{NIGHTLY_PORTABLE_KEYS}{crates}")
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    fn nightly() -> String {
        std::fs::read_to_string(crate::repository_root().join(PATH)).expect("it is readable")
    }

    fn portable_crates() -> BTreeSet<&'static str> {
        named(MACOS_TESTS, "--exclude")
            .into_iter()
            .filter(|name| !CHECKS_OF_THE_REPOSITORY.contains(name))
            .collect()
    }

    #[test]
    fn the_nightly_in_the_repository_passes() {
        assert_eq!(violations(&nightly()), [""; 0]);
    }

    #[test]
    fn every_crate_left_out_on_macos_must_stay_in_the_nightly() {
        let good = nightly();
        let start = good.find("id: portable").expect("the step exists");
        let (before, step) = good.split_at(start);
        let crates = portable_crates();
        assert!(crates.contains("anthology-vim"), "{crates:?}");
        for name in crates {
            let option = format!(" -p {name}");
            assert_eq!(step.matches(&option).count(), 1, "{name}");
            let found = violations(&format!("{before}{}", step.replace(&option, "")));
            assert_eq!(found.len(), 1, "{name}: {found:?}");
            assert!(found[0].contains(&option), "{}", found[0]);
        }
    }

    #[test]
    fn a_crate_newly_left_out_on_macos_must_join_the_nightly() {
        let more = MACOS_TESTS.replace("--locked", "--exclude anthology-text --locked");
        let found = violations_for(&nightly(), &more);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains(" -p anthology-text"), "{}", found[0]);
    }

    #[test]
    fn the_nightly_step_must_run_on_macos_and_fail_when_a_test_fails() {
        let good = nightly();
        let start = good.find("\n  macos:\n").expect("the job exists");
        let (before, job) = good.split_at(start);
        for (from, to) in [
            ("runs-on: macos-latest", "runs-on: ubuntu-latest"),
            ("    needs: seed\n", "    needs: seed\n    if: false\n"),
            (
                "    needs: seed\n",
                "    needs: seed\n    continue-on-error: true\n",
            ),
            (
                "        id: portable\n",
                "        id: portable\n        continue-on-error: true\n",
            ),
            ("portable --\n", "portable -- --version\n"),
            (
                "-p anthology-parse -p anthology-math",
                "-p anthology-parse --exclude anthology-math",
            ),
        ] {
            let at = job.find(from).expect("the text exists");
            let changed = format!("{before}{}{to}{}", &job[..at], &job[at + from.len()..]);
            assert_eq!(violations(&changed).len(), 1, "{to}");
        }
        assert_eq!(violations("a: [").len(), 1);
        assert_eq!(violations("").len(), 2);
    }
}
