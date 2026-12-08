use std::collections::{BTreeMap, BTreeSet};

use crate::scan::has_word;

pub const COMPARISONS: &[(&str, &str)] = &[
    ("strata-model", "lean_model_matches_rust"),
    ("strata-watch-model", "lean_watch_model_matches_rust"),
    ("strata-agenda-model", "agenda_index_matches_lean_model"),
    ("strata-parse-model", "lean_diff::lean_model_matches_rust"),
    (
        "strata-parse-check",
        "lean_diff::t2b_checker_accepts_the_spec_examples_and_enumerated_documents_and_catches_every_wrong_builder",
    ),
];

const CI_STEP: &str = "
      - name: Compare Rust with the Lean models
        run: cargo run --locked -p check-house-rules

";

const CI_TRIGGERS: &str = "
on:
  pull_request:
  push:
    branches:
      - main

";

const SKIPPING_KEYS: &[&str] = &["if", "continue-on-error", "defaults"];

pub struct LeanTree<'a> {
    pub lakefile: &'a str,
    pub audit: &'a str,
    pub workflow: &'a str,
    pub comparisons: &'a [(&'a str, &'a str)],
    pub modules: BTreeMap<String, String>,
    pub rust: &'a [String],
}

pub fn violations(tree: &LeanTree) -> Vec<String> {
    let mut found = Vec::new();
    let programs = values(tree.lakefile, "[[lean_exe]]", "root = ");
    let suites: BTreeSet<&str> = tree
        .modules
        .keys()
        .filter_map(|module| module.split('.').next())
        .filter(|name| *name != "Audit" && !programs.contains(name))
        .collect();
    let libraries = values(tree.lakefile, "[[lean_lib]]", "name = ");
    let executables = values(tree.lakefile, "[[lean_exe]]", "name = ");
    let default_targets = default_targets(tree.lakefile);
    let audited = imports(tree.audit);
    for suite in &suites {
        if !libraries.contains(suite) {
            found.push(format!(
                "lean/{suite}: add a [[lean_lib]] for it to lakefile.toml"
            ));
        }
        if !audited.contains(suite) {
            found.push(format!(
                "lean/Audit.lean does not import {suite}: run tools/lean-audit.sh --write"
            ));
        }
        let reached = reachable(suite, &tree.modules);
        for module in tree.modules.keys() {
            let inside = module
                .strip_prefix(suite)
                .is_some_and(|rest| rest.starts_with('.'));
            if inside && !reached.contains(module.as_str()) {
                found.push(format!(
                    "{module} is not built or audited: import it from lean/{suite}.lean"
                ));
            }
        }
    }
    for target in libraries.iter().chain(&executables) {
        if !default_targets.contains(target) {
            found.push(format!(
                "{target} is not built in CI: add it to defaultTargets in lakefile.toml"
            ));
        }
    }
    for executable in &executables {
        let tests: Vec<&str> = tree
            .comparisons
            .iter()
            .filter(|(program, _)| program == executable)
            .map(|(_, test)| *test)
            .collect();
        let uses = |test: &&str| {
            tree.rust.iter().any(|source| {
                run_by(test, source)
                    .iter()
                    .any(|body| has_word(body, executable))
            })
        };
        if tests.is_empty() || !tests.iter().all(uses) {
            found.push(format!(
                "no test in COMPARISONS runs {executable}: add one that is #[ignore]d and uses the \
                 program directly or through functions of the same file"
            ));
        }
    }
    found.extend(workflow_violations(tree.workflow));
    found
}

fn workflow_violations(workflow: &str) -> Vec<String> {
    let mut found = Vec::new();
    for (what, text) in [("step", CI_STEP), ("triggers", CI_TRIGGERS)] {
        if !format!("{workflow}\n").contains(text) {
            found.push(format!(
                "ci.yml must have exactly these {what}, so that every pull request compares Rust \
                 with the Lean models:{text}"
            ));
        }
    }
    for (index, line) in workflow.lines().enumerate() {
        let key = line.trim_start_matches([' ', '-', '"', '\'']);
        let key = key.split([':', '"', '\'']).next().unwrap_or_default();
        if SKIPPING_KEYS.contains(&key) {
            found.push(format!(
                "ci.yml:{}: `{key}` can skip a check or hide its failure: remove it",
                index + 1
            ));
        }
    }
    found
}

pub fn comparisons_not_passed<'a>(
    comparisons: &[(&str, &'a str)],
    test_output: &str,
) -> Vec<&'a str> {
    comparisons
        .iter()
        .map(|(_, test)| *test)
        .filter(|test| {
            let passed = format!("test {test} ... ok");
            test_output.lines().filter(|line| *line == passed).count() != 1
        })
        .collect()
}

fn run_by<'a>(test: &str, source: &'a str) -> Vec<&'a str> {
    fn name(body: &str) -> &str {
        body.split(['(', '<']).next().unwrap_or_default()
    }
    let test = test.rsplit("::").next().unwrap_or_default();
    let parts: Vec<&str> = source.split("fn ").collect();
    let mut open: Vec<&str> = parts
        .windows(2)
        .filter(|pair| {
            let attributes = pair[0].rsplit('}').next().unwrap_or_default();
            attributes.contains("#[test]")
                && attributes.contains("#[ignore")
                && name(pair[1]) == test
        })
        .map(|pair| pair[1])
        .collect();
    let mut run = Vec::new();
    while let Some(body) = open.pop() {
        if !run.contains(&body) {
            run.push(body);
            open.extend(parts[1..].iter().filter(|part| has_word(body, name(part))));
        }
    }
    run
}

fn values<'a>(lakefile: &'a str, table: &str, key: &str) -> Vec<&'a str> {
    let mut inside = false;
    let mut found = Vec::new();
    for line in lakefile.lines().map(str::trim) {
        if line.starts_with('[') {
            inside = line == table;
        } else if inside && let Some(value) = line.strip_prefix(key) {
            found.push(value.trim_matches('"'));
        }
    }
    found
}

fn default_targets(lakefile: &str) -> Vec<&str> {
    let Some((_, rest)) = lakefile.split_once("defaultTargets = [") else {
        return Vec::new();
    };
    let list = rest.split(']').next().unwrap_or_default();
    list.split(',')
        .map(|name| name.trim().trim_matches('"'))
        .collect()
}

fn imports(source: &str) -> Vec<&str> {
    source
        .lines()
        .filter_map(|line| line.strip_prefix("import "))
        .map(str::trim)
        .collect()
}

fn reachable<'a>(root: &'a str, modules: &'a BTreeMap<String, String>) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut open = vec![root];
    while let Some(module) = open.pop() {
        if let Some(source) = modules.get(module)
            && seen.insert(module)
        {
            open.extend(imports(source));
        }
    }
    seen
}

#[cfg(test)]
mod tests {
    use super::*;

    const LAKEFILE: &str = r#"
defaultTargets = ["A", "B", "a-model"]

[[lean_lib]]
name = "A"

[[lean_lib]]
name = "B"

[[lean_exe]]
name = "a-model"
root = "Main"
"#;

    fn check(lakefile: &str, audit: &str, modules: &[(&str, &str)], rust: &str) -> Vec<String> {
        violations(&LeanTree {
            lakefile,
            audit,
            workflow: include_str!("../../../.github/workflows/ci.yml"),
            comparisons: &[("a-model", "a_matches_rust"), ("a-soak", "deep::soak")],
            modules: modules
                .iter()
                .map(|(name, source)| ((*name).to_owned(), (*source).to_owned()))
                .collect(),
            rust: &[rust.to_owned()],
        })
    }

    const MODULES: &[(&str, &str)] = &[
        ("A", "import A.Model\nimport A.Theorems\n"),
        ("A.Model", ""),
        ("A.Theorems", "import A.Model\n"),
        ("B", "import B.Deep.One\n"),
        ("B.Deep.One", ""),
        ("Main", "import A\n"),
    ];
    const AUDIT: &str = "import A\nimport B\n";
    const RUST: &str = "fn ask() { Command::new(\"a-model\") }\n\
                        #[test]\n#[ignore = \"slow\"]\nfn a_matches_rust() { ask() }\n\
                        #[test]\n#[ignore]\nfn other() { Command::new(\"a-new\") }\n";

    #[test]
    fn a_covered_tree_passes() {
        assert_eq!(check(LAKEFILE, AUDIT, MODULES, RUST), [""; 0]);
    }

    #[test]
    fn each_gap_is_reported() {
        let new_suite = [MODULES, &[("C", "import C.Model\n"), ("C.Model", "")]].concat();
        assert_eq!(
            check(LAKEFILE, AUDIT, &new_suite, RUST),
            [
                "lean/C: add a [[lean_lib]] for it to lakefile.toml",
                "lean/Audit.lean does not import C: run tools/lean-audit.sh --write",
            ]
        );
        let single_file = [MODULES, &[("C", "theorem t : True := trivial\n")]].concat();
        assert_eq!(check(LAKEFILE, AUDIT, &single_file, RUST).len(), 2);
        let orphan = [MODULES, &[("A.Orphan", "import A.Model\n")]].concat();
        assert_eq!(
            check(LAKEFILE, AUDIT, &orphan, RUST),
            ["A.Orphan is not built or audited: import it from lean/A.lean"]
        );
        let untargeted = LAKEFILE.replace(", \"a-model\"]", "]");
        assert_eq!(
            check(&untargeted, AUDIT, MODULES, RUST),
            ["a-model is not built in CI: add it to defaultTargets in lakefile.toml"]
        );
        for rust in [
            "",
            "fn a_matches_rust() { \"a-model\" }",
            "#[test]\nfn a_matches_rust() { \"a-model\" }",
            "#[test]\n#[ignore]\nfn other() { \"a-model\" }",
            "#[test]\n#[ignore]\nfn a_matches_rust() {}\n\
             #[test]\n#[ignore]\nfn other() { \"a-model\" }",
        ] {
            let found = check(LAKEFILE, AUDIT, MODULES, rust);
            assert_eq!(found.len(), 1, "{rust}");
            assert!(found[0].starts_with("no test in COMPARISONS runs a-model"));
        }
    }

    #[test]
    fn each_program_needs_its_own_comparison() {
        for (program, test) in [("a-soak", "soak"), ("a-new", "other")] {
            let lakefile = LAKEFILE
                .replace("\"a-model\"]", &format!("\"a-model\", \"{program}\"]"))
                + &format!("\n[[lean_exe]]\nname = \"{program}\"\nroot = \"Main\"\n");
            let found = check(&lakefile, AUDIT, MODULES, RUST);
            assert_eq!(found.len(), 1, "{program}");
            assert!(found[0].starts_with(&format!("no test in COMPARISONS runs {program}")));
            let run = format!("{RUST}#[test]\n#[ignore]\nfn {test}() {{ \"{program}\" }}\n");
            let found = check(&lakefile, AUDIT, MODULES, &run);
            assert_eq!(found.is_empty(), program == "a-soak", "{found:?}");
        }
    }

    #[test]
    fn ci_must_run_the_comparisons_on_every_pull_request() {
        let good = include_str!("../../../.github/workflows/ci.yml");
        assert_eq!(workflow_violations(good), [""; 0]);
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
            assert_eq!(good.matches(from).count(), 1, "{from}");
            let bad = good.replace(from, &to);
            assert!(!workflow_violations(&bad).is_empty(), "{from} -> {to}");
        }
    }

    #[test]
    fn a_comparison_counts_only_if_it_passed_once() {
        let comparisons = [("a", "a_test"), ("b", "deep::b_test")];
        let good = "test a_test ... ok\n\nrunning 1 test\ntest deep::b_test ... ok\n";
        assert_eq!(comparisons_not_passed(&comparisons, good), [""; 0]);
        for bad in [
            "test a_test ... ok\n".to_owned(),
            good.replace("b_test ... ok", "b_test ... FAILED"),
            good.replace("b_test ... ok", "b_test ... ignored"),
            good.replace("deep::b_test", "b_test"),
            format!("{good}test deep::b_test ... ok\n"),
        ] {
            let missing = comparisons_not_passed(&comparisons, &bad);
            assert_eq!(missing, ["deep::b_test"], "{bad}");
        }
        assert_eq!(comparisons_not_passed(&comparisons, "").len(), 2);
    }
}
