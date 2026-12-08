use std::collections::{BTreeMap, BTreeSet};

use crate::scan::has_word;

pub struct LeanTree<'a> {
    pub lakefile: &'a str,
    pub audit: &'a str,
    pub workflow: &'a str,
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
    let filters = ci_filters(tree.workflow);
    for executable in &executables {
        let is_run = |source: &String| {
            source.contains(executable)
                && run_by(&filters, source)
                    .iter()
                    .any(|body| has_word(body, executable))
        };
        if !tree.rust.iter().any(is_run) {
            found.push(format!(
                "CI runs no test that uses {executable}: use it in an #[ignore]d test, directly or \
                 through functions of the same file, whose name contains one of {filters:?} (the \
                 --ignored filters in ci.yml)"
            ));
        }
    }
    found
}

fn ci_filters(workflow: &str) -> Vec<&str> {
    workflow
        .lines()
        .filter_map(|line| line.trim().strip_prefix("run: cargo test "))
        .filter_map(|arguments| arguments.split_once(" -- --ignored "))
        .flat_map(|(_, filters)| filters.split_whitespace())
        .collect()
}

fn run_by<'a>(filters: &[&str], source: &'a str) -> Vec<&'a str> {
    fn name(body: &str) -> &str {
        body.split(['(', '<']).next().unwrap_or_default()
    }
    let parts: Vec<&str> = source.split("fn ").collect();
    let mut open: Vec<&str> = parts
        .windows(2)
        .filter(|pair| {
            let attributes = pair[0].rsplit('}').next().unwrap_or_default();
            attributes.contains("#[test]")
                && attributes.contains("#[ignore")
                && filters.iter().any(|filter| name(pair[1]).contains(filter))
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
            workflow: WORKFLOW,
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
    const WORKFLOW: &str = "run: cargo test --release -- --ignored matches_rust model_check\n";
    const RUST: &str = "fn ask() { Command::new(\"a-model\") }\n\
                        #[test]\n#[ignore = \"slow\"]\nfn a_matches_rust() { ask() }\n\
                        #[test]\n#[ignore]\nfn soak() { Command::new(\"a-soak\") }\n";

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
            assert!(found[0].starts_with("CI runs no test that uses a-model"));
        }
    }

    #[test]
    fn each_program_needs_its_own_test_in_ci() {
        let soak = LAKEFILE.replace("\"a-model\"]", "\"a-model\", \"a-soak\"]")
            + "\n[[lean_exe]]\nname = \"a-soak\"\nroot = \"Main\"\n";
        let found = check(&soak, AUDIT, MODULES, RUST);
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("CI runs no test that uses a-soak"));
        let run = RUST.replace("fn soak()", "fn soak_model_check()");
        assert_eq!(check(&soak, AUDIT, MODULES, &run), [""; 0]);
    }
}
