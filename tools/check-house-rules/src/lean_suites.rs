use std::collections::{BTreeMap, BTreeSet};

const DIFFERENTIAL_TESTS: [&str; 2] = ["matches_rust()", "matches_lean_model()"];

pub struct LeanTree<'a> {
    pub lakefile: &'a str,
    pub audit: &'a str,
    pub modules: BTreeMap<String, String>,
    pub rust: &'a [String],
}

pub fn violations(tree: &LeanTree) -> Vec<String> {
    let mut found = Vec::new();
    let suites: BTreeSet<&str> = tree
        .modules
        .keys()
        .filter_map(|module| module.split_once('.').map(|(suite, _)| suite))
        .collect();
    let libraries = named(tree.lakefile, "[[lean_lib]]");
    let executables = named(tree.lakefile, "[[lean_exe]]");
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
        let compared = |source: &String| {
            source.contains(executable)
                && DIFFERENTIAL_TESTS.iter().any(|name| source.contains(name))
        };
        if !tree.rust.iter().any(compared) {
            found.push(format!(
                "no Rust test that CI runs uses {executable}: compare the Rust code with the \
                 model in a test whose name ends in one of {DIFFERENTIAL_TESTS:?}"
            ));
        }
    }
    found
}

fn named<'a>(lakefile: &'a str, table: &str) -> Vec<&'a str> {
    let mut inside = false;
    let mut names = Vec::new();
    for line in lakefile.lines().map(str::trim) {
        if line.starts_with('[') {
            inside = line == table;
        } else if inside && let Some(value) = line.strip_prefix("name = ") {
            names.push(value.trim_matches('"'));
        }
    }
    names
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
    const RUST: &str = "fn a_matches_lean_model() { Command::new(\"a-model\") }";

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
        for rust in ["", "fn other() { \"a-model\" }", "fn a_matches_rust() {}"] {
            let found = check(LAKEFILE, AUDIT, MODULES, rust);
            assert_eq!(found.len(), 1, "{rust}");
            assert!(found[0].starts_with("no Rust test that CI runs uses a-model"));
        }
    }
}
