use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::{OsStr, OsString};
use std::path::Path;
use std::process::Command;

use crate::scan::has_word;

pub const LINKS_SIZE: &str = "ANTHOLOGY_LINKS_SIZE";

const LINKS_SIZES: &[&str] = &["small", "large"];

pub const LINUX_PACKAGES: &[&str] = &["anthology-math", "anthology-parse", "anthology-vim"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Comparison {
    pub package: &'static str,
    pub program: &'static str,
    pub test: &'static str,
}

const fn comparison(
    package: &'static str,
    program: &'static str,
    test: &'static str,
) -> Comparison {
    Comparison {
        package,
        program,
        test,
    }
}

pub const COMPARISONS: &[Comparison] = &[
    comparison(
        "anthology-vault",
        "anthology-model",
        "lean_model_matches_rust",
    ),
    comparison(
        "anthology-vault",
        "anthology-watch-model",
        "lean_watch_model_matches_rust",
    ),
    comparison(
        "anthology-vault",
        "anthology-watch-runs",
        "lean_watch_runs_work_through_the_wrapper_at_a_shallow_depth",
    ),
    comparison(
        "anthology-vault",
        "anthology-watch-runs",
        "lean_mirror::the_bounded_check_of_watcher_runs_holds_for_the_rust_watcher_and_recorder",
    ),
    comparison(
        "anthology-vault",
        "anthology-watch-run-model",
        "lean_runs::lean_watch_run_model_matches_the_watcher_and_the_recorder",
    ),
    comparison(
        "anthology-vault",
        "anthology-agenda-model",
        "agenda_index_matches_lean_model",
    ),
    comparison(
        "anthology-vault",
        "anthology-links-model",
        "lean_diff::lean_links_model_matches_rust",
    ),
    comparison(
        "anthology-parse",
        "anthology-parse-model",
        "lean_diff::lean_model_matches_rust",
    ),
    comparison(
        "anthology-parse",
        "anthology-parse-check",
        "lean_diff::t2b_checker_accepts_the_spec_examples_and_enumerated_documents_and_catches_every_wrong_builder",
    ),
    comparison(
        "anthology-vim",
        "anthology-vim-model",
        "lean_vim_model_matches_rust",
    ),
    comparison(
        "anthology-app",
        "anthology-taskline-model",
        "lean_task_line_model_matches_rust",
    ),
    comparison(
        "anthology-app",
        "anthology-taskline-model",
        "recorded_readings_match_the_production_reader",
    ),
    comparison(
        "anthology-app",
        "anthology-vim-model",
        "emphasis_word_matches_lean_model",
    ),
    comparison(
        "anthology-vault",
        "anthology-index-model",
        "lean_index_model_matches_rust",
    ),
    comparison(
        "anthology-vault",
        "anthology-writeback-model",
        "lean_writeback_model_matches_rust",
    ),
    comparison(
        "anthology-math",
        "anthology-math-spacing-model",
        "spacing::lean_tests::lean_spacing_model_matches_rust",
    ),
];

pub fn comparisons_on(platform: &str) -> Result<Vec<Comparison>, String> {
    let on_linux = match platform {
        "linux" => true,
        "macos" => false,
        _ => return Err(format!("the platform is linux or macos, not {platform:?}")),
    };
    Ok(COMPARISONS
        .iter()
        .filter(|comparison| LINUX_PACKAGES.contains(&comparison.package) == on_linux)
        .copied()
        .collect())
}

pub struct LeanTree<'a> {
    pub lakefile: &'a str,
    pub audit: &'a str,
    pub comparisons: &'a [Comparison],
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
            .filter(|comparison| comparison.program == *executable)
            .map(|comparison| comparison.test)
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
    found
}

pub fn links_size(asked: Option<OsString>) -> Result<&'static str, String> {
    let asked = asked.unwrap_or_else(|| LINKS_SIZES[0].into());
    LINKS_SIZES
        .iter()
        .copied()
        .find(|size| asked == OsStr::new(size))
        .ok_or_else(|| format!("{LINKS_SIZE} is one of {LINKS_SIZES:?}, not {asked:?}"))
}

pub fn comparison_command(
    root: &Path,
    comparisons: &[Comparison],
    links_size: &'static str,
) -> Command {
    let mut command = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    let packages: BTreeSet<&str> = comparisons.iter().map(|c| c.package).collect();
    command
        .args(["test", "--release", "--locked"])
        .args(packages.iter().flat_map(|package| ["-p", package]))
        .args(["--no-fail-fast", "--", "--ignored", "--exact"])
        .args(comparisons.iter().map(|comparison| comparison.test))
        .current_dir(root)
        .env("ANTHOLOGY_CHECK_DEPTH", "3")
        .env(LINKS_SIZE, links_size)
        .env_remove("LAKE");
    command
}

pub fn comparisons_not_passed(comparisons: &[Comparison], test_output: &str) -> Vec<&'static str> {
    comparisons
        .iter()
        .map(|comparison| comparison.test)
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
            comparisons: &[
                comparison("a", "a-model", "a_matches_rust"),
                comparison("a", "a-soak", "deep::soak"),
            ],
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
    fn the_links_comparison_is_small_unless_the_large_size_is_asked_for() {
        assert_eq!(links_size(None), Ok("small"));
        for size in ["small", "large"] {
            assert_eq!(links_size(Some(size.into())), Ok(size));
            let command = comparison_command(Path::new("."), COMPARISONS, size);
            let passed = command.get_envs().find(|(name, _)| *name == LINKS_SIZE);
            assert_eq!(passed, Some((OsStr::new(LINKS_SIZE), Some(size.as_ref()))));
        }
        for wrong in ["", "Large", "large ", "none", "0"] {
            assert_eq!(
                links_size(Some(wrong.into())),
                Err(format!(
                    "ANTHOLOGY_LINKS_SIZE is one of [\"small\", \"large\"], not {wrong:?}"
                ))
            );
        }
    }

    #[test]
    fn each_comparison_runs_on_exactly_one_platform() {
        let linux = comparisons_on("linux").expect("linux");
        let macos = comparisons_on("macos").expect("macos");
        let package = |wanted: &str| {
            let on_linux = linux.iter().any(|comparison| comparison.package == wanted);
            let on_macos = macos.iter().any(|comparison| comparison.package == wanted);
            (on_linux, on_macos)
        };
        for name in LINUX_PACKAGES {
            assert_eq!(package(name), (true, false), "{name}");
        }
        for name in ["anthology-app", "anthology-vault"] {
            assert_eq!(package(name), (false, true), "{name}");
        }
        assert_eq!(linux.len() + macos.len(), COMPARISONS.len());
        assert!(comparisons_on("Linux").is_err());
    }

    #[test]
    fn only_the_packages_with_a_comparison_are_built() {
        let command = comparison_command(
            Path::new("."),
            &[
                comparison("b", "b", "b_test"),
                comparison("a", "a", "a_test"),
                comparison("b", "b", "other"),
            ],
            "small",
        );
        let args: Vec<&OsStr> = command.get_args().collect();
        assert_eq!(
            args,
            [
                "test",
                "--release",
                "--locked",
                "-p",
                "a",
                "-p",
                "b",
                "--no-fail-fast",
                "--",
                "--ignored",
                "--exact",
                "b_test",
                "a_test",
                "other",
            ]
        );
    }

    #[test]
    fn a_comparison_counts_only_if_it_passed_once() {
        let comparisons = [
            comparison("a", "a", "a_test"),
            comparison("b", "b", "deep::b_test"),
        ];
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
