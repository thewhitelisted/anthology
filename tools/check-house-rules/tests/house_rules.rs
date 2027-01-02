use std::collections::BTreeMap;
use std::process::Command;

use check_house_rules::commits::{
    FORMAT_CUTOFF, FORMAT_LOG_FORMAT, LOG_FORMAT, allowed_scopes, commit_format_violations,
    commit_violations,
};
use check_house_rules::lean_suites::{self, COMPARISONS, LeanTree};
use check_house_rules::{
    Kind, LINT_EXCEPTIONS, PROSE_FILES, file_violation, kind, manifest_violation, nightly,
    repository_root as root, scan, source_violations, tokens, workflow,
};

fn git(args: &[&str]) -> String {
    let output = Command::new("git")
        .args(args)
        .current_dir(root())
        .output()
        .expect("git runs");
    assert!(
        output.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("git output is UTF-8")
}

fn listed(args: &[&str]) -> Vec<String> {
    let mut paths: Vec<String> = git(&[&["ls-files", "-z"], args].concat())
        .split('\0')
        .filter(|path| !path.is_empty() && root().join(path).is_file())
        .map(str::to_owned)
        .collect();
    assert!(
        paths.iter().any(|path| path == "Cargo.toml"),
        "git ls-files {args:?} did not list the repository"
    );
    paths.sort();
    paths.dedup();
    paths
}

fn read(path: &str) -> String {
    std::fs::read_to_string(root().join(path)).unwrap_or_else(|error| panic!("{path}: {error}"))
}

fn sources(wanted: Kind) -> Vec<(String, String)> {
    let paths = listed(&["--cached", "--others", "--exclude-standard"]);
    let found: Vec<(String, String)> = paths
        .into_iter()
        .filter(|path| kind(path) == wanted)
        .map(|path| {
            let source = read(&path);
            (path, source)
        })
        .collect();
    assert!(!found.is_empty(), "no {wanted:?} file was found");
    found
}

fn assert_none(found: &[String]) {
    assert!(found.is_empty(), "\n{}", found.join("\n"));
}

#[test]
fn every_tracked_file_is_allowed() {
    let found: Vec<String> = listed(&["--cached"])
        .iter()
        .filter_map(|path| file_violation(path))
        .collect();
    assert_none(&found);
}

#[test]
fn source_files_follow_the_comment_unsafe_and_proof_rules() {
    let kinds = [
        Kind::Rust,
        Kind::Lean,
        Kind::Toml,
        Kind::Yaml,
        Kind::Shell,
        Kind::IgnoreFile,
    ];
    let found: Vec<String> = kinds
        .into_iter()
        .flat_map(sources)
        .flat_map(|(path, source)| source_violations(&path, &source))
        .collect();
    assert_none(&found);
}

#[test]
fn every_lint_exception_is_still_needed() {
    for (path, lint) in LINT_EXCEPTIONS {
        assert!(
            scan::has_word(&read(path), lint),
            "{path} no longer switches off {lint}: remove it from LINT_EXCEPTIONS"
        );
    }
}

#[test]
fn every_crate_has_the_approved_workspace_lints() {
    let found: Vec<String> = sources(Kind::Toml)
        .iter()
        .filter(|(path, _)| path.ends_with("Cargo.toml"))
        .filter_map(|(path, manifest)| manifest_violation(path, manifest))
        .collect();
    assert_none(&found);
}

#[test]
fn every_commit_uses_the_noreply_address_and_has_no_attribution() {
    assert_eq!(
        git(&["rev-parse", "--is-shallow-repository"]).trim(),
        "false",
        "this check needs the whole history: use fetch-depth: 0, or git fetch --unshallow"
    );
    let found = commit_violations(&git(&["log", LOG_FORMAT, "HEAD"])).expect("git log is readable");
    assert_none(&found);
}

#[test]
fn every_commit_after_cutoff_follows_the_message_format() {
    assert_eq!(
        git(&["rev-parse", "--is-shallow-repository"]).trim(),
        "false",
        "this check needs the whole history: use fetch-depth: 0, or git fetch --unshallow"
    );
    let is_ancestor = Command::new("git")
        .args(["merge-base", "--is-ancestor", FORMAT_CUTOFF, "HEAD"])
        .current_dir(root())
        .status()
        .expect("git runs")
        .success();
    assert!(
        is_ancestor,
        "FORMAT_CUTOFF ({FORMAT_CUTOFF}) is not an ancestor of HEAD; fetch full history or rebase onto main"
    );
    let scopes = allowed_scopes(&root()).expect("allowed scopes are readable");
    let range = format!("{FORMAT_CUTOFF}..HEAD");
    let log = git(&["log", FORMAT_LOG_FORMAT, &range]);
    let found = commit_format_violations(&log, &scopes).expect("git log is readable");
    assert_none(&found);
}

#[test]
fn every_lean_suite_is_audited_and_ci_runs_every_lean_program() {
    let modules: BTreeMap<String, String> = sources(Kind::Lean)
        .into_iter()
        .filter_map(|(path, source)| {
            let module = path.strip_prefix("lean/")?.strip_suffix(".lean")?;
            Some((module.replace('/', "."), source))
        })
        .collect();
    let rust: Vec<String> = sources(Kind::Rust)
        .into_iter()
        .filter(|(path, _)| !path.starts_with("tools/check-house-rules/"))
        .map(|(_, source)| source)
        .collect();
    assert_none(&lean_suites::violations(&LeanTree {
        lakefile: &read("lean/lakefile.toml"),
        audit: &read("lean/Audit.lean"),
        comparisons: COMPARISONS,
        modules,
        rust: &rust,
    }));
}

#[test]
fn ci_runs_every_required_check() {
    assert_none(&workflow::violations(&read(workflow::PATH)));
    assert_none(&workflow::retry_violations(&read(workflow::RETRY_PATH)));
    assert_none(&nightly::violations(&read(nightly::PATH)));
}

fn design_tokens() -> serde_json::Value {
    serde_json::from_str(&read("crates/anthology-app/tokens.json")).expect("tokens.json is JSON")
}

#[test]
fn design_text_names_only_tokens_that_exist() {
    let tokens = design_tokens();
    let found: Vec<String> = PROSE_FILES
        .iter()
        .filter(|path| root().join(path).is_file())
        .flat_map(|path| {
            tokens::unresolved_references(&read(path), &tokens)
                .into_iter()
                .map(move |name| format!("{path}: `{name}` is not in tokens.json"))
        })
        .collect();
    assert_none(&found);
}

#[test]
fn text_colours_are_readable_in_both_themes() {
    assert_none(&tokens::low_contrast(&design_tokens()).expect("text colours are opaque"));
}

#[test]
fn semantic_colours_differ_in_lightness_in_both_themes() {
    assert_none(
        &tokens::low_lightness_separation(&design_tokens()).expect("semantic colours are opaque"),
    );
}
