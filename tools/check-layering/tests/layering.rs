use std::path::{Path, PathBuf};
use std::process::Command;

use check_layering::{
    UI_MEMBER, cargo_tree_failure_message, forbidden_ropey_features, package_names, ui_packages_in,
};

fn cargo_tree(workspace: &Path, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO"))
        .args(["tree", "--offline", "--target", "all", "--all-features"])
        .args(["--prefix", "none"])
        .args(args)
        .current_dir(workspace)
        .output()
        .expect("run cargo tree");
    assert!(
        output.status.success(),
        "{}",
        cargo_tree_failure_message(
            args,
            &workspace.display().to_string(),
            &String::from_utf8_lossy(&output.stderr)
        )
    );
    String::from_utf8(output.stdout).expect("cargo tree output is UTF-8")
}

fn violations(workspace: &Path) -> Vec<String> {
    let members = package_names(&cargo_tree(workspace, &["--workspace", "--depth", "0"]));
    assert!(
        members.iter().any(|m| m == UI_MEMBER) && members.iter().any(|m| m == "strata-vault"),
        "workspace member list looks wrong: {members:?}"
    );
    members
        .iter()
        .filter(|member| *member != UI_MEMBER)
        .filter_map(|member| {
            let found = ui_packages_in(&cargo_tree(workspace, &["--package", member]));
            (!found.is_empty()).then(|| format!("{member} depends on {}", found.join(", ")))
        })
        .collect()
}

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

#[test]
fn only_strata_app_depends_on_ui_packages() {
    let found = violations(&manifest_dir());
    assert!(
        found.is_empty(),
        "Only {UI_MEMBER} may depend on UI or GPU crates (BUILD_PLAN.md dependency rule). \
         Move the UI code into {UI_MEMBER}, or define a trait in the headless crate and \
         implement it there.\n{}",
        found.join("\n")
    );
}

#[test]
fn detects_dev_optional_other_target_and_via_app_dependencies() {
    let mut found = violations(&manifest_dir().join("tests/fixtures/violations"));
    found.sort();
    assert_eq!(
        found,
        [
            "strata-cli depends on gpui",
            "strata-layout depends on gpui",
            "strata-text depends on gpui",
            "strata-vault depends on gpui",
        ]
    );
}

fn ropey_line_features(workspace: &Path) -> Vec<String> {
    forbidden_ropey_features(&cargo_tree(workspace, &["--workspace", "-e", "features"]))
}

#[test]
fn ropey_never_resolves_line_break_features_beyond_lf() {
    let found = ropey_line_features(&manifest_dir());
    assert!(
        found.is_empty(),
        "ropey resolves with {found:?} in this workspace. Those features make lone CR, \
         U+2028 and friends split lines, which breaks strata-text's line model. Depend on \
         ropey with default-features = false, features = [\"simd\"] everywhere."
    );
}

#[test]
fn detects_ropey_line_features_enabled_by_any_member() {
    assert_eq!(
        ropey_line_features(&manifest_dir().join("tests/fixtures/ropey-features")),
        ["cr_lines", "unicode_lines"]
    );
}

#[test]
fn ropey_without_default_features_passes() {
    assert!(ropey_line_features(&manifest_dir().join("tests/fixtures/ropey-plain")).is_empty());
}
