use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

use check_layering::ownership::{
    APP_DIR_WALK_ALLOWLIST, TASK_TOKEN_FORMAT_ALLOWLIST, check_app_dir_walking,
    check_task_token_ownership,
};
use check_layering::ratchet::{
    GRANDFATHERED_FILE_LINES, MAX_FILE_LINES, check_file_size_ratchet, collect_source_files,
    count_lines,
};
use check_layering::{
    GRAPHEME_OWNER, GRAPHEME_SEGMENTER, SEPARATED, UI_MEMBER, cargo_failure_message,
    forbidden_ropey_features, listed_in, markdown_oracles_in, package_names, resolved_features_of,
    ui_packages_in,
};

fn run_cargo_offline(workspace: &Path, subcommand: &str, args: &[&str]) -> String {
    let output = Command::new(env!("CARGO"))
        .args([subcommand, "--offline", "--all-features"])
        .args(args)
        .current_dir(workspace)
        .output()
        .expect("run cargo");
    assert!(
        output.status.success(),
        "{}",
        cargo_failure_message(
            subcommand,
            args,
            &workspace.display().to_string(),
            &String::from_utf8_lossy(&output.stderr)
        )
    );
    String::from_utf8(output.stdout).expect("cargo output is UTF-8")
}

fn cargo_tree(workspace: &Path, args: &[&str]) -> String {
    let args = [&["--target", "all", "--prefix", "none"], args].concat();
    run_cargo_offline(workspace, "tree", &args)
}

fn dependents(
    workspace: &Path,
    tree_args: &[&str],
    forbidden_in: fn(&str) -> Vec<String>,
) -> Vec<String> {
    let members = package_names(&cargo_tree(workspace, &["--workspace", "--depth", "0"]));
    assert!(
        members.iter().any(|m| m == UI_MEMBER) && members.iter().any(|m| m == "anthology-vault"),
        "workspace member list looks wrong: {members:?}"
    );
    members
        .iter()
        .filter_map(|member| {
            let args = [&["--package", member], tree_args].concat();
            let found = forbidden_in(&cargo_tree(workspace, &args));
            (!found.is_empty()).then(|| format!("{member} depends on {}", found.join(", ")))
        })
        .collect()
}

fn violations(workspace: &Path) -> Vec<String> {
    let mut found = dependents(workspace, &[], ui_packages_in);
    found.retain(|violation| !violation.starts_with(&format!("{UI_MEMBER} ")));
    found
}

fn markdown_library_users(workspace: &Path) -> Vec<String> {
    let direct_outside_tests = ["--depth", "1", "--edges", "normal,build"];
    dependents(workspace, &direct_outside_tests, markdown_oracles_in)
}

fn manifest_dir() -> PathBuf {
    PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("run this through cargo"))
}

fn fixture(name: &str) -> PathBuf {
    manifest_dir().join("tests/fixtures").join(name)
}

#[test]
fn only_anthology_app_depends_on_ui_packages() {
    let found = violations(&manifest_dir());
    assert!(
        found.is_empty(),
        "Only {UI_MEMBER} may depend on UI or GPU crates, so that the core can be tested and \
         reused without a UI. Move the UI code into {UI_MEMBER}, or define a trait in the \
         headless crate and implement it there.\n{}",
        found.join("\n")
    );
}

#[test]
fn detects_dev_optional_other_target_and_via_app_dependencies() {
    let mut found = violations(&fixture("violations"));
    found.sort();
    assert_eq!(
        found,
        [
            "anthology-cli depends on gpui",
            "anthology-layout depends on gpui",
            "anthology-text depends on gpui",
            "anthology-vault depends on gpui",
            "anthology-vim depends on gpui",
        ]
    );
}

#[test]
fn markdown_libraries_are_only_test_oracles() {
    let found = markdown_library_users(&manifest_dir());
    assert!(
        found.is_empty(),
        "Anthology parses Markdown with its own parser, anthology-parse. Other Markdown libraries only \
         check it in tests: move them to [dev-dependencies].\n{}",
        found.join("\n")
    );
    assert_eq!(
        markdown_library_users(&fixture("violations")),
        ["anthology-parse depends on comrak"]
    );
}

fn ropey_feature_sets(workspace: &Path) -> Vec<Vec<String>> {
    let metadata = run_cargo_offline(workspace, "metadata", &["--format-version", "1"]);
    resolved_features_of("ropey", &metadata).expect("cargo metadata output is well formed")
}

#[test]
fn ropey_is_resolved_without_line_break_features_beyond_lf() {
    let sets = ropey_feature_sets(&manifest_dir());
    assert!(
        !sets.is_empty(),
        "ropey is not in this workspace, so the line-feature check below would pass for \
         nothing. If anthology-text stopped using ropey, update this test."
    );
    let found = forbidden_ropey_features(&sets);
    assert!(
        found.is_empty(),
        "ropey resolves with {found:?} in this workspace. Those features make lone CR, \
         U+2028 and friends split lines, which breaks anthology-text's line model. Depend on \
         ropey with default-features = false, features = [\"simd\"], and do not enable \
         ropey features from any [features] table."
    );
}

#[test]
fn detects_ropey_line_features_on_every_enabling_path() {
    let cases = [
        (
            "ropey-via-dev-dependency",
            &["cr_lines", "unicode_lines"][..],
        ),
        ("ropey-via-build-dependency", &["cr_lines", "unicode_lines"]),
        (
            "ropey-via-target-dependency",
            &["cr_lines", "unicode_lines"],
        ),
        (
            "ropey-via-optional-dependency",
            &["cr_lines", "unicode_lines"],
        ),
        (
            "ropey-via-member-default-feature",
            &["cr_lines", "unicode_lines"],
        ),
        ("ropey-via-renamed-member-feature", &["cr_lines"]),
        (
            "ropey-via-non-default-member-feature",
            &["cr_lines", "unicode_lines"],
        ),
    ];
    for (name, expected) in cases {
        let sets = ropey_feature_sets(&fixture(name));
        assert_eq!(sets.len(), 1, "{name}");
        assert_eq!(forbidden_ropey_features(&sets), expected, "{name}");
    }
}

#[test]
fn ropey_without_default_features_passes() {
    let sets = ropey_feature_sets(&fixture("ropey-plain"));
    assert_eq!(sets, [["simd".to_owned()]]);
    assert!(forbidden_ropey_features(&sets).is_empty());
}

#[test]
fn anthology_git_does_not_depend_on_anthology_vault() {
    let deps = package_names(&cargo_tree(
        &manifest_dir(),
        &["--package", "anthology-git"],
    ));
    assert!(
        deps.iter().any(|name| name == "anthology-git"),
        "anthology-git is missing from cargo tree output: {deps:?}"
    );
    assert!(
        !deps.iter().any(|name| name == "anthology-vault"),
        "anthology-git must not depend on anthology-vault (directly or transitively); \
         decouple through traits such as DirtyEntry and VersionSink."
    );
}

fn members(workspace: &Path) -> Vec<String> {
    package_names(&cargo_tree(workspace, &["--workspace", "--depth", "0"]))
}

fn separation_violations(workspace: &Path) -> Vec<String> {
    let members = members(workspace);
    SEPARATED
        .iter()
        .filter(|(member, _)| members.iter().any(|m| m == member))
        .filter(|(member, forbidden)| {
            !listed_in(&cargo_tree(workspace, &["--package", member]), &[forbidden]).is_empty()
        })
        .map(|(member, forbidden)| format!("{member} depends on {forbidden}"))
        .collect()
}

#[test]
fn the_vim_engine_and_the_layout_do_not_depend_on_each_other() {
    let members = members(&manifest_dir());
    for (member, other) in SEPARATED {
        assert!(
            members.iter().any(|m| m == member) && members.iter().any(|m| m == other),
            "{member} and {other} must both be workspace members, or this rule checks nothing: {members:?}"
        );
    }
    let found = separation_violations(&manifest_dir());
    assert!(
        found.is_empty(),
        "anthology-vim defines the LayoutQuery trait and anthology-layout lays out text; neither may \
         depend on the other, in any kind of dependency. Bridge them with an adapter in {UI_MEMBER}.\n{}",
        found.join("\n")
    );
}

#[test]
fn detects_a_dev_dependency_and_a_transitive_dependency_between_the_vim_engine_and_the_layout() {
    assert_eq!(
        separation_violations(&fixture("layout-uses-vim")),
        ["anthology-layout depends on anthology-vim"]
    );
    assert_eq!(
        separation_violations(&fixture("vim-uses-layout")),
        ["anthology-vim depends on anthology-layout"]
    );
}

fn segmenter_users(workspace: &Path) -> Vec<String> {
    members(workspace)
        .into_iter()
        .filter(|member| member != GRAPHEME_OWNER)
        .filter(|member| {
            let direct = cargo_tree(workspace, &["--package", member, "--depth", "1"]);
            !listed_in(&direct, &[GRAPHEME_SEGMENTER]).is_empty()
        })
        .map(|member| format!("{member} depends on {GRAPHEME_SEGMENTER}"))
        .collect()
}

#[test]
fn only_anthology_text_uses_the_grapheme_segmenter() {
    let owner = cargo_tree(
        &manifest_dir(),
        &["--package", GRAPHEME_OWNER, "--depth", "1"],
    );
    assert_eq!(
        listed_in(&owner, &[GRAPHEME_SEGMENTER]),
        [GRAPHEME_SEGMENTER],
        "{GRAPHEME_OWNER} no longer depends on {GRAPHEME_SEGMENTER}, so this rule checks nothing: update it"
    );
    let found = segmenter_users(&manifest_dir());
    assert!(
        found.is_empty(),
        "Grapheme boundaries come from {GRAPHEME_OWNER} (Content::is_grapheme_boundary and its \
         neighbours), so that every crate agrees on them. Call those instead of {GRAPHEME_SEGMENTER}.\n{}",
        found.join("\n")
    );
}

#[test]
fn detects_a_direct_user_of_the_segmenter_but_not_a_transitive_one() {
    assert_eq!(
        segmenter_users(&fixture("segmenter")),
        ["anthology-parse depends on unicode-segmentation"]
    );
}

fn repo_root() -> PathBuf {
    manifest_dir().join("../..")
}

#[test]
fn file_size_ratchet_holds_across_workspace() {
    let sources = collect_source_files(&repo_root()).expect("collect workspace .rs source files");
    assert!(
        !sources.is_empty(),
        "collected zero .rs source files under crates/*/src and tools/*/src"
    );
    let counts: Vec<(&str, usize)> = sources
        .iter()
        .map(|(path, content)| (path.as_str(), count_lines(content)))
        .collect();
    let violations = check_file_size_ratchet(&counts, GRANDFATHERED_FILE_LINES, MAX_FILE_LINES);
    assert!(
        violations.is_empty(),
        "File-size ratchet violations (max {MAX_FILE_LINES} lines per .rs source file):\n{}",
        violations.join("\n")
    );
}

#[test]
fn only_allowlisted_app_files_walk_directories() {
    let sources = collect_source_files(&repo_root()).expect("collect workspace .rs source files");
    let refs: Vec<(&str, &str)> = sources
        .iter()
        .map(|(path, content)| (path.as_str(), content.as_str()))
        .collect();
    let violations = check_app_dir_walking(&refs, APP_DIR_WALK_ALLOWLIST);
    assert!(
        violations.is_empty(),
        "anthology-vault owns vault directory walking; anthology-app files outside \
         APP_DIR_WALK_ALLOWLIST must not call read_dir or WalkDir:\n{}",
        violations.join("\n")
    );
}

#[test]
fn only_anthology_parse_and_sanctioned_formatters_handle_task_tokens() {
    let sources = collect_source_files(&repo_root()).expect("collect workspace .rs source files");
    let refs: Vec<(&str, &str)> = sources
        .iter()
        .map(|(path, content)| (path.as_str(), content.as_str()))
        .collect();
    let violations = check_task_token_ownership(&refs, TASK_TOKEN_FORMAT_ALLOWLIST);
    assert!(
        violations.is_empty(),
        "anthology-parse owns task-line range helpers and task token scanning:\n{}",
        violations.join("\n")
    );
}
