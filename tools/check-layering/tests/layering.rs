use std::process::Command;

use check_layering::{UI_MEMBER, package_names, ui_packages_in};

fn cargo_tree(args: &[&str]) -> String {
    let output = Command::new(env!("CARGO"))
        .args(["tree", "--offline", "--target", "all", "--prefix", "none"])
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("run cargo tree");
    assert!(
        output.status.success(),
        "cargo tree {args:?} failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("cargo tree output is UTF-8")
}

#[test]
fn only_strata_app_depends_on_ui_packages() {
    let members = package_names(&cargo_tree(&["--workspace", "--depth", "0"]));
    assert!(
        members.iter().any(|m| m == UI_MEMBER) && members.iter().any(|m| m == "strata-vault"),
        "workspace member list looks wrong: {members:?}"
    );

    let violations: Vec<String> = members
        .iter()
        .filter(|member| *member != UI_MEMBER)
        .filter_map(|member| {
            let found = ui_packages_in(&cargo_tree(&["--package", member]));
            (!found.is_empty()).then(|| format!("  {member} depends on {}", found.join(", ")))
        })
        .collect();

    assert!(
        violations.is_empty(),
        "Only {UI_MEMBER} may depend on UI or GPU crates (BUILD_PLAN.md dependency rule). \
         Move the UI code into {UI_MEMBER}, or define a trait in the headless crate and \
         implement it there.\n{}",
        violations.join("\n")
    );
}
