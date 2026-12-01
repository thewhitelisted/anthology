pub const UI_PACKAGES: &[&str] = &["gpui", "wgpu", "winit", "parley", "cosmic-text", "metal"];

pub const UI_MEMBER: &str = "strata-app";

pub fn package_names(tree_output: &str) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for name in tree_output
        .lines()
        .filter_map(|line| line.split_whitespace().next())
    {
        if !names.iter().any(|seen| seen == name) {
            names.push(name.to_owned());
        }
    }
    names
}

pub fn ui_packages_in(tree_output: &str) -> Vec<String> {
    let mut found: Vec<String> = package_names(tree_output)
        .into_iter()
        .map(|name| name.replace('_', "-"))
        .filter(|name| UI_PACKAGES.contains(&name.as_str()))
        .collect();
    found.sort();
    found
}

pub const FORBIDDEN_ROPEY_FEATURES: &[&str] = &["cr_lines", "unicode_lines"];

pub fn forbidden_ropey_features(features_tree_output: &str) -> Vec<String> {
    let mut found: Vec<String> = features_tree_output
        .lines()
        .filter_map(|line| line.trim().strip_prefix("ropey feature \""))
        .filter_map(|rest| rest.split('"').next())
        .filter(|feature| FORBIDDEN_ROPEY_FEATURES.contains(feature))
        .map(str::to_owned)
        .collect();
    found.sort();
    found.dedup();
    found
}

pub fn cargo_tree_failure_message(args: &[&str], workspace: &str, stderr: &str) -> String {
    format!(
        "cargo tree {args:?} in {workspace} failed. These tests run cargo tree --offline: \
         run `cargo fetch` in the workspace first, then rerun the tests.\n{stderr}"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failure_message_tells_the_reader_to_run_cargo_fetch() {
        let message = cargo_tree_failure_message(
            &["--workspace"],
            "/v",
            "error: failed to download `cpufeatures v0.3.1`",
        );
        assert!(message.contains("run `cargo fetch` in the workspace first"));
        assert!(message.contains("[\"--workspace\"] in /v failed"));
        assert!(message.ends_with("failed to download `cpufeatures v0.3.1`"));
    }

    #[test]
    fn plain_ropey_features_pass() {
        let out = "ropey v1.6.1\nropey feature \"simd\"\nstrata-text v0.1.0 (/v)\n";
        assert!(forbidden_ropey_features(out).is_empty());
    }

    #[test]
    fn line_break_features_are_reported_sorted_once() {
        let out = "ropey feature \"unicode_lines\"\nropey feature \"default\"\n\
                   ropey feature \"cr_lines\"\nropey feature \"unicode_lines\"\n";
        assert_eq!(forbidden_ropey_features(out), ["cr_lines", "unicode_lines"]);
    }

    #[test]
    fn other_packages_with_the_same_feature_names_do_not_count() {
        let out = "ropey-extra feature \"cr_lines\"\nxropey feature \"unicode_lines\"\n";
        assert!(forbidden_ropey_features(out).is_empty());
    }

    #[test]
    fn package_names_takes_first_token_and_dedupes() {
        let out = "strata-text v0.1.0 (/v/crates/strata-text)\n\nropey v1.6.1\nropey v1.6.1 (*)\n";
        assert_eq!(package_names(out), ["strata-text", "ropey"]);
    }

    #[test]
    fn package_names_of_empty_output_is_empty() {
        assert!(package_names("").is_empty());
        assert!(package_names("\n \n").is_empty());
    }

    #[test]
    fn headless_tree_has_no_ui_packages() {
        let out = "strata-vault v0.1.0 (/v)\nrusqlite v0.32.0\nnotify v6.1.1\n";
        assert!(ui_packages_in(out).is_empty());
    }

    #[test]
    fn finds_direct_and_transitive_ui_packages_sorted_once() {
        let out = "strata-layout v0.1.0 (/v)\nwgpu v24.0.0\nwgpu-core v24.0.0\ngpui v0.1.0 (https://github.com/zed-industries/zed?rev=abc#abc)\nwgpu v24.0.0 (*)\n";
        assert_eq!(ui_packages_in(out), ["gpui", "wgpu"]);
    }

    #[test]
    fn underscore_spelling_counts() {
        assert_eq!(ui_packages_in("cosmic_text v0.12.0\n"), ["cosmic-text"]);
    }

    #[test]
    fn near_miss_names_do_not_count() {
        assert!(
            ui_packages_in("metallic v1.0.0\ngpu-alloc v0.6.0\nwinit-extras v0.1.0\n").is_empty()
        );
    }

    #[test]
    fn every_ui_package_is_detected() {
        for name in UI_PACKAGES {
            assert_eq!(ui_packages_in(&format!("{name} v1.0.0\n")), [*name]);
        }
    }
}
