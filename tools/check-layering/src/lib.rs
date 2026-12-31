pub mod ownership;
pub mod ratchet;
pub mod scan;

pub const UI_PACKAGES: &[&str] = &["gpui", "wgpu", "winit", "parley", "cosmic-text", "metal"];

pub const MARKDOWN_ORACLES: &[&str] = &["comrak", "pulldown-cmark"];

pub const UI_MEMBER: &str = "anthology-app";

pub const SEPARATED: &[(&str, &str)] = &[
    ("anthology-layout", "anthology-vim"),
    ("anthology-vim", "anthology-layout"),
];

pub const GRAPHEME_SEGMENTER: &str = "unicode-segmentation";

pub const GRAPHEME_OWNER: &str = "anthology-text";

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
    listed_in(tree_output, UI_PACKAGES)
}

pub fn markdown_oracles_in(tree_output: &str) -> Vec<String> {
    listed_in(tree_output, MARKDOWN_ORACLES)
}

pub fn listed_in(tree_output: &str, packages: &[&str]) -> Vec<String> {
    let mut found: Vec<String> = package_names(tree_output)
        .into_iter()
        .map(|name| name.replace('_', "-"))
        .filter(|name| packages.contains(&name.as_str()))
        .collect();
    found.sort();
    found
}

pub const FORBIDDEN_ROPEY_FEATURES: &[&str] = &["cr_lines", "unicode_lines"];

pub fn resolved_features_of(
    package: &str,
    metadata_json: &str,
) -> Result<Vec<Vec<String>>, String> {
    let metadata: serde_json::Value =
        serde_json::from_str(metadata_json).map_err(|error| error.to_string())?;
    let packages = metadata["packages"]
        .as_array()
        .ok_or("cargo metadata output has no packages array")?;
    let ids: Vec<&str> = packages
        .iter()
        .filter(|candidate| candidate["name"] == package)
        .filter_map(|candidate| candidate["id"].as_str())
        .collect();
    let nodes = metadata["resolve"]["nodes"]
        .as_array()
        .ok_or("cargo metadata output has no resolve.nodes array")?;
    nodes
        .iter()
        .filter(|node| node["id"].as_str().is_some_and(|id| ids.contains(&id)))
        .map(|node| {
            node["features"]
                .as_array()
                .ok_or_else(|| format!("resolve node {} has no features array", node["id"]))
                .map(|features| {
                    features
                        .iter()
                        .filter_map(serde_json::Value::as_str)
                        .map(str::to_owned)
                        .collect()
                })
        })
        .collect()
}

pub fn forbidden_ropey_features(feature_sets: &[Vec<String>]) -> Vec<String> {
    let mut found: Vec<String> = feature_sets
        .iter()
        .flatten()
        .filter(|feature| FORBIDDEN_ROPEY_FEATURES.contains(&feature.as_str()))
        .cloned()
        .collect();
    found.sort();
    found.dedup();
    found
}

pub fn cargo_failure_message(
    subcommand: &str,
    args: &[&str],
    workspace: &str,
    stderr: &str,
) -> String {
    format!(
        "cargo {subcommand} {args:?} in {workspace} failed. These tests run cargo with --offline: \
         run `cargo fetch` in the workspace first, then rerun the tests.\n{stderr}"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failure_message_tells_the_reader_to_run_cargo_fetch() {
        let message = cargo_failure_message(
            "tree",
            &["--workspace"],
            "/v",
            "error: failed to download `cpufeatures v0.3.1`",
        );
        assert!(message.contains("run `cargo fetch` in the workspace first"));
        assert!(message.starts_with("cargo tree [\"--workspace\"] in /v failed"));
        assert!(message.ends_with("failed to download `cpufeatures v0.3.1`"));
    }

    const METADATA: &str = r#"{
        "packages": [
            {"name": "ropey", "id": "ropey-1.6.1"},
            {"name": "ropey", "id": "ropey-2.0.0"},
            {"name": "ropey-extra", "id": "ropey-extra-1.0.0"},
            {"name": "anthology-text", "id": "anthology-text-0.1.0"}
        ],
        "resolve": {"nodes": [
            {"id": "ropey-1.6.1", "features": ["simd"]},
            {"id": "ropey-2.0.0", "features": ["cr_lines", "default", "unicode_lines"]},
            {"id": "ropey-extra-1.0.0", "features": ["cr_lines"]},
            {"id": "anthology-text-0.1.0", "features": ["unicode_lines"]}
        ]}
    }"#;

    #[test]
    fn resolved_features_cover_every_version_of_the_package_only() {
        assert_eq!(
            resolved_features_of("ropey", METADATA),
            Ok(vec![
                vec!["simd".to_owned()],
                vec![
                    "cr_lines".to_owned(),
                    "default".to_owned(),
                    "unicode_lines".to_owned()
                ],
            ])
        );
        assert_eq!(resolved_features_of("absent", METADATA), Ok(vec![]));
    }

    #[test]
    fn malformed_metadata_is_an_error() {
        assert!(resolved_features_of("ropey", "not json").is_err());
        assert_eq!(
            resolved_features_of("ropey", "{}"),
            Err("cargo metadata output has no packages array".to_owned())
        );
        assert_eq!(
            resolved_features_of("ropey", r#"{"packages": []}"#),
            Err("cargo metadata output has no resolve.nodes array".to_owned())
        );
        assert_eq!(
            resolved_features_of(
                "ropey",
                r#"{"packages": [{"name": "ropey", "id": "r"}], "resolve": {"nodes": [{"id": "r"}]}}"#
            ),
            Err("resolve node \"r\" has no features array".to_owned())
        );
    }

    #[test]
    fn plain_ropey_features_pass() {
        assert!(forbidden_ropey_features(&[vec!["simd".to_owned()]]).is_empty());
        assert!(forbidden_ropey_features(&[]).is_empty());
    }

    #[test]
    fn line_break_features_are_reported_sorted_once_across_versions() {
        let sets = [
            vec!["unicode_lines".to_owned(), "default".to_owned()],
            vec!["cr_lines".to_owned(), "unicode_lines".to_owned()],
        ];
        assert_eq!(
            forbidden_ropey_features(&sets),
            ["cr_lines", "unicode_lines"]
        );
    }

    #[test]
    fn package_names_takes_first_token_and_dedupes() {
        let out =
            "anthology-text v0.1.0 (/v/crates/anthology-text)\n\nropey v1.6.1\nropey v1.6.1 (*)\n";
        assert_eq!(package_names(out), ["anthology-text", "ropey"]);
    }

    #[test]
    fn package_names_of_empty_output_is_empty() {
        assert!(package_names("").is_empty());
        assert!(package_names("\n \n").is_empty());
    }

    #[test]
    fn headless_tree_has_no_ui_packages() {
        let out = "anthology-vault v0.1.0 (/v)\nrusqlite v0.32.0\nnotify v6.1.1\n";
        assert!(ui_packages_in(out).is_empty());
    }

    #[test]
    fn finds_direct_and_transitive_ui_packages_sorted_once() {
        let out = "anthology-layout v0.1.0 (/v)\nwgpu v24.0.0\nwgpu-core v24.0.0\ngpui v0.1.0 (https://github.com/zed-industries/zed?rev=abc#abc)\nwgpu v24.0.0 (*)\n";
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
    fn listed_in_finds_only_the_named_packages() {
        let out = "anthology-vim v0.1.0 (/v)\nanthology-layout v0.1.0 (/v)\nunicode_segmentation v1.14.0\n";
        assert_eq!(listed_in(out, &["anthology-layout"]), ["anthology-layout"]);
        assert_eq!(listed_in(out, &[GRAPHEME_SEGMENTER]), [GRAPHEME_SEGMENTER]);
        assert!(listed_in(out, &["anthology-app"]).is_empty());
    }

    #[test]
    fn every_ui_package_and_markdown_oracle_is_detected() {
        for name in UI_PACKAGES {
            assert_eq!(ui_packages_in(&format!("{name} v1.0.0\n")), [*name]);
        }
        for name in MARKDOWN_ORACLES {
            assert_eq!(markdown_oracles_in(&format!("{name} v1.0.0\n")), [*name]);
        }
    }
}
