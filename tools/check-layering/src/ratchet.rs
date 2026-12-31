use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const MAX_FILE_LINES: usize = 800;

pub const GRANDFATHERED_FILE_LINES: &[(&str, usize)] = &[
    ("crates/anthology-app/src/agenda_panel.rs", 1007),
    ("crates/anthology-app/src/editor_state.rs", 1799),
    ("crates/anthology-app/src/editor_view.rs", 7295),
    ("crates/anthology-app/src/file_tree.rs", 909),
    ("crates/anthology-app/src/links_ui.rs", 1378),
    ("crates/anthology-app/src/shaper.rs", 948),
    ("crates/anthology-app/src/sidebar_panel.rs", 1212),
    ("crates/anthology-app/src/vault_picker_window.rs", 1674),
    ("crates/anthology-app/src/vim_host.rs", 893),
    ("crates/anthology-app/src/workspace_view.rs", 8872),
    ("crates/anthology-layout/src/height_cache.rs", 878),
    ("crates/anthology-layout/src/layout.rs", 1204),
    ("crates/anthology-layout/src/runs.rs", 1240),
    ("crates/anthology-math/src/parser.rs", 1062),
    ("crates/anthology-parse/src/conformance.rs", 802),
    ("crates/anthology-parse/src/differential.rs", 1755),
    ("crates/anthology-parse/src/exhaustive.rs", 1071),
    ("crates/anthology-parse/src/inline.rs", 1252),
    ("crates/anthology-parse/src/lean_diff.rs", 1102),
    ("crates/anthology-text/src/buffer.rs", 817),
    ("crates/anthology-vault/src/db/mod.rs", 1564),
    ("crates/anthology-vault/src/index/state.rs", 933),
    ("crates/anthology-vault/src/watcher/run.rs", 1140),
    ("crates/anthology-vault/src/writeback.rs", 1273),
    ("crates/anthology-vim/src/engine.rs", 3225),
    ("tools/gen-vault/src/lib.rs", 894),
];

pub fn count_lines(source: &str) -> usize {
    source.lines().count()
}

pub fn collect_source_files(repo_root: &Path) -> Result<Vec<(String, String)>, String> {
    let mut files = Vec::new();
    for top in ["crates", "tools"] {
        let top_dir = repo_root.join(top);
        if !top_dir.is_dir() {
            continue;
        }
        let entries = fs::read_dir(&top_dir)
            .map_err(|error| format!("failed to read {}: {error}", top_dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|error| {
                format!("failed to read entry in {}: {error}", top_dir.display())
            })?;
            let src_dir = entry.path().join("src");
            if src_dir.is_dir() {
                walk_rust_files(repo_root, &src_dir, &mut files)?;
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(files)
}

fn walk_rust_files(
    repo_root: &Path,
    dir: &Path,
    out: &mut Vec<(String, String)>,
) -> Result<(), String> {
    let entries =
        fs::read_dir(dir).map_err(|error| format!("failed to read {}: {error}", dir.display()))?;
    for entry in entries {
        let entry =
            entry.map_err(|error| format!("failed to read entry in {}: {error}", dir.display()))?;
        let path = entry.path();
        let file_type = entry
            .file_type()
            .map_err(|error| format!("failed to stat {}: {error}", path.display()))?;
        if file_type.is_symlink() {
            continue;
        }
        if file_type.is_dir() {
            walk_rust_files(repo_root, &path, out)?;
        } else if file_type.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            let rel = path
                .strip_prefix(repo_root)
                .map_err(|error| format!("failed to relativize {}: {error}", path.display()))?
                .to_string_lossy()
                .replace('\\', "/");
            let content = fs::read_to_string(&path)
                .map_err(|error| format!("failed to read {}: {error}", path.display()))?;
            out.push((rel, content));
        }
    }
    Ok(())
}

pub fn check_file_size_ratchet(
    files: &[(&str, usize)],
    grandfathered: &[(&str, usize)],
    max_lines: usize,
) -> Vec<String> {
    let mut violations = Vec::new();
    let mut ceilings: BTreeMap<&str, usize> = BTreeMap::new();
    for &(path, ceiling) in grandfathered {
        if ceilings.insert(path, ceiling).is_some() {
            violations.push(format!(
                "{path}: duplicate entry in GRANDFATHERED_FILE_LINES"
            ));
        }
        if ceiling <= max_lines {
            violations.push(format!(
                "{path}: grandfathered ceiling {ceiling} is <= {max_lines}; remove it from \
                 GRANDFATHERED_FILE_LINES"
            ));
        }
    }

    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for &(path, lines) in files {
        if let Some(&ceiling) = ceilings.get(path) {
            seen.insert(path);
            if lines > ceiling {
                violations.push(format!(
                    "{path}: {lines} lines exceeds grandfathered ceiling of {ceiling} lines \
                     (grandfathered files may only shrink; split into focused modules instead of \
                     raising the ceiling)"
                ));
            } else if lines <= max_lines {
                violations.push(format!(
                    "{path}: {lines} lines is now <= {max_lines}; remove it from \
                     GRANDFATHERED_FILE_LINES in tools/check-layering/src/ratchet.rs"
                ));
            }
        } else if lines > max_lines {
            violations.push(format!(
                "{path}: {lines} lines exceeds the {max_lines}-line cap; split into focused modules"
            ));
        }
    }

    for &(path, _) in grandfathered {
        if !seen.contains(path) {
            violations.push(format!(
                "{path}: stale entry in GRANDFATHERED_FILE_LINES (file no longer exists); remove it"
            ));
        }
    }

    violations
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_under_cap_passes() {
        let files = [
            ("crates/a/src/small.rs", 250),
            ("crates/a/src/exact.rs", 800),
        ];
        assert!(check_file_size_ratchet(&files, &[], MAX_FILE_LINES).is_empty());
    }

    #[test]
    fn new_file_over_cap_fails() {
        let files = [("crates/a/src/too_big.rs", 801)];
        let violations = check_file_size_ratchet(&files, &[], MAX_FILE_LINES);
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("crates/a/src/too_big.rs"));
        assert!(violations[0].contains("801 lines exceeds the 800-line cap"));
    }

    #[test]
    fn grandfathered_file_at_and_under_ceiling_passes() {
        let grandfathered = [
            ("crates/a/src/legacy_a.rs", 1200),
            ("crates/a/src/legacy_b.rs", 950),
        ];
        let files = [
            ("crates/a/src/legacy_a.rs", 1200),
            ("crates/a/src/legacy_b.rs", 900),
        ];
        assert!(check_file_size_ratchet(&files, &grandfathered, MAX_FILE_LINES).is_empty());
    }

    #[test]
    fn grandfathered_file_one_line_over_ceiling_fails() {
        let grandfathered = [("crates/a/src/legacy.rs", 1200)];
        let files = [("crates/a/src/legacy.rs", 1201)];
        let violations = check_file_size_ratchet(&files, &grandfathered, MAX_FILE_LINES);
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("1201 lines exceeds grandfathered ceiling of 1200"));
    }

    #[test]
    fn stale_grandfathered_entry_fails() {
        let grandfathered = [("crates/a/src/deleted.rs", 950)];
        let files = [("crates/a/src/other.rs", 100)];
        let violations = check_file_size_ratchet(&files, &grandfathered, MAX_FILE_LINES);
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("stale entry"));
        assert!(violations[0].contains("crates/a/src/deleted.rs"));
    }

    #[test]
    fn grandfathered_file_shrunk_to_cap_reminds_to_remove() {
        let grandfathered = [("crates/a/src/shrunk.rs", 950)];
        let files = [("crates/a/src/shrunk.rs", 800)];
        let violations = check_file_size_ratchet(&files, &grandfathered, MAX_FILE_LINES);
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("is now <= 800"));
        assert!(violations[0].contains("remove it from GRANDFATHERED_FILE_LINES"));
    }
}
