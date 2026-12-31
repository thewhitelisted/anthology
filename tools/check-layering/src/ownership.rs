use std::collections::BTreeSet;

use crate::scan::{has_fn_def, has_ident, scan_rust};

pub const APP_SRC_PREFIX: &str = "crates/anthology-app/src/";

pub const VAULT_WALK_FORBIDDEN_IDENTS: &[&str] = &["read_dir", "WalkDir"];

pub const APP_DIR_WALK_ALLOWLIST: &[&str] = &[
    "crates/anthology-app/src/crash_log.rs",
    "crates/anthology-app/src/file_tree.rs",
    "crates/anthology-app/src/links_ui.rs",
    "crates/anthology-app/src/vault.rs",
];

pub const TASK_TOKEN_OWNER_PREFIX: &str = "crates/anthology-parse/src/";

pub const TASK_TOKEN_PREFIXES: &[&str] = &["@due(", "@sched(", "@every("];

pub const TASK_LINE_HELPER_FNS: &[&str] = &[
    "enclosing_task",
    "task_line_range",
    "is_on_task_line",
    "task_line_of_node",
];

pub const TASK_TOKEN_FORMAT_ALLOWLIST: &[&str] = &[
    "crates/anthology-app/src/command_registry.rs",
    "crates/anthology-app/src/date_popover.rs",
    "crates/anthology-cli/src/main.rs",
    "crates/anthology-cli/src/vault_ops.rs",
    "crates/anthology-vault/src/dates.rs",
    "crates/anthology-vault/src/nldate.rs",
    "crates/anthology-vault/src/writeback.rs",
];

pub fn check_app_dir_walking(files: &[(&str, &str)], allowlist: &[&str]) -> Vec<String> {
    let mut violations = Vec::new();
    let mut used_allowlist: BTreeSet<&str> = BTreeSet::new();

    for &(path, source) in files {
        if !path.starts_with(APP_SRC_PREFIX) || !path.ends_with(".rs") {
            continue;
        }
        let scanned = scan_rust(source);
        let mut file_uses_walk = false;
        for (idx, line) in scanned.code.lines().enumerate() {
            for &ident in VAULT_WALK_FORBIDDEN_IDENTS {
                if has_ident(line, ident) {
                    file_uses_walk = true;
                    if !allowlist.contains(&path) {
                        violations.push(format!(
                            "{path}:{}: uses `{ident}` in anthology-app; anthology-vault owns \
                             vault directory walking (use VaultIndex or anthology-vault APIs)",
                            idx + 1
                        ));
                    }
                }
            }
        }
        if file_uses_walk && allowlist.contains(&path) {
            used_allowlist.insert(path);
        }
    }

    for &allowed in allowlist {
        if !used_allowlist.contains(allowed) {
            violations.push(format!(
                "{allowed}: stale entry in APP_DIR_WALK_ALLOWLIST (no longer uses read_dir or \
                 WalkDir); remove it"
            ));
        }
    }

    violations
}

pub fn check_task_token_ownership(files: &[(&str, &str)], allowlist: &[&str]) -> Vec<String> {
    let mut violations = Vec::new();
    let mut used_allowlist: BTreeSet<&str> = BTreeSet::new();

    for &(path, source) in files {
        if !path.starts_with("crates/")
            || !path.ends_with(".rs")
            || path.starts_with(TASK_TOKEN_OWNER_PREFIX)
        {
            continue;
        }
        let scanned = scan_rust(source);
        for &fn_name in TASK_LINE_HELPER_FNS {
            if has_fn_def(&scanned.production_code, fn_name) {
                violations.push(format!(
                    "{path}: re-implements `fn {fn_name}` outside anthology-parse; import \
                     `anthology_parse::{fn_name}` instead"
                ));
            }
        }

        let mut file_uses_token = false;
        for (line, literal) in &scanned.production_strings {
            for &prefix in TASK_TOKEN_PREFIXES {
                if literal.contains(prefix) {
                    file_uses_token = true;
                    if !allowlist.contains(&path) {
                        violations.push(format!(
                            "{path}:{line}: contains task token prefix `{prefix}` outside \
                             anthology-parse; use anthology_parse::Inline::TaskToken and \
                             task-line helpers instead"
                        ));
                    }
                }
            }
        }
        if file_uses_token && allowlist.contains(&path) {
            used_allowlist.insert(path);
        }
    }

    for &allowed in allowlist {
        if !used_allowlist.contains(allowed) {
            violations.push(format!(
                "{allowed}: stale entry in TASK_TOKEN_FORMAT_ALLOWLIST (no longer contains \
                 task token prefixes in production code); remove it"
            ));
        }
    }

    violations
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn app_dir_walk_allows_sanctioned_files_and_ignores_strings() {
        let files = [
            (
                "crates/anthology-app/src/file_tree.rs",
                "fn list(p: &Path) { let _ = fs::read_dir(p); }",
            ),
            (
                "crates/anthology-app/src/full_text_search.rs",
                r#"fn search() { let _ = "read_dir WalkDir"; let _ = my_read_dir(); }"#,
            ),
            (
                "crates/anthology-vault/src/walk.rs",
                "fn walk(p: &Path) { let _ = WalkDir::new(p); }",
            ),
        ];
        assert!(
            check_app_dir_walking(&files, &["crates/anthology-app/src/file_tree.rs"]).is_empty()
        );
    }

    #[test]
    fn app_dir_walk_bans_read_dir_and_walk_dir_in_unlisted_app_files() {
        let files = [
            (
                "crates/anthology-app/src/full_text_search.rs",
                "fn search(p: &Path) { let _ = fs::read_dir(p); }",
            ),
            (
                "crates/anthology-app/src/backlinks.rs",
                "fn scan(p: &Path) { let _ = WalkDir::new(p); }",
            ),
        ];
        let violations = check_app_dir_walking(&files, &[]);
        assert_eq!(violations.len(), 2);
        assert!(violations[0].contains("full_text_search.rs:1"));
        assert!(violations[0].contains("read_dir"));
        assert!(violations[1].contains("backlinks.rs:1"));
        assert!(violations[1].contains("WalkDir"));
    }

    #[test]
    fn app_dir_walk_flags_stale_allowlist_entry() {
        let files = [("crates/anthology-app/src/file_tree.rs", "fn list() {}")];
        let violations = check_app_dir_walking(&files, &["crates/anthology-app/src/file_tree.rs"]);
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("stale entry"));
    }

    #[test]
    fn task_token_ownership_allows_parse_sanctioned_formatters_and_tests() {
        let files = [
            (
                "crates/anthology-parse/src/inline.rs",
                r#"pub fn task_line_range() { let _ = "@due("; }"#,
            ),
            (
                "crates/anthology-vault/src/writeback.rs",
                r#"fn fmt() { let _ = format!("@sched({})", d); }"#,
            ),
            (
                "crates/anthology-app/src/pill.rs",
                r#"
fn render() {}
#[cfg(test)]
mod tests {
    fn sample() { let _ = "@due(2026-12-15)"; }
}
"#,
            ),
        ];
        assert!(
            check_task_token_ownership(&files, &["crates/anthology-vault/src/writeback.rs"])
                .is_empty()
        );
    }

    #[test]
    fn task_token_ownership_bans_raw_scanning_and_helper_reimplementation() {
        let files = [
            (
                "crates/anthology-app/src/agenda_panel.rs",
                r#"fn parse_due(s: &str) -> bool { s.contains("@due(") }"#,
            ),
            (
                "crates/anthology-layout/src/runs.rs",
                r#"fn task_line_range(s: &str) -> usize { s.len() }"#,
            ),
        ];
        let violations = check_task_token_ownership(&files, &[]);
        assert_eq!(violations.len(), 2);
        assert!(violations[0].contains("agenda_panel.rs:1"));
        assert!(violations[0].contains("@due("));
        assert!(violations[1].contains("runs.rs"));
        assert!(violations[1].contains("fn task_line_range"));
    }

    #[test]
    fn task_token_ownership_flags_stale_allowlist_entry() {
        let files = [("crates/anthology-vault/src/writeback.rs", "fn fmt() {}")];
        let violations =
            check_task_token_ownership(&files, &["crates/anthology-vault/src/writeback.rs"]);
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("stale entry"));
    }
}
