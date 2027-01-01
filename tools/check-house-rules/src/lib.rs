pub mod commits;
pub mod gate;
pub mod github;
pub mod lean_suites;
pub mod nightly;
pub mod pr;
pub mod required_jobs;
pub mod retry;
pub mod same_tree;
pub mod scan;
pub mod tokens;
pub mod workflow;

use std::env;
use std::path::PathBuf;
use std::process::Command;

use scan::{Comment, Scan, has_word};

pub const PROSE_FILES: &[&str] = &["BUILD_PLAN.md", "CLAUDE.md", "DESIGN.md", "SPEC.md"];

pub const LINT_EXCEPTIONS: &[(&str, &str)] = &[
    ("crates/anthology-app/src/clock.rs", "disallowed_methods"),
    ("crates/anthology-cli/src/clock.rs", "disallowed_methods"),
    ("crates/anthology-vault/src/disk_guard.rs", "unsafe_code"),
    (
        "crates/anthology-vault/src/registry/system.rs",
        "unsafe_code",
    ),
    (
        "crates/anthology-vault/src/save_batch.rs",
        "disallowed_methods",
    ),
];

const GUARDED_LINTS: &[&str] = &[
    "unsafe_code",
    "disallowed_methods",
    "disallowed_types",
    "warnings",
    "clippy::all",
    "clippy::style",
];

const WORKSPACE_LINTS: &str = r#"
[workspace.lints.rust]
unsafe_code = "deny"

[workspace.lints.clippy]
unwrap_used = "forbid"
undocumented_unsafe_blocks = "forbid"
dbg_macro = "forbid"
todo = "forbid"
unimplemented = "forbid"

["#;

const FORBIDDEN_LEAN_WORDS: &[&str] = &[
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "native",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "skipKernelTC",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Rust,
    Lean,
    Toml,
    Yaml,
    Shell,
    IgnoreFile,
    Prose,
    NoComments,
    Unknown,
}

pub fn repository_root() -> PathBuf {
    let package = env::var_os("CARGO_MANIFEST_DIR")
        .expect("run this through cargo, which names the package of the clone it was started in");
    PathBuf::from(package).join("../..")
}

pub fn resolve_repository_root() -> Result<PathBuf, String> {
    if let Ok(output) = Command::new("git")
        .args(["rev-parse", "--show-toplevel"])
        .output()
        && output.status.success()
    {
        let path = String::from_utf8(output.stdout)
            .map_err(|error| format!("git rev-parse output is not UTF-8: {error}"))?;
        let trimmed = path.trim_end_matches(['\r', '\n']);
        if !trimmed.is_empty() {
            return Ok(PathBuf::from(trimmed));
        }
    }
    env::var_os("CARGO_MANIFEST_DIR")
        .map(|package| PathBuf::from(package).join("../.."))
        .ok_or_else(|| {
            "could not locate repository root via git rev-parse --show-toplevel or \
             CARGO_MANIFEST_DIR"
                .to_owned()
        })
}

pub fn kind(path: &str) -> Kind {
    if path == "tools/git-hooks/commit-msg" {
        return Kind::Shell;
    }
    let name = path.rsplit('/').next().unwrap_or(path);
    let parts: Vec<&str> = path.split('/').collect();
    let is_test_data = parts
        .windows(2)
        .any(|pair| matches!(pair, ["tests", "data" | "fixtures"]));
    let extension = name.rsplit_once('.').map(|(_, extension)| extension);
    if is_test_data && !matches!(extension, Some("rs" | "lean" | "sh")) {
        return Kind::NoComments;
    }
    if path.starts_with("crates/anthology-app/assets/")
        && matches!(extension, Some("svg" | "png" | "icns" | "ico"))
    {
        return Kind::NoComments;
    }
    if path.starts_with("crates/anthology-app/assets/fonts/")
        && (name == "LICENSE-OFL" || extension == Some("otf"))
    {
        return Kind::NoComments;
    }
    if path.starts_with("packaging/macos/") && matches!(extension, Some("plist" | "entitlements")) {
        return Kind::NoComments;
    }
    match name {
        ".gitignore" => return Kind::IgnoreFile,
        "Cargo.lock" | "LICENSE-APACHE" | "LICENSE-MIT" | "lean-toolchain" | ".gitkeep" => {
            return Kind::NoComments;
        }
        _ => {}
    }
    match extension {
        Some("rs") => Kind::Rust,
        Some("lean") => Kind::Lean,
        Some("toml") => Kind::Toml,
        Some("yml" | "yaml") => Kind::Yaml,
        Some("sh") => Kind::Shell,
        Some("json" | "proptest-regressions") => Kind::NoComments,
        Some("md" | "txt") => Kind::Prose,
        _ => Kind::Unknown,
    }
}

pub fn file_violation(path: &str) -> Option<String> {
    match kind(path) {
        Kind::Toml if path != "clippy.toml" && path.ends_with("clippy.toml") => Some(format!(
            "{path}: replaces the bans in the root clippy.toml. Put the setting there."
        )),
        Kind::Toml if path.contains(".cargo/") => Some(format!(
            "{path}: can switch off lints with rustflags. Put the setting in Cargo.toml."
        )),
        Kind::Prose if !PROSE_FILES.contains(&path) => Some(format!(
            "{path}: a new prose file. Write a type, a lint or a test instead, or put the \
             decision in one of {PROSE_FILES:?}. Test data belongs in tests/data or tests/fixtures."
        )),
        Kind::Unknown => Some(format!(
            "{path}: no comment rule for this kind of file. Add it to check_house_rules::kind \
             with a scanner, or as NoComments if the format has none."
        )),
        _ => None,
    }
}

pub fn source_violations(path: &str, source: &str) -> Vec<String> {
    let scan = match kind(path) {
        Kind::Rust => return rust_violations(path, &scan::rust(source)),
        Kind::Lean => return lean_violations(path, &scan::lean(source)),
        Kind::Toml => scan::toml(source),
        Kind::Yaml => scan::yaml(source),
        Kind::Shell => return shell_violations(path, &scan::shell(source)),
        Kind::IgnoreFile => scan::ignore_file(source),
        Kind::Prose | Kind::NoComments | Kind::Unknown => return Vec::new(),
    };
    comment_violations(path, scan.comments.iter())
}

fn shell_violations(path: &str, scan: &Scan) -> Vec<String> {
    scan.comments
        .iter()
        .map(|comment| {
            format!(
                "{path}:{}: {:?} starts with `#`. This check cannot tell a comment from a string \
                 or a heredoc, so it refuses every `#` after a space. Delete a comment; write other \
                 text without it.",
                comment.line, comment.text
            )
        })
        .collect()
}

fn comment_violations<'a>(path: &str, comments: impl Iterator<Item = &'a Comment>) -> Vec<String> {
    comments
        .map(|comment| {
            let shown = comment.text.lines().next().unwrap_or_default();
            format!(
                "{path}:{}: comment {shown:?}. Say it in a name, a type or a test (only \
                 `// SAFETY:` above approved unsafe code is allowed). If a non-obvious OS/UI \
                 workaround genuinely cannot be expressed in a name, type, or test, surface it in \
                 `## Decisions & Risks` on the PR to ask the owner.",
                comment.line
            )
        })
        .collect()
}

fn unjustified_comments(scan: &Scan) -> impl Iterator<Item = &Comment> {
    let lines: Vec<&str> = scan.code.lines().map(str::trim).collect();
    let mut justified = None;
    scan.comments.iter().filter(move |comment| {
        let alone = lines
            .get(comment.line - 1)
            .is_none_or(|code| code.is_empty());
        let reason = comment.text.strip_prefix("// SAFETY:").map(str::trim);
        let continues = justified == Some(comment.line - 1) && comment.text.starts_with("// ");
        let guarded = lines
            .iter()
            .skip(comment.line)
            .find(|code| has_word(code, "unsafe") || !(code.is_empty() || code.starts_with("#[")));
        let allowed = alone
            && (continues || reason.is_some_and(|reason| !reason.is_empty()))
            && guarded.is_some_and(|code| has_word(code, "unsafe"));
        if allowed {
            justified = Some(comment.line);
        }
        !allowed
    })
}

fn attributes(code: &str) -> Vec<(usize, String)> {
    let openers = code.match_indices("#[").chain(code.match_indices("#!["));
    openers
        .map(|(at, _)| {
            let mut depth = 0usize;
            let mut text = String::new();
            for c in code[at..].chars().filter(|c| !c.is_whitespace()) {
                text.push(c);
                match c {
                    '[' => depth += 1,
                    ']' => depth -= 1,
                    _ => continue,
                }
                if depth == 0 {
                    break;
                }
            }
            (code[..at].matches('\n').count() + 1, text)
        })
        .collect()
}

fn rust_violations(path: &str, scan: &Scan) -> Vec<String> {
    let is_exception = |lint: &str| LINT_EXCEPTIONS.contains(&(path, lint));
    let mut found = comment_violations(path, unjustified_comments(scan));
    for (line, attribute) in attributes(&scan.code) {
        if has_word(&attribute, "doc=") {
            found.push(format!(
                "{path}:{line}: a doc attribute is a comment. Say it in a name, a type or a test."
            ));
        }
        if !has_word(&attribute, "allow(") && !has_word(&attribute, "expect(") {
            continue;
        }
        for lint in GUARDED_LINTS {
            if has_word(&attribute, lint) && !is_exception(lint) {
                found.push(format!(
                    "{path}:{line}: switches off {lint}. Change the code instead. If there is no \
                     other way, the owner approves it by adding the file to LINT_EXCEPTIONS."
                ));
            }
        }
    }
    for (index, line) in scan.code.lines().enumerate() {
        if has_word(line, "unsafe") && !is_exception("unsafe_code") {
            found.push(format!(
                "{path}:{}: unsafe code. Use a safe crate. If unsafe is the only way, the owner \
                 approves it by adding the file to LINT_EXCEPTIONS.",
                index + 1
            ));
        }
    }
    found
}

fn lean_violations(path: &str, scan: &Scan) -> Vec<String> {
    let mut found = comment_violations(path, scan.comments.iter());
    for (index, line) in scan.code.lines().enumerate() {
        for word in FORBIDDEN_LEAN_WORDS {
            if has_word(line, word) {
                found.push(format!(
                    "{path}:{}: `{word}`. Proofs may use only the axioms propext, \
                     Classical.choice and Quot.sound: finish the proof, or use `decide`.",
                    index + 1
                ));
            }
        }
    }
    found
}

pub fn manifest_violation(path: &str, manifest: &str) -> Option<String> {
    if path == "Cargo.toml" && !manifest.contains(WORKSPACE_LINTS) {
        return Some(format!(
            "{path}: the workspace lints are not the approved ones. Restore them, or let the owner \
             approve the change in WORKSPACE_LINTS:{WORKSPACE_LINTS}"
        ));
    }
    let inherits = manifest.contains("\n[lints]\nworkspace = true\n");
    (manifest.contains("[package]") && !inherits).then(|| {
        format!(
            "{path}: does not inherit the workspace lints, so unsafe_code, unwrap_used, todo and \
             the rest are off in this crate. Add [lints] with workspace = true."
        )
    })
}
