pub mod commits;
pub mod lean_suites;
pub mod scan;
pub mod tokens;

use scan::{Comment, Scan, has_word};

pub const PROSE_FILES: &[&str] = &["BUILD_PLAN.md", "CLAUDE.md", "DESIGN.md", "SPEC.md"];

pub const APPROVED_UNSAFE: &[&str] = &["crates/strata-vault/src/disk_guard.rs"];

const FORBIDDEN_LEAN_WORDS: &[&str] = &[
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "+native",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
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

pub fn kind(path: &str) -> Kind {
    let name = path.rsplit('/').next().unwrap_or(path);
    let is_test_data = path.split('/').any(|part| part == "tests");
    match name {
        ".gitignore" => return Kind::IgnoreFile,
        "Cargo.lock" | "LICENSE-APACHE" | "LICENSE-MIT" | "lean-toolchain" | ".gitkeep" => {
            return Kind::NoComments;
        }
        _ => {}
    }
    match name.rsplit_once('.').map(|(_, extension)| extension) {
        Some("rs") => Kind::Rust,
        Some("lean") => Kind::Lean,
        Some("toml") => Kind::Toml,
        Some("yml" | "yaml") => Kind::Yaml,
        Some("sh") => Kind::Shell,
        Some("json" | "proptest-regressions") => Kind::NoComments,
        Some("md" | "txt") if is_test_data => Kind::NoComments,
        Some("md" | "txt") => Kind::Prose,
        _ => Kind::Unknown,
    }
}

pub fn file_violation(path: &str) -> Option<String> {
    match kind(path) {
        Kind::Prose if !PROSE_FILES.contains(&path) => Some(format!(
            "{path}: a new prose file. Write a type, a lint or a test instead, or put the \
             decision in one of {PROSE_FILES:?}. Test data belongs under a tests folder."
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
        Kind::Shell => scan::shell(source),
        Kind::IgnoreFile => scan::ignore_file(source),
        Kind::Prose | Kind::NoComments | Kind::Unknown => return Vec::new(),
    };
    comment_violations(path, scan.comments.iter())
}

fn comment_violations<'a>(path: &str, comments: impl Iterator<Item = &'a Comment>) -> Vec<String> {
    comments
        .map(|comment| {
            let shown = comment.text.lines().next().unwrap_or_default();
            format!(
                "{path}:{}: comment {shown:?}. Say it in a name, a type or a test (only \
                 `// SAFETY:` above approved unsafe code is allowed).",
                comment.line
            )
        })
        .collect()
}

fn is_safety_comment(comment: &Comment, scan: &Scan) -> bool {
    let reason = comment.text.strip_prefix("// SAFETY:").map(str::trim);
    let next = scan
        .code
        .lines()
        .skip(comment.line)
        .find(|line| !line.trim().is_empty());
    reason.is_some_and(|reason| !reason.is_empty())
        && next.is_some_and(|line| has_word(line, "unsafe"))
}

fn rust_violations(path: &str, scan: &Scan) -> Vec<String> {
    let mut found = comment_violations(
        path,
        scan.comments
            .iter()
            .filter(|comment| !is_safety_comment(comment, scan)),
    );
    for (index, line) in scan.code.lines().enumerate() {
        let dense: String = line.chars().filter(|c| !c.is_whitespace()).collect();
        if dense.contains("[doc=") {
            found.push(format!(
                "{path}:{}: a doc attribute is a comment. Say it in a name, a type or a test.",
                index + 1
            ));
        }
        if has_word(line, "unsafe_code") && !APPROVED_UNSAFE.contains(&path) {
            found.push(format!(
                "{path}:{}: lifts the unsafe_code lint. Use a safe crate. If unsafe is the only \
                 way, the owner approves it by adding the file to APPROVED_UNSAFE.",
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
    let mut section = "";
    let mut is_package = false;
    let mut inherits = false;
    for line in manifest.lines().map(str::trim) {
        if line.starts_with('[') {
            section = line;
            is_package |= section == "[package]";
        }
        inherits |= section == "[lints]" && line.replace(' ', "") == "workspace=true";
    }
    (is_package && !inherits).then(|| {
        format!(
            "{path}: does not inherit the workspace lints, so unsafe_code, unwrap_used, todo and \
             the rest are off in this crate. Add [lints] with workspace = true."
        )
    })
}
