use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub const OWNER_EMAIL: &str = "53957527+thewhitelisted@users.noreply.github.com";
pub const GITHUB_EMAIL: &str = "noreply@github.com";
pub const ACCEPTED_EMAILS: &[&str] = &[OWNER_EMAIL];

pub const LOG_FORMAT: &str = "--format=%H%x1f%ae%x1f%ce%x1f%B%x1e";
pub const FORMAT_LOG_FORMAT: &str = "--format=%H%x1f%P%x1f%B%x1e";
pub const FORMAT_CUTOFF: &str = "fd605656a49a2811c4879823ffd2bdf67af530d5";

pub const ALLOWED_TYPES: &[&str] = &[
    "feat", "fix", "refactor", "test", "perf", "docs", "ci", "chore",
];

pub const TOP_LEVEL_SCOPES: &[&str] = &["lean", "tools", "docs", "ci", "deps"];
pub const RETIRED_SCOPES: &[&str] = &[];
pub const MAX_SUBJECT_LENGTH: usize = 72;

const SCISSORS_LINE: &str = "# ------------------------ >8 ------------------------";
const AUTOSQUASH_PREFIXES: &[&str] = &["fixup!", "squash!", "amend!"];

const ATTRIBUTION: &[&str] = &[
    "co-authored-by:",
    "claude-session:",
    "assisted-by:",
    "generated-by:",
    "generated with ",
    "signed-off-by: claude",
];

const ATTRIBUTION_LINKS: &[&str] = &[
    "://claude.ai/code",
    "claude.ai/code/",
    "claude.com/claude-code",
    "noreply@anthropic.com",
];

const MADE: &[&str] = &["generated", "created", "made", "written", "authored"];

const CLAUDE_PRODUCTS: &[&str] = &["code", "opus", "sonnet", "haiku", "fable"];

pub fn allowed_scopes(root: &Path) -> Result<Vec<String>, String> {
    let mut scopes: BTreeSet<String> = TOP_LEVEL_SCOPES
        .iter()
        .chain(RETIRED_SCOPES.iter())
        .map(|scope| (*scope).to_owned())
        .collect();

    collect_scoped_dirs(&root.join("crates"), Some("anthology-"), &mut scopes)?;
    collect_scoped_dirs(&root.join("tools"), None, &mut scopes)?;

    Ok(scopes.into_iter().collect())
}

fn collect_scoped_dirs(
    dir: &Path,
    strip_prefix: Option<&str>,
    scopes: &mut BTreeSet<String>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| format!("{}: {error}", dir.display()))?;
        let path = entry.path();
        if !path.is_dir() || !path.join("Cargo.toml").is_file() {
            continue;
        }
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        let scope = match strip_prefix {
            Some(prefix) => match name.strip_prefix(prefix) {
                Some(short) if !short.is_empty() => short.to_owned(),
                _ => continue,
            },
            None if !name.is_empty() => name,
            None => continue,
        };
        scopes.insert(scope);
    }
    Ok(())
}

pub fn strip_commit_msg_comments(raw: &str) -> String {
    let mut kept = Vec::new();
    for line in raw.lines() {
        if line == SCISSORS_LINE {
            break;
        }
        if line.starts_with('#') {
            continue;
        }
        kept.push(line);
    }
    kept.join("\n")
}

pub fn message_attribution_violations(message: &str) -> Vec<String> {
    message
        .lines()
        .map(str::trim)
        .filter(|line| is_attribution(line))
        .map(|line| format!("attribution line {line:?}. Remove it from the message."))
        .collect()
}

pub fn commit_violations(log: &str) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    for record in log.split('\x1e').map(str::trim_start) {
        if record.is_empty() {
            continue;
        }
        let fields: Vec<&str> = record.splitn(4, '\x1f').collect();
        let [hash, author, committer, message] = fields[..] else {
            return Err(format!("unexpected git log record {record:?}"));
        };
        let short = &hash[..hash.len().min(12)];
        let accepted = |address: &str| ACCEPTED_EMAILS.contains(&address);
        if !accepted(author) || !(accepted(committer) || committer == GITHUB_EMAIL) {
            found.push(format!(
                "{short}: the author or committer address is not accepted, because this \
                 repository is public. Owner: run git config user.email {OWNER_EMAIL} and rewrite \
                 the commit before pushing it. Everyone else: commit with your own GitHub noreply \
                 address, and the owner adds it to ACCEPTED_EMAILS."
            ));
        }
        for violation in message_attribution_violations(message) {
            found.push(format!("{short}: {violation}"));
        }
    }
    Ok(found)
}

pub fn commit_format_violations(
    log: &str,
    allowed_scopes: &[String],
) -> Result<Vec<String>, String> {
    let mut found = Vec::new();
    for record in log.split('\x1e').map(str::trim_start) {
        if record.is_empty() {
            continue;
        }
        let fields: Vec<&str> = record.splitn(3, '\x1f').collect();
        let [hash, parents, message] = fields[..] else {
            return Err(format!("unexpected git log record {record:?}"));
        };
        let short = &hash[..hash.len().min(12)];
        let is_merge = parents.split_whitespace().count() >= 2;
        found.extend(format_violations_for_commit(
            Some(short),
            message,
            is_merge,
            allowed_scopes,
        ));
    }
    Ok(found)
}

pub fn message_format_violations(
    message: &str,
    is_merge: bool,
    allowed_scopes: &[String],
) -> Vec<String> {
    format_violations_for_commit(None, message, is_merge, allowed_scopes)
}

fn format_violations_for_commit(
    short: Option<&str>,
    message: &str,
    is_merge: bool,
    allowed_scopes: &[String],
) -> Vec<String> {
    if is_merge {
        return Vec::new();
    }
    let lines: Vec<&str> = message.lines().collect();
    let Some(&subject) = lines.first() else {
        return vec![render_format_error(
            short,
            &["commit message is empty".to_owned()],
            allowed_scopes,
            false,
        )];
    };
    if subject.is_empty() {
        return vec![render_format_error(
            short,
            &["commit message has an empty subject line".to_owned()],
            allowed_scopes,
            false,
        )];
    }
    if is_revert_subject(subject) {
        return Vec::new();
    }
    if AUTOSQUASH_PREFIXES
        .iter()
        .any(|prefix| subject.starts_with(prefix))
    {
        return vec![render_format_error(
            short,
            &[format!(
                "autosquash commit {subject:?} must be autosquashed before merge"
            )],
            allowed_scopes,
            true,
        )];
    }

    let mut reasons = Vec::new();
    let subject_len = subject.chars().count();
    if subject_len > MAX_SUBJECT_LENGTH {
        reasons.push(format!(
            "subject line is {subject_len} characters (maximum is {MAX_SUBJECT_LENGTH}): {subject:?}"
        ));
    }
    if subject.ends_with('.') {
        reasons.push(format!(
            "subject line must not end with a period `.`: {subject:?}"
        ));
    }
    match subject.split_once(": ") {
        None => {
            reasons.push(format!(
                "subject line does not match `<type>(<scope>): <summary>` or `<type>: <summary>`: {subject:?}"
            ));
        }
        Some((header, summary)) => {
            check_header(header, allowed_scopes, &mut reasons);
            check_summary(summary, &mut reasons);
        }
    }
    let has_body = lines.iter().skip(1).any(|line| !line.is_empty());
    if has_body && lines.get(1).is_some_and(|line| !line.is_empty()) {
        reasons.push("line 2 must be empty when a commit body is present".to_owned());
    }
    if reasons.is_empty() {
        Vec::new()
    } else {
        vec![render_format_error(short, &reasons, allowed_scopes, false)]
    }
}

fn is_revert_subject(subject: &str) -> bool {
    subject
        .strip_prefix("Revert \"")
        .and_then(|rest| rest.strip_suffix('"'))
        .is_some_and(|inner| !inner.trim().is_empty())
}

fn check_header(header: &str, allowed_scopes: &[String], reasons: &mut Vec<String>) {
    if let Some((kind, rest)) = header.split_once('(') {
        if !ALLOWED_TYPES.contains(&kind) {
            reasons.push(format!("unknown commit type {kind:?}"));
        }
        match rest.strip_suffix(')') {
            Some(scope) if !scope.is_empty() => {
                if !allowed_scopes.iter().any(|allowed| allowed == scope) {
                    reasons.push(format!("unknown commit scope {scope:?}"));
                }
            }
            Some(_) => {
                reasons.push(
                    "commit scope `()` must not be empty; omit parentheses for repo-wide changes"
                        .to_owned(),
                );
            }
            None => {
                reasons.push(format!(
                    "malformed scope in header {header:?}; expected `<type>(<scope>)`"
                ));
            }
        }
    } else if !ALLOWED_TYPES.contains(&header) {
        reasons.push(format!("unknown commit type {header:?}"));
    }
}

fn check_summary(summary: &str, reasons: &mut Vec<String>) {
    if summary.trim().is_empty() {
        reasons.push("summary after `: ` must not be empty".to_owned());
        return;
    }
    if summary.starts_with(char::is_whitespace) {
        reasons.push("summary must not start with extra whitespace after `: `".to_owned());
        return;
    }
    if !has_valid_summary_start(summary) {
        reasons.push(format!(
            "summary {summary:?} must start lowercase, with an acronym (e.g. `GPUI`, `UTF-8`, \
             `APFS`), or with a backticked identifier"
        ));
    }
}

fn has_valid_summary_start(summary: &str) -> bool {
    let mut chars = summary.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if first.is_lowercase() || first == '`' {
        return true;
    }
    let second = chars.next();
    first.is_ascii_uppercase()
        && second.is_some_and(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
}

fn render_format_error(
    short: Option<&str>,
    reasons: &[String],
    allowed_scopes: &[String],
    is_autosquash: bool,
) -> String {
    let prefix = match short {
        Some(hash) => format!("{hash}: "),
        None => String::new(),
    };
    let reason_text = reasons.join("; ");
    let types = ALLOWED_TYPES.join(", ");
    let scopes = allowed_scopes.join(", ");
    let fix = if is_autosquash {
        "Fix with `git rebase -i --autosquash` (or `git commit --amend` / `git rebase -i`)."
    } else {
        "Fix with `git commit --amend` (for HEAD) or `git rebase -i` (for older commits)."
    };
    format!(
        "{prefix}{reason_text}\n  format: <type>(<scope>): <summary> (scope optional: <type>: <summary>)\n  allowed types: {types}\n  valid scopes: {scopes}\n  {fix}"
    )
}

fn is_attribution(line: &str) -> bool {
    let start = line.trim_start_matches(|c: char| !c.is_alphanumeric());
    let lowered = start.to_lowercase();
    ATTRIBUTION.iter().any(|mark| lowered.starts_with(mark))
        || ATTRIBUTION_LINKS.iter().any(|link| lowered.contains(link))
        || names_claude_as_the_maker(&lowered)
}

fn names_claude_as_the_maker(lowered: &str) -> bool {
    lowered.match_indices("claude").any(|(at, name)| {
        let before: Vec<&str> = words(&lowered[..at])
            .filter(|word| *word != "the")
            .collect();
        matches!(before[..], [.., made, "by" | "with"] if MADE.contains(&made))
            && !is_part_of_a_longer_name(&lowered[at + name.len()..])
    })
}

fn is_part_of_a_longer_name(after_claude: &str) -> bool {
    let Some(next) = words(after_claude).next() else {
        return false;
    };
    let gap = after_claude.split(char::is_alphanumeric).next();
    let joined =
        gap.is_some_and(|gap| gap.trim().is_empty() || (gap.chars().count() == 1 && gap != ","));
    let is_version = next.chars().all(|c| c.is_ascii_digit());
    joined && next != "and" && !is_version && !CLAUDE_PRODUCTS.contains(&next)
}

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_alphanumeric())
        .filter(|word| !word.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repository_root;

    fn record(author: &str, committer: &str, message: &str) -> String {
        format!("0123456789abcdef\x1f{author}\x1f{committer}\x1f{message}\n\x1e\n")
    }

    fn format_record(parents: &str, message: &str) -> String {
        format!("0123456789abcdef\x1f{parents}\x1f{message}\n\x1e\n")
    }

    fn sample_scopes() -> Vec<String> {
        [
            "app",
            "check-house-rules",
            "ci",
            "cli",
            "deps",
            "docs",
            "git",
            "layout",
            "lean",
            "math",
            "parse",
            "text",
            "tools",
            "vault",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect()
    }

    #[test]
    fn owner_and_github_merge_commits_pass() {
        let log = record(
            OWNER_EMAIL,
            OWNER_EMAIL,
            "Add the index\n\nGenerated files stay.\nGenerated by the build: Audit.lean.\n\
             Keep CLAUDE.md as it is.",
        ) + &record(OWNER_EMAIL, GITHUB_EMAIL, "Merge pull request #1");
        assert_eq!(commit_violations(&log), Ok(vec![]));
        assert_eq!(commit_violations(""), Ok(vec![]));
    }

    #[test]
    fn lines_that_only_mention_claude_pass() {
        for line in [
            "Generated by tools/lean-audit.sh, as CLAUDE.md asks",
            "generated by Claude Dupont's script from the icon set",
            "Generated by Claude Dupont, 4 icons and a font",
            "generated by Claude's script",
            "generated by Claudette, our designer",
            "Written by hand, and Claude, Opus and Sonnet are only names here",
            "The list made by claude.rs and the one made by claude-names",
            "Refuse claude.ai/code links in commit messages",
            "Write the rule in CLAUDE.md",
            "Signed-off-by: Jo Claude",
        ] {
            let log = record(OWNER_EMAIL, OWNER_EMAIL, &format!("Title\n\n{line}"));
            assert_eq!(commit_violations(&log), Ok(vec![]), "{line}");
        }
    }

    #[test]
    fn any_other_address_fails_without_printing_it() {
        for (author, committer) in [
            ("someone@example.com", OWNER_EMAIL),
            (OWNER_EMAIL, "someone@example.com"),
            (GITHUB_EMAIL, GITHUB_EMAIL),
        ] {
            let found = commit_violations(&record(author, committer, "x")).expect("valid log");
            assert_eq!(found.len(), 1, "{author} {committer}");
            assert!(found[0].starts_with("0123456789ab: the author or committer"));
            assert!(!found[0].contains("example.com"));
            assert!(found[0].contains(&format!("Owner: run git config user.email {OWNER_EMAIL}")));
            assert!(
                found[0].contains("Everyone else: commit with your own GitHub noreply address")
            );
        }
    }

    #[test]
    fn attribution_lines_fail() {
        for line in [
            "Co-Authored-By: Claude <noreply@anthropic.com>",
            "co-authored-by: x",
            "\u{1F916} Generated with [Claude Code](https://claude.com/claude-code)",
            "Claude-Session: https://claude.ai/code/x",
            "Assisted-by: a model",
            "Generated-by: a tool",
            "Generated by Claude Code",
            "_Generated by [Claude Code](https://claude.com/claude-code)_",
            "generated by the claude code agent",
            "Generated with Claude Code",
            "https://claude.ai/code/session_0123",
            "Session: <https://claude.ai/code/session_0123>",
            "See [the session](https://Claude.ai/code/session_0123).",
            "claude.ai/code/session_0123",
            "Generated by Claude",
            "Generated by Claude Opus 5",
            "Generated by Claude <noreply@anthropic.com>",
            "This commit was generated by Claude Code",
            "Created with Claude Code",
            "Written by Claude.",
            "Written by Claude. Checked by hand.",
            "Generated by Claude, an AI assistant",
            "Generated by Claude,checked by hand",
            "Generated by Claude and checked by hand",
            "Generated by Claude 4.5 Sonnet",
            "Generated by [Claude](https://claude.ai)",
            "Signed-off-by: Claude <claude@example.com>",
            "Signed-off-by: Claude Code",
            "https://claude.com/claude-code",
            "claude.com/claude-code",
        ] {
            let log = record(
                OWNER_EMAIL,
                OWNER_EMAIL,
                &format!("Title\n\nBody\n\n{line}"),
            );
            let found = commit_violations(&log).expect("valid log");
            assert_eq!(found.len(), 1, "{line}");
        }
    }

    #[test]
    fn every_word_for_made_and_every_product_is_found() {
        let made = ["generated", "created", "made", "written", "authored"];
        let products = ["code", "opus", "sonnet", "haiku", "fable"];
        assert_eq!(MADE, made);
        assert_eq!(CLAUDE_PRODUCTS, products);
        for made in made {
            assert!(is_attribution(&format!("{made} by Claude")), "{made}");
        }
        for product in products {
            let line = format!("This was made with Claude {product} today");
            assert!(is_attribution(&line), "{line}");
        }
    }

    #[test]
    fn a_malformed_log_is_an_error() {
        assert!(commit_violations("no separators\x1e").is_err());
        assert!(commit_format_violations("no separators\x1e", &sample_scopes()).is_err());
    }

    #[test]
    fn valid_commit_messages_pass_format_check() {
        let scopes = sample_scopes();
        for message in [
            "feat(app): add outline sidebar",
            "fix(vault): handle empty directory",
            "refactor(text): simplify rope cursor",
            "test(parse): cover nested blockquotes",
            "perf(layout): cache line widths",
            "docs(docs): clarify layering rules",
            "ci(ci): cache cargo registry",
            "chore(deps): bump serde",
            "chore: update workspace metadata",
            "feat(check-house-rules): enforce commit message format",
            "feat(app): GPUI window resize handling",
            "fix(text): UTF-8 boundary slicing",
            "fix(vault): APFS clone fallback",
            "feat(app): A11y focus ring",
            "fix(parse): H2 heading spacing",
            "refactor(text): `PieceTree` node split",
            "feat(app): add sidebar\n\nThis body line can be arbitrarily long without triggering any hard line wrap limit in the checker.",
            "Revert \"feat(app): add outline sidebar\"",
            "Revert \"anything non-empty\"\n\nThis reverts commit 1234567.",
        ] {
            assert_eq!(
                message_format_violations(message, false, &scopes),
                Vec::<String>::new(),
                "{message}"
            );
        }

        let exact_72 = format!("feat(app): {}", "a".repeat(72 - "feat(app): ".len()));
        assert_eq!(exact_72.chars().count(), 72);
        assert_eq!(
            message_format_violations(&exact_72, false, &scopes),
            Vec::<String>::new()
        );
    }

    #[test]
    fn invalid_types_and_scopes_fail_with_guidance() {
        let scopes = sample_scopes();
        for message in [
            "feature(app): add sidebar",
            "build(app): add sidebar",
            "FEAT(app): add sidebar",
            "feat(unknown): add sidebar",
            "feat(anthology-app): add sidebar",
            "feat(): add sidebar",
            "feat(app: add sidebar",
            "feat)app(: add sidebar",
            "add sidebar without prefix",
            "feat(app):no space after colon",
        ] {
            let found = message_format_violations(message, false, &scopes);
            assert_eq!(found.len(), 1, "{message}");
            assert!(found[0].contains("<type>(<scope>): <summary>"), "{message}");
            assert!(found[0].contains("allowed types:"), "{message}");
            assert!(found[0].contains("valid scopes:"), "{message}");
            assert!(found[0].contains("git commit --amend"), "{message}");
            assert!(found[0].contains("git rebase -i"), "{message}");
        }
    }

    #[test]
    fn subject_length_casing_and_punctuation_rules_are_enforced() {
        let scopes = sample_scopes();
        let too_long = format!("feat(app): {}", "a".repeat(73 - "feat(app): ".len()));
        assert_eq!(too_long.chars().count(), 73);

        for (message, expected_fragment) in [
            (too_long.as_str(), "73 characters"),
            ("feat(app): Add sidebar", "must start lowercase"),
            ("fix(vault): Fix crash", "must start lowercase"),
            ("feat(app): A single letter", "must start lowercase"),
            ("feat(app): X", "must start lowercase"),
            ("feat(app): add sidebar.", "must not end with a period"),
            ("feat(app): ", "must not be empty"),
            ("feat(app):   ", "must not be empty"),
            ("feat(app):  double space", "extra whitespace"),
            ("", "empty"),
            ("\nfeat(app): leading blank", "empty subject line"),
            ("Revert \"\"", "does not match"),
            ("Revert \"   \"", "does not match"),
        ] {
            let found = message_format_violations(message, false, &scopes);
            assert_eq!(found.len(), 1, "{message:?}");
            assert!(
                found[0].contains(expected_fragment),
                "expected {expected_fragment:?} in {:?}",
                found[0]
            );
        }
    }

    #[test]
    fn body_requires_blank_second_line() {
        let scopes = sample_scopes();
        let bad = "feat(app): add sidebar\nmissing blank line";
        let found = message_format_violations(bad, false, &scopes);
        assert_eq!(found.len(), 1);
        assert!(found[0].contains("line 2 must be empty"));

        let whitespace_line_two = "feat(app): add sidebar\n   \nbody text";
        let found = message_format_violations(whitespace_line_two, false, &scopes);
        assert_eq!(found.len(), 1);
        assert!(found[0].contains("line 2 must be empty"));

        let trailing_blank = "feat(app): add sidebar\n\n";
        assert_eq!(
            message_format_violations(trailing_blank, false, &scopes),
            Vec::<String>::new()
        );
    }

    #[test]
    fn autosquash_commits_are_explicitly_rejected() {
        let scopes = sample_scopes();
        for message in [
            "fixup! feat(app): add sidebar",
            "squash! fix(vault): handle empty dir",
            "amend! refactor(text): simplify cursor",
        ] {
            let found = message_format_violations(message, false, &scopes);
            assert_eq!(found.len(), 1, "{message}");
            assert!(found[0].contains("autosquash"), "{message}");
            assert!(found[0].contains("git rebase -i --autosquash"), "{message}");
        }
    }

    #[test]
    fn merge_commits_are_exempt_only_with_multiple_parents() {
        let scopes = sample_scopes();
        let merge_log = format_record("aaaa1111 bbbb2222", "Merge branch 'main' into feature");
        assert_eq!(commit_format_violations(&merge_log, &scopes), Ok(vec![]));

        let spoofed_log = format_record("aaaa1111", "Merge branch 'main' into feature");
        let found = commit_format_violations(&spoofed_log, &scopes).expect("valid log");
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("0123456789ab: "));

        let root_commit = format_record("", "Initial commit");
        let found = commit_format_violations(&root_commit, &scopes).expect("valid log");
        assert_eq!(found.len(), 1);
        assert!(found[0].starts_with("0123456789ab: "));
    }

    #[test]
    fn strip_commit_msg_comments_removes_comments_and_scissors() {
        let raw = "\
feat(app): add sidebar

Body paragraph.
# Please enter the commit message for your changes.
# Changes to be committed:
# ------------------------ >8 ------------------------
# Do not modify or remove the line above.
diff --git a/foo.rs b/foo.rs
+Co-Authored-By: Claude <noreply@anthropic.com>
";
        let cleaned = strip_commit_msg_comments(raw);
        assert_eq!(cleaned, "feat(app): add sidebar\n\nBody paragraph.");
        assert_eq!(
            message_attribution_violations(&cleaned),
            Vec::<String>::new()
        );

        let crlf = "feat(app): add sidebar\r\n\r\nBody line.\r\n# comment\r\n\
                    # ------------------------ >8 ------------------------\r\ndiff\r\n";
        assert_eq!(
            strip_commit_msg_comments(crlf),
            "feat(app): add sidebar\n\nBody line."
        );

        let comment_only = "# first comment\n# second comment\n";
        assert_eq!(strip_commit_msg_comments(comment_only), "");
        let found = message_format_violations(
            &strip_commit_msg_comments(comment_only),
            false,
            &sample_scopes(),
        );
        assert_eq!(found.len(), 1);
        assert!(found[0].contains("empty"));
    }

    #[test]
    fn allowed_scopes_are_derived_from_repository() {
        let scopes = allowed_scopes(&repository_root()).expect("repository scopes");
        for expected in [
            "app",
            "cli",
            "git",
            "layout",
            "math",
            "parse",
            "text",
            "vault",
            "check-house-rules",
            "check-layering",
            "gen-vault",
            "lake-build",
            "long-run",
            "test-knobs",
            "lean",
            "tools",
            "docs",
            "ci",
            "deps",
        ] {
            assert!(
                scopes.iter().any(|scope| scope == expected),
                "missing derived scope {expected:?} in {scopes:?}"
            );
        }
        assert!(!scopes.iter().any(|scope| scope == "git-hooks"));
        assert!(!scopes.iter().any(|scope| scope.starts_with("anthology-")));
    }
}
