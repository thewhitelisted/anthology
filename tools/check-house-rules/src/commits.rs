pub const OWNER_EMAIL: &str = "53957527+thewhitelisted@users.noreply.github.com";
pub const GITHUB_EMAIL: &str = "noreply@github.com";
pub const ACCEPTED_EMAILS: &[&str] = &[OWNER_EMAIL];

pub const LOG_FORMAT: &str = "--format=%H%x1f%ae%x1f%ce%x1f%B%x1e";

const ATTRIBUTION: &[&str] = &[
    "co-authored-by:",
    "claude-session:",
    "assisted-by:",
    "generated-by:",
    "generated with ",
];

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
        for line in message.lines().map(str::trim) {
            if is_attribution(line) {
                found.push(format!(
                    "{short}: attribution line {line:?}. Remove it from the message."
                ));
            }
        }
    }
    Ok(found)
}

fn is_attribution(line: &str) -> bool {
    let start = line.trim_start_matches(|c: char| !c.is_alphanumeric());
    let lowered = start.to_lowercase();
    ATTRIBUTION.iter().any(|mark| lowered.starts_with(mark))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(author: &str, committer: &str, message: &str) -> String {
        format!("0123456789abcdef\x1f{author}\x1f{committer}\x1f{message}\n\x1e\n")
    }

    #[test]
    fn owner_and_github_merge_commits_pass() {
        let log = record(
            OWNER_EMAIL,
            OWNER_EMAIL,
            "Add the index\n\nGenerated files stay.",
        ) + &record(OWNER_EMAIL, GITHUB_EMAIL, "Merge pull request #1");
        assert_eq!(commit_violations(&log), Ok(vec![]));
        assert_eq!(commit_violations(""), Ok(vec![]));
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
    fn a_malformed_log_is_an_error() {
        assert!(commit_violations("no separators\x1e").is_err());
    }
}
