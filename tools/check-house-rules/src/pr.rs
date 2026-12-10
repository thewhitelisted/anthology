use serde_json::Value;

use crate::commits::{message_attribution_violations, message_format_violations};

pub const REQUIRED_SECTIONS: &[&str] = &["## What & Why", "## Decisions & Risks", "## Verified"];

pub const REQUIRED_SKELETON: &str = "\
## What & Why
- ...

## Decisions & Risks
None (or list assumptions / tradeoffs needing owner sign-off)

## Verified
- ... (commands run + reviewer verdict)";

pub fn pr_violations(title: &str, body: &str, allowed_scopes: &[String]) -> Vec<String> {
    let mut violations = Vec::new();
    if title.contains('\n') || title.contains('\r') {
        violations.push(format!(
            "PR title must be a single line (no newline characters): {title:?}\n  format: <type>(<scope>): <summary> (scope optional: <type>: <summary>)"
        ));
    } else {
        for violation in message_format_violations(title, false, allowed_scopes) {
            violations.push(format!("PR title: {violation}"));
        }
    }
    for violation in message_attribution_violations(title) {
        violations.push(format!("PR title: {violation}"));
    }
    for violation in message_attribution_violations(body) {
        violations.push(format!("PR body: {violation}"));
    }
    violations.extend(body_section_violations(body));
    violations
}

pub fn pr_event_violations(
    event_json: &str,
    allowed_scopes: &[String],
) -> Result<Vec<String>, String> {
    let value: Value = serde_json::from_str(event_json)
        .map_err(|error| format!("pull_request event JSON is invalid: {error}"))?;
    let pull_request = value
        .get("pull_request")
        .and_then(Value::as_object)
        .ok_or_else(|| "pull_request event JSON is missing `pull_request` object".to_owned())?;
    let title = pull_request
        .get("title")
        .and_then(Value::as_str)
        .ok_or_else(|| {
            "pull_request event JSON is missing string `pull_request.title`".to_owned()
        })?;
    let body = match pull_request.get("body") {
        None | Some(Value::Null) => "",
        Some(Value::String(text)) => text.as_str(),
        Some(_) => {
            return Err(
                "pull_request event JSON `pull_request.body` must be a string or null".to_owned(),
            );
        }
    };
    Ok(pr_violations(title, body, allowed_scopes))
}

fn body_section_violations(body: &str) -> Vec<String> {
    let mut occurrences: [Vec<bool>; REQUIRED_SECTIONS.len()] = Default::default();
    let mut current: Option<usize> = None;
    let mut fence: Option<(char, usize)> = None;
    let mut in_html_comment = false;

    for line in body.lines() {
        if let Some((fence_char, fence_len)) = fence {
            let trimmed = line.trim();
            if is_fence_close(trimmed, fence_char, fence_len) {
                fence = None;
            } else if !trimmed.is_empty()
                && let Some(index) = current
                && let Some(slot) = occurrences[index].last_mut()
            {
                *slot = true;
            }
            continue;
        }

        let cleaned = strip_html_comments_line(line, &mut in_html_comment);
        let trimmed = cleaned.trim();
        if let Some(opened) = parse_fence_open(trimmed) {
            fence = Some(opened);
            continue;
        }
        if trimmed == "##" || trimmed.starts_with("## ") {
            if let Some(index) = REQUIRED_SECTIONS
                .iter()
                .position(|&heading| heading == trimmed)
            {
                occurrences[index].push(false);
                current = Some(index);
            } else {
                current = None;
            }
            continue;
        }
        if !trimmed.is_empty()
            && let Some(index) = current
            && let Some(slot) = occurrences[index].last_mut()
        {
            *slot = true;
        }
    }

    let mut reasons = Vec::new();
    for (index, heading) in REQUIRED_SECTIONS.iter().enumerate() {
        let seen = &occurrences[index];
        if seen.is_empty() {
            reasons.push(format!("missing required section {heading:?}"));
        } else {
            if seen.len() > 1 {
                reasons.push(format!(
                    "duplicate required section {heading:?} (found {} times)",
                    seen.len()
                ));
            }
            if seen.iter().any(|&non_empty| !non_empty) {
                reasons.push(format!("required section {heading:?} must not be empty"));
            }
        }
    }

    if reasons.is_empty() {
        Vec::new()
    } else {
        vec![format!(
            "PR body: {}\n\nRequired PR body sections:\n{REQUIRED_SKELETON}",
            reasons.join("; ")
        )]
    }
}

fn parse_fence_open(trimmed: &str) -> Option<(char, usize)> {
    let ch = trimmed.chars().next()?;
    if ch != '`' && ch != '~' {
        return None;
    }
    let len = trimmed.chars().take_while(|&c| c == ch).count();
    if len < 3 {
        return None;
    }
    let info = &trimmed[len..];
    if ch == '`' && info.contains('`') {
        return None;
    }
    Some((ch, len))
}

fn is_fence_close(trimmed: &str, fence_char: char, fence_len: usize) -> bool {
    let count = trimmed.chars().take_while(|&c| c == fence_char).count();
    count >= fence_len && trimmed[count..].trim().is_empty()
}

fn strip_html_comments_line(line: &str, in_comment: &mut bool) -> String {
    let mut out = String::new();
    let mut rest = line;
    while !rest.is_empty() {
        if *in_comment {
            if let Some(end) = rest.find("-->") {
                *in_comment = false;
                rest = &rest[end + 3..];
            } else {
                break;
            }
        } else if let Some(start) = rest.find("<!--") {
            out.push_str(&rest[..start]);
            *in_comment = true;
            rest = &rest[start + 4..];
        } else {
            out.push_str(rest);
            break;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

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

    const VALID_BODY: &str = "\
## What & Why
- Enforce PR title and required body sections in CI.

## Decisions & Risks
None

## Verified
- `cargo test -p check-house-rules --locked`
- Reviewer approved
";

    #[test]
    fn valid_pr_passes() {
        let scopes = sample_scopes();
        assert_eq!(
            pr_violations(
                "feat(check-house-rules): enforce PR metadata checks",
                VALID_BODY,
                &scopes,
            ),
            Vec::<String>::new()
        );
        assert_eq!(
            pr_violations(
                "Revert \"feat(app): add outline sidebar\"",
                VALID_BODY,
                &scopes,
            ),
            Vec::<String>::new()
        );
    }

    #[test]
    fn valid_pr_with_subheadings_and_code_block_content_passes() {
        let scopes = sample_scopes();
        let body = "\
## What & Why
### Summary
<!-- inline comment --> Adds PR validation.

## Decisions & Risks
None

## Verified
```
cargo test -p check-house-rules --locked
```
";
        assert_eq!(
            pr_violations("feat(check-house-rules): add PR check", body, &scopes),
            Vec::<String>::new()
        );
    }

    #[test]
    fn invalid_pr_title_fails() {
        let scopes = sample_scopes();
        for title in [
            "Add PR checks",
            "feat(unknown): add PR checks",
            "feat(app): Add uppercase.",
            "fixup! feat(app): add sidebar",
            "",
        ] {
            let found = pr_violations(title, VALID_BODY, &scopes);
            assert_eq!(found.len(), 1, "{title:?}: {found:?}");
            assert!(found[0].starts_with("PR title: "), "{found:?}");
        }
    }

    #[test]
    fn multiline_pr_title_fails() {
        let scopes = sample_scopes();
        for title in [
            "feat(app): add sidebar\nsecond line",
            "feat(app): add sidebar\rsecond line",
        ] {
            let found = pr_violations(title, VALID_BODY, &scopes);
            assert_eq!(found.len(), 1, "{title:?}: {found:?}");
            assert!(found[0].contains("single line"), "{found:?}");
        }
    }

    #[test]
    fn title_attribution_fails() {
        let scopes = sample_scopes();
        let found = pr_violations("feat(app): generated by Claude Code", VALID_BODY, &scopes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].starts_with("PR title: attribution line"),
            "{found:?}"
        );
    }

    #[test]
    fn body_attribution_fails() {
        let scopes = sample_scopes();
        let body = format!("{VALID_BODY}\nCo-Authored-By: Claude <noreply@anthropic.com>\n");
        let found = pr_violations("feat(app): add sidebar", &body, &scopes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].starts_with("PR body: attribution line"),
            "{found:?}"
        );
    }

    #[test]
    fn missing_each_required_heading_fails_with_skeleton() {
        let scopes = sample_scopes();
        let cases = [
            (
                "## Decisions & Risks\nNone\n\n## Verified\n- ok\n",
                "## What & Why",
            ),
            (
                "## What & Why\n- ok\n\n## Verified\n- ok\n",
                "## Decisions & Risks",
            ),
            (
                "## What & Why\n- ok\n\n## Decisions & Risks\nNone\n",
                "## Verified",
            ),
        ];
        for (body, missing) in cases {
            let found = pr_violations("feat(app): add sidebar", body, &scopes);
            assert_eq!(found.len(), 1, "{missing}: {found:?}");
            assert!(
                found[0].contains(&format!("missing required section {missing:?}")),
                "{found:?}"
            );
            assert!(found[0].contains(REQUIRED_SKELETON), "{found:?}");
        }
    }

    #[test]
    fn heading_case_sensitivity_is_enforced() {
        let scopes = sample_scopes();
        let body = "\
## What & why
- detail

## Decisions & Risks
None

## Verified
- ok
";
        let found = pr_violations("feat(app): add sidebar", body, &scopes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].contains("missing required section \"## What & Why\""),
            "{found:?}"
        );
        assert!(found[0].contains(REQUIRED_SKELETON), "{found:?}");
    }

    #[test]
    fn empty_and_comment_only_sections_fail_with_skeleton() {
        let scopes = sample_scopes();
        let empty = "\
## What & Why

## Decisions & Risks
None

## Verified
- ok
";
        let found = pr_violations("feat(app): add sidebar", empty, &scopes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].contains("required section \"## What & Why\" must not be empty"),
            "{found:?}"
        );
        assert!(found[0].contains(REQUIRED_SKELETON), "{found:?}");

        let comment_only = "\
## What & Why
- detail

## Decisions & Risks
<!-- None or list tradeoffs -->

## Verified
<!--
multiline placeholder
-->
   
";
        let found = pr_violations("feat(app): add sidebar", comment_only, &scopes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].contains("required section \"## Decisions & Risks\" must not be empty"),
            "{found:?}"
        );
        assert!(
            found[0].contains("required section \"## Verified\" must not be empty"),
            "{found:?}"
        );
        assert!(found[0].contains(REQUIRED_SKELETON), "{found:?}");
    }

    #[test]
    fn headings_inside_fenced_code_blocks_do_not_count() {
        let scopes = sample_scopes();
        for fence in ["```", "~~~"] {
            let body = format!(
                "\
## What & Why
Example template:
{fence}markdown
## Decisions & Risks
None

## Verified
- cargo test
{fence}
"
            );
            let found = pr_violations("feat(app): add sidebar", &body, &scopes);
            assert_eq!(found.len(), 1, "{fence}: {found:?}");
            assert!(
                found[0].contains("missing required section \"## Decisions & Risks\""),
                "{found:?}"
            );
            assert!(
                found[0].contains("missing required section \"## Verified\""),
                "{found:?}"
            );
            assert!(found[0].contains(REQUIRED_SKELETON), "{found:?}");
        }
    }

    #[test]
    fn duplicate_required_heading_fails_with_skeleton() {
        let scopes = sample_scopes();
        let body = "\
## What & Why
- first

## What & Why
- second

## Decisions & Risks
None

## Verified
- ok
";
        let found = pr_violations("feat(app): add sidebar", body, &scopes);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].contains("duplicate required section \"## What & Why\""),
            "{found:?}"
        );
        assert!(found[0].contains(REQUIRED_SKELETON), "{found:?}");
    }

    #[test]
    fn pr_event_violations_handles_valid_null_body_and_malformed_json() {
        let scopes = sample_scopes();
        let valid_event = serde_json::json!({
            "pull_request": {
                "title": "feat(check-house-rules): enforce PR metadata",
                "body": VALID_BODY,
            }
        })
        .to_string();
        assert_eq!(
            pr_event_violations(&valid_event, &scopes),
            Ok(Vec::<String>::new())
        );

        let null_body = serde_json::json!({
            "pull_request": {
                "title": "feat(check-house-rules): enforce PR metadata",
                "body": null,
            }
        })
        .to_string();
        let found = pr_event_violations(&null_body, &scopes).expect("valid event JSON");
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("missing required section \"## What & Why\""));
        assert!(found[0].contains(REQUIRED_SKELETON));

        for bad in [
            "not json",
            "{}",
            r#"{"pull_request": {}}"#,
            r#"{"pull_request": {"title": 123, "body": ""}}"#,
            r#"{"pull_request": {"title": "feat(app): ok", "body": 123}}"#,
        ] {
            assert!(pr_event_violations(bad, &scopes).is_err(), "{bad}");
        }
    }
}
