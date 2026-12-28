use std::fmt::Write;
use std::iter::Peekable;
use std::str::Chars;

pub const RECORDED_PREFIXES: &[&str] = &["ANTHOLOGY_", "PROPTEST_", "CARGO_PROFILE_"];

pub const USAGE: &str = "usage: long-run <name> [--expect <line>]... -- <cargo arguments>";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    pub name: String,
    pub expected: Vec<String>,
    pub cargo: Vec<String>,
}

pub fn plan(args: &[String]) -> Result<Plan, String> {
    let (name, mut rest) = match args {
        [name, rest @ ..] if !name.starts_with('-') && !name.contains('/') => (name, rest),
        _ => return Err(USAGE.to_owned()),
    };
    let mut expected = Vec::new();
    loop {
        match rest {
            [flag, line, more @ ..] if flag == "--expect" => {
                expected.push(line.clone());
                rest = more;
            }
            [separator, cargo @ ..] if separator == "--" && !cargo.is_empty() => {
                return Ok(Plan {
                    name: name.clone(),
                    expected,
                    cargo: cargo.to_vec(),
                });
            }
            _ => return Err(USAGE.to_owned()),
        }
    }
}

pub fn recorded(variables: impl IntoIterator<Item = (String, String)>) -> Vec<(String, String)> {
    let mut kept: Vec<(String, String)> = variables
        .into_iter()
        .filter(|(name, _)| RECORDED_PREFIXES.iter().any(|p| name.starts_with(p)))
        .collect();
    kept.sort();
    kept
}

pub fn failed_tests(output: &str) -> Vec<String> {
    output
        .lines()
        .filter_map(|line| line.strip_prefix("test ")?.strip_suffix(" ... FAILED"))
        .map(str::to_owned)
        .collect()
}

pub fn missing_lines<'a>(output: &str, expected: &'a [String]) -> Vec<&'a str> {
    expected
        .iter()
        .filter(|line| !output.lines().any(|seen| seen == line.as_str()))
        .map(String::as_str)
        .collect()
}

pub fn shell_word(word: &str) -> String {
    let plain = !word.is_empty()
        && word
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "_./:=,+-".contains(c));
    if plain {
        word.to_owned()
    } else {
        format!("'{}'", word.replace('\'', r"'\''"))
    }
}

pub fn command_line(env: &[(String, String)], cargo: &[String]) -> String {
    let assignments = env
        .iter()
        .map(|(name, value)| format!("{name}={}", shell_word(value)));
    let words = cargo.iter().map(|word| shell_word(word));
    assignments
        .chain(["cargo".to_owned()])
        .chain(words)
        .collect::<Vec<_>>()
        .join(" ")
}

pub fn reproduction(env: &[(String, String)], cargo: &[String], test: &str) -> String {
    let build: Vec<String> = cargo
        .iter()
        .take_while(|word| *word != "--")
        .cloned()
        .chain(["--", "--include-ignored", "--exact", test].map(str::to_owned))
        .collect();
    command_line(env, &build)
}

pub fn header(
    name: &str,
    commit: &str,
    toolchain: &str,
    env: &[(String, String)],
    cargo: &[String],
) -> String {
    let mut text = format!("long run: {name}\ncommit: {commit}\ntoolchain: {toolchain}\n");
    for (variable, value) in env {
        writeln!(text, "{variable}={value}").expect("writing to a String does not fail");
    }
    writeln!(text, "command: {}", command_line(env, cargo))
        .expect("writing to a String does not fail");
    text
}

pub struct Outcome<'a> {
    pub succeeded: bool,
    pub status: String,
    pub output: &'a str,
}

pub fn report(
    header: &str,
    env: &[(String, String)],
    plan: &Plan,
    outcome: &Outcome,
) -> Option<String> {
    let output = without_colour(outcome.output);
    let failed = failed_tests(&output);
    let missing = missing_lines(&output, &plan.expected);
    if outcome.succeeded && failed.is_empty() && missing.is_empty() {
        return None;
    }
    let mut text = format!("{header}status: {}\n", outcome.status);
    for test in &failed {
        let again = reproduction(env, &plan.cargo, test);
        writeln!(text, "\nfailed: {test}\nreproduce: {again}")
            .expect("writing to a String does not fail");
    }
    for line in &missing {
        writeln!(
            text,
            "\nexpected this line, which the output does not have: {line}"
        )
        .expect("writing to a String does not fail");
    }
    if !outcome.succeeded {
        if failed.is_empty() {
            text.push_str("\nno failing test is named; reproduce with the whole command above\n");
        }
        writeln!(
            text,
            "\ncargo's errors:\n{}",
            cargo_errors(&output).join("\n")
        )
        .expect("writing to a String does not fail");
    }
    Some(text)
}

pub fn without_colour(text: &str) -> String {
    let mut plain = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\u{1b}' => match chars.peek().copied() {
                Some('[') => {
                    chars.next();
                    skip_control_sequence(&mut chars);
                }
                Some(']' | 'P' | 'X' | '^' | '_') => {
                    chars.next();
                    skip_control_string(&mut chars);
                }
                Some(' '..='/') => skip_escape_with_intermediates(&mut chars),
                Some('0'..='~') => {
                    chars.next();
                }
                _ => {}
            },
            '\u{9b}' => skip_control_sequence(&mut chars),
            '\u{90}' | '\u{98}' | '\u{9d}' | '\u{9e}' | '\u{9f}' => skip_control_string(&mut chars),
            _ => plain.push(c),
        }
    }
    plain
}

fn skip_control_sequence(chars: &mut Peekable<Chars>) {
    while let Some(&c) = chars.peek() {
        match c {
            ' '..='?' => {
                chars.next();
            }
            '@'..='~' => {
                chars.next();
                return;
            }
            _ => return,
        }
    }
}

fn skip_control_string(chars: &mut Peekable<Chars>) {
    while let Some(&c) = chars.peek() {
        match c {
            '\n' => return,
            '\u{7}' | '\u{9c}' => {
                chars.next();
                return;
            }
            '\u{1b}' => {
                let mut lookahead = chars.clone();
                lookahead.next();
                if lookahead.peek() == Some(&'\\') {
                    chars.next();
                    chars.next();
                }
                return;
            }
            _ => {
                chars.next();
            }
        }
    }
}

fn skip_escape_with_intermediates(chars: &mut Peekable<Chars>) {
    while let Some(&c) = chars.peek() {
        match c {
            ' '..='/' => {
                chars.next();
            }
            '0'..='~' => {
                chars.next();
                return;
            }
            _ => return,
        }
    }
}

pub fn cargo_errors(output: &str) -> Vec<&str> {
    let mut errors = Vec::new();
    let mut listing = false;
    for line in output.lines() {
        if line.starts_with("error") {
            errors.push(line);
            listing = line.ends_with("failed:");
        } else if listing && line.starts_with(char::is_whitespace) {
            errors.push(line);
        } else {
            listing = false;
        }
    }
    errors
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(text: &str) -> Vec<String> {
        text.split(' ').map(str::to_owned).collect()
    }

    fn env() -> Vec<(String, String)> {
        recorded([
            ("PATH".to_owned(), "/bin".to_owned()),
            ("PROPTEST_RNG_SEED".to_owned(), "42".to_owned()),
            ("ANTHOLOGY_SEED".to_owned(), "42".to_owned()),
            ("ANTHOLOGY_SCALE".to_owned(), "20".to_owned()),
            (
                "CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS".to_owned(),
                "true".to_owned(),
            ),
            ("GITHUB_SHA".to_owned(), "abc".to_owned()),
        ])
    }

    #[test]
    fn a_plan_has_a_name_expected_lines_and_a_cargo_command() {
        let args = words("vault --expect a --expect b -- test -p x -- --include-ignored");
        assert_eq!(
            plan(&args),
            Ok(Plan {
                name: "vault".to_owned(),
                expected: words("a b"),
                cargo: words("test -p x -- --include-ignored"),
            })
        );
        assert_eq!(
            plan(&words("parse -- test")).map(|p| p.expected),
            Ok(Vec::new())
        );
        for wrong in [
            "",
            "parse",
            "parse --",
            "-- test",
            "--expect a -- test",
            "../up -- test",
            "parse --expect",
            "parse --expect a",
            "parse test",
        ] {
            let args: Vec<String> = wrong.split_whitespace().map(str::to_owned).collect();
            assert_eq!(plan(&args), Err(USAGE.to_owned()), "{wrong}");
        }
    }

    #[test]
    fn only_the_variables_that_shape_the_run_are_recorded_in_order() {
        let env = env();
        let names: Vec<&str> = env.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            names,
            [
                "ANTHOLOGY_SCALE",
                "ANTHOLOGY_SEED",
                "CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS",
                "PROPTEST_RNG_SEED"
            ]
        );
    }

    #[test]
    fn failed_tests_are_read_from_the_test_harness_lines() {
        let output = "running 3 tests\n\
                      test a::passes ... ok\n\
                      test a::fails ... FAILED\n\
                      test ignored_one ... ignored\n\
                      test deep::b_test ... FAILED\n\
                      test result: FAILED. 1 passed; 2 failed\n\
                      ---- a::fails stdout ----\n";
        assert_eq!(failed_tests(output), ["a::fails", "deep::b_test"]);
        assert_eq!(failed_tests("test result: FAILED. 0 passed"), [""; 0]);
    }

    #[test]
    fn an_expected_line_must_appear_whole() {
        let expected = words("large");
        let lines = vec!["large exhaustive: 2349710 questions compared".to_owned()];
        let output = "small exhaustive: 323584 questions compared\n\
                      large exhaustive: 2349710 questions compared\n";
        assert_eq!(missing_lines(output, &lines), [""; 0]);
        assert_eq!(missing_lines(output, &expected), ["large"]);
        let other = output.replace("2349710", "2349709");
        assert_eq!(missing_lines(&other, &lines), [lines[0].as_str()]);
        let prefixed = output.replace("large", "not large");
        assert_eq!(missing_lines(&prefixed, &lines), [lines[0].as_str()]);
    }

    #[test]
    fn words_are_quoted_only_when_the_shell_would_change_them() {
        assert_eq!(shell_word("anthology-parse"), "anthology-parse");
        assert_eq!(shell_word("lean_diff::x"), "lean_diff::x");
        assert_eq!(shell_word(""), "''");
        assert_eq!(shell_word("a b"), "'a b'");
        assert_eq!(shell_word("it's"), r"'it'\''s'");
        assert_eq!(shell_word("$HOME"), "'$HOME'");
    }

    #[test]
    fn a_failure_is_reproduced_by_its_package_and_exact_name_with_the_same_knobs() {
        let cargo = words("test --release --locked -p anthology-parse -- --include-ignored");
        assert_eq!(
            reproduction(&env(), &cargo, "lean_diff::lean_model_matches_rust"),
            "ANTHOLOGY_SCALE=20 ANTHOLOGY_SEED=42 CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true \
             PROPTEST_RNG_SEED=42 cargo test --release --locked -p anthology-parse -- \
             --include-ignored --exact lean_diff::lean_model_matches_rust"
        );
    }

    #[test]
    fn a_clean_run_has_no_report_and_every_failure_kind_has_one() {
        let plan = Plan {
            name: "links".to_owned(),
            expected: vec!["large exhaustive: 1 questions compared".to_owned()],
            cargo: words("test -p anthology-vault --test links -- --ignored --show-output"),
        };
        let header = header("links", "abc", "rustc 1.0.0", &env(), &plan.cargo);
        assert!(header.starts_with(
            "long run: links\ncommit: abc\ntoolchain: rustc 1.0.0\nANTHOLOGY_SCALE=20\n"
        ));
        assert!(header.ends_with("--ignored --show-output\n"), "{header}");
        let clean = "test x ... ok\nlarge exhaustive: 1 questions compared\n";
        let outcome = |succeeded, output| Outcome {
            succeeded,
            status: "exit status: 0".to_owned(),
            output,
        };
        assert_eq!(report(&header, &env(), &plan, &outcome(true, clean)), None);

        let failed = "test x ... FAILED\nlarge exhaustive: 1 questions compared\n";
        let text = report(&header, &env(), &plan, &outcome(false, failed)).expect("a report");
        assert!(text.starts_with(&header));
        assert!(text.contains("\nfailed: x\nreproduce: "), "{text}");
        assert!(
            text.contains("--test links -- --include-ignored --exact x\n"),
            "{text}"
        );

        let short = "test x ... ok\nlarge exhaustive: 0 questions compared\n";
        let text = report(&header, &env(), &plan, &outcome(true, short)).expect("a report");
        assert!(text.contains("the output does not have: large exhaustive: 1 questions"));

        let crashed = "error: test failed, to rerun pass `-p anthology-vault --test links`\n";
        let text = report(&header, &env(), &plan, &outcome(false, crashed)).expect("a report");
        assert!(text.contains("no failing test is named"), "{text}");
        assert!(text.ends_with("--test links`\n"), "{text}");
    }

    #[test]
    fn a_run_that_goes_on_after_a_failure_reports_every_failed_binary() {
        let plan = Plan {
            name: "vault".to_owned(),
            expected: Vec::new(),
            cargo: words("test --no-fail-fast -p anthology-vault -- --include-ignored"),
        };
        let header = header("vault", "abc", "rustc 1.0.0", &env(), &plan.cargo);
        let output = "\
            test a::one ... FAILED\n\
            error: test failed, to rerun pass `-p anthology-vault --test a`\n\
            test b::two ... ok\n\
            error: test failed, to rerun pass `-p anthology-vault --test crashes`\n\
            test c::three ... FAILED\n\
            error: test failed, to rerun pass `-p anthology-vault --test c`\n\
            error: 3 targets failed:\n    \
                `-p anthology-vault --test a`\n    \
                `-p anthology-vault --test crashes`\n    \
                `-p anthology-vault --test c`\n\
            ";
        let text = report(
            &header,
            &env(),
            &plan,
            &Outcome {
                succeeded: false,
                status: "exit status: 101".to_owned(),
                output,
            },
        )
        .expect("a report");
        assert!(text.contains("\nfailed: a::one\nreproduce: "), "{text}");
        assert!(text.contains("\nfailed: c::three\nreproduce: "), "{text}");
        assert!(
            text.contains(
                "test --no-fail-fast -p anthology-vault -- --include-ignored --exact c::three\n"
            ),
            "{text}"
        );
        assert!(!text.contains("no failing test is named"), "{text}");
        assert!(
            text.ends_with(
                "\ncargo's errors:\n\
                 error: test failed, to rerun pass `-p anthology-vault --test a`\n\
                 error: test failed, to rerun pass `-p anthology-vault --test crashes`\n\
                 error: test failed, to rerun pass `-p anthology-vault --test c`\n\
                 error: 3 targets failed:\n    \
                 `-p anthology-vault --test a`\n    \
                 `-p anthology-vault --test crashes`\n    \
                 `-p anthology-vault --test c`\n"
            ),
            "{text}"
        );
    }

    #[test]
    fn colour_codes_are_taken_out_before_the_output_is_read() {
        assert_eq!(
            without_colour("\u{1b}[1m\u{1b}[91merror\u{1b}[0m: x\u{1b}[38;5;9m!\u{1b}[m"),
            "error: x!"
        );
        assert_eq!(
            without_colour("a \u{1b}]8;;https://x\u{7}link\u{1b}]8;;\u{1b}\\ b"),
            "a link b"
        );
        assert_eq!(without_colour("plain\ttext\n"), "plain\ttext\n");
    }

    #[test]
    fn every_kind_of_escape_is_taken_out_and_no_text_with_it() {
        let cases = [
            ("CSI colour", "a\u{1b}[1;31mb\u{1b}[0mc", "abc"),
            ("CSI 256 colours", "a\u{1b}[38;5;9mb", "ab"),
            ("CSI private parameter", "a\u{1b}[?25lb", "ab"),
            ("CSI with an intermediate byte", "a\u{1b}[2 qb", "ab"),
            ("CSI without parameters", "a\u{1b}[mb", "ab"),
            ("single-byte CSI", "a\u{9b}31mb\u{9b}0mc", "abc"),
            ("OSC ended by BEL", "a\u{1b}]0;title\u{7}b", "ab"),
            ("OSC ended by ST", "a\u{1b}]8;;https://x\u{1b}\\b", "ab"),
            ("OSC ended by C1 ST", "a\u{1b}]0;t\u{9c}b", "ab"),
            (
                "OSC interrupted by CSI",
                "a\u{1b}]0;title\u{1b}[31mb\u{1b}[0mc",
                "abc",
            ),
            ("OSC interrupted by ESC at end", "a\u{1b}]0;t\u{1b}", "a"),
            (
                "OSC interrupted by ESC newline",
                "a\u{1b}]0;t\u{1b}\nb",
                "a\nb",
            ),
            ("C1 DCS ended by ST", "a\u{90}q#0\u{9c}b", "ab"),
            ("C1 SOS ended by ST", "a\u{98}msg\u{9c}b", "ab"),
            ("C1 OSC ended by BEL", "a\u{9d}0;title\u{7}b", "ab"),
            ("C1 PM ended by ST", "a\u{9e}priv\u{9c}b", "ab"),
            ("C1 APC ended by ST", "a\u{9f}app\u{9c}b", "ab"),
            ("DCS ended by ST", "a\u{1b}Pq#0\u{1b}\\b", "ab"),
            ("ESC ( B, libtest's reset", "a\u{1b}(Bb", "ab"),
            ("ESC with two intermediates", "a\u{1b}$(Cb", "ab"),
            ("two-byte ESC 7", "a\u{1b}7b", "ab"),
            ("two-byte ESC c", "a\u{1b}cb", "ab"),
            ("ESC then a newline", "a\u{1b}\nb", "a\nb"),
            ("CSI cut by a newline", "a\u{1b}[\nb", "a\nb"),
            ("CSI parameters cut by a newline", "a\u{1b}[12;\nb", "a\nb"),
            ("single-byte CSI cut by a newline", "a\u{9b}\nb", "a\nb"),
            ("OSC cut by a newline", "a\u{1b}]0;title\nb\nc", "a\nb\nc"),
            ("ESC ( cut by a newline", "a\u{1b}(\nb", "a\nb"),
            ("ESC at the end", "a\u{1b}", "a"),
            ("CSI at the end", "a\u{1b}[12", "a"),
            ("OSC at the end", "a\u{1b}]0;t", "a"),
            ("no escape", "plain\ttext\n", "plain\ttext\n"),
        ];
        for (name, coloured, plain) in cases {
            assert_eq!(without_colour(coloured), plain, "{name}");
        }
    }

    #[test]
    fn libtests_coloured_failed_line_is_read() {
        let output = "test a::one ... \u{1b}[31mFAILED\u{1b}(B\u{1b}[m\n\
                      test a::two ... \u{1b}[32mok\u{1b}(B\u{1b}[m\n";
        assert_eq!(failed_tests(&without_colour(output)), ["a::one"]);
        let plan = Plan {
            name: "parse".to_owned(),
            expected: Vec::new(),
            cargo: words("test -p anthology-parse -- --include-ignored"),
        };
        let header = header("parse", "abc", "rustc 1.0.0", &env(), &plan.cargo);
        let text = report(
            &header,
            &env(),
            &plan,
            &Outcome {
                succeeded: false,
                status: "exit status: 101".to_owned(),
                output,
            },
        )
        .expect("a report");
        assert!(text.contains("\nfailed: a::one\nreproduce: "), "{text}");
        assert!(!text.contains("no failing test is named"), "{text}");
    }

    #[test]
    fn coloured_cargo_output_still_reports_every_failed_binary() {
        let plan = Plan {
            name: "vault".to_owned(),
            expected: vec!["large exhaustive: 1 questions compared".to_owned()],
            cargo: words("test --no-fail-fast -p anthology-vault -- --include-ignored"),
        };
        let header = header("vault", "abc", "rustc 1.0.0", &env(), &plan.cargo);
        let red = "\u{1b}[1m\u{1b}[91merror\u{1b}[0m";
        let output = format!(
            "test a::one ... \u{1b}[31mFAILED\u{1b}[0m\n\
             {red}: test failed, to rerun pass `-p anthology-vault --test a`\n\
             large exhaustive: 1 questions \u{1b}[1mcompared\u{1b}[0m\n\
             {red}: test failed, to rerun pass `-p anthology-vault --test crashes`\n\
             {red}: 2 targets failed:\n    \
             `-p anthology-vault --test a`\n    \
             \u{1b}[1m`-p anthology-vault --test crashes`\u{1b}[0m\n"
        );
        let text = report(
            &header,
            &env(),
            &plan,
            &Outcome {
                succeeded: false,
                status: "exit status: 101".to_owned(),
                output: &output,
            },
        )
        .expect("a report");
        assert!(text.contains("\nfailed: a::one\nreproduce: "), "{text}");
        assert!(!text.contains("the output does not have"), "{text}");
        assert!(!text.contains('\u{1b}'), "{text}");
        assert!(
            text.ends_with(
                "\ncargo's errors:\n\
                 error: test failed, to rerun pass `-p anthology-vault --test a`\n\
                 error: test failed, to rerun pass `-p anthology-vault --test crashes`\n\
                 error: 2 targets failed:\n    \
                 `-p anthology-vault --test a`\n    \
                 `-p anthology-vault --test crashes`\n"
            ),
            "{text}"
        );
    }

    #[test]
    fn cargo_errors_keeps_indented_lines_only_under_a_failed_list() {
        assert_eq!(
            cargo_errors(
                "    indented before\n\
                 error: single line\n    \
                 indented after non-listing\n\
                 error: 1 target failed:\n    \
                 `-p x`\n\
                 plain\n    \
                 indented after plain\n"
            ),
            vec![
                "error: single line",
                "error: 1 target failed:",
                "    `-p x`",
            ]
        );
    }
}
