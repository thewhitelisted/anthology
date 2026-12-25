use std::env::VarError;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::cases::{Rng, Size, exhaustive, random};
use super::properties::assert_answers_are_the_recorded_ones;
use super::session::Session;

const EXHAUSTIVE_BRANCHES: &[&str] = &[
    "backlinks: found",
    "backlinks: none",
    "dest: ./ guard written",
    "dest: canonical, rewritten",
    "dest: canonical, still right",
    "dest: dangling or lost, note not moved",
    "dest: dangling, moved note, kept",
    "dest: dangling, moved note, rewritten",
    "dest: file lost, moved note, kept",
    "dest: file lost, moved note, rewritten",
    "dest: fragment carried over",
    "dest: fragment gained an escape",
    "dest: invalid byte encoded",
    "dest: invalid bytes, beside a file named with U+FFFD",
    "dest: not a file",
    "dest: other form, no longer reaches its file",
    "dest: other form, still reaches its file",
    "dest: outside the vault, kept",
    "dest: outside the vault, rewritten",
    "folder: folders inside",
    "folder: no folders inside",
    "locate: in the vault",
    "locate: name not UTF-8",
    "locate: not a file",
    "locate: outside the vault",
    "paths: moves back",
    "paths: not followed",
    "record: dangling link came to reach a file",
    "record: link came to reach another file",
    "resolve: exact spelling",
    "resolve: invalid bytes, beside a file named with U+FFFD",
    "resolve: nothing",
    "resolve: other spelling",
    "resolve: smallest of several",
    "undo: broken beyond the record",
    "undo: done",
    "undo: note reported as broken",
    "undo: refused",
    "undo: skipped, content changed",
    "undo: skipped, missing",
    "undo: skipped, online-only",
    "undo: text restored",
    "undo: the record explains the loss",
    "undo: unseen file carried back",
    "vault: note hidden by the rename",
    "vault: note revealed by the rename",
    "vault: several notes edited",
    "write: ./ guard",
    "write: climbs",
    "write: invalid byte encoded",
    "write: outside the vault",
    "write: percent-encoded",
];

const RANDOM_BRANCHES: &[&str] = &[
    "backlinks: found",
    "note: invalid bytes, beside a file named with U+FFFD",
    "note: no edit needed",
    "note: not indexed",
    "note: not visible after",
    "note: not visible before",
    "note: rewritten",
    "note: rewritten, with an invalid byte",
    "note: skipped, content changed",
    "note: skipped, links would change",
    "note: skipped, online-only",
    "note: the parser would read other links",
    "record: dangling link came to reach a file",
    "record: link came to reach another file",
    "scan: spans from the real parser",
    "scan: spans that do not fit the text",
    "since: downloaded",
    "since: evicted",
    "since: file created",
    "undo: broken beyond the record",
    "undo: done",
    "undo: hidden file revealed",
    "undo: refused",
    "undo: skipped, content changed",
    "undo: skipped, missing",
    "undo: skipped, online-only",
    "undo: text restored",
    "undo: the record explains the loss",
    "undo: unseen file carried back",
    "vault: note hidden by the rename",
    "vault: note revealed by the rename",
    "vault: several notes edited",
];

fn model_binary() -> PathBuf {
    let lean_dir = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"))
        .join("../../lean");
    lake_build::lake_build(&lean_dir, &["anthology-links-model"]).expect("lake builds the models");
    lean_dir.join(".lake/build/bin/anthology-links-model")
}

fn run_model(binary: &Path, lines: &[(String, String)]) -> (Vec<String>, String) {
    let mut child = Command::new(binary)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("model binary starts");
    let mut stdin = BufWriter::new(child.stdin.take().expect("piped stdin"));
    let stdout = BufReader::new(child.stdout.take().expect("piped stdout"));
    let mut stderr = child.stderr.take().expect("piped stderr");
    let answers = std::thread::scope(|scope| {
        let complaints = scope.spawn(move || {
            let mut text = String::new();
            stderr
                .read_to_string(&mut text)
                .expect("the model complains in UTF-8");
            text
        });
        scope.spawn(move || {
            for (input, _) in lines {
                writeln!(stdin, "{input}").expect("the model reads every case");
            }
            stdin.flush().expect("the model reads every case");
        });
        let outputs = stdout
            .lines()
            .map(|line| line.expect("the model writes UTF-8"))
            .collect();
        (outputs, complaints.join().expect("stderr is read"))
    });
    assert!(child.wait().expect("the model exits").success());
    answers
}

fn compare(binary: &Path, name: &str, session: &Session) -> Vec<String> {
    let (outputs, complaints) = run_model(binary, &session.lines);
    assert_eq!(outputs.len(), session.lines.len());
    let questions = session.lines.iter().filter(|(_, rust)| rust != "ok");
    println!("{name}: {} questions compared", questions.count());
    let wrong: Vec<usize> = (0..outputs.len())
        .filter(|&at| outputs[at] != session.lines[at].1)
        .collect();
    let shown: Vec<String> = wrong
        .iter()
        .take(5)
        .map(|&at| {
            let change = session.lines[..at]
                .iter()
                .rfind(|(input, _)| input.starts_with("change "));
            let (input, rust) = &session.lines[at];
            format!(
                "{change:?}\n{input}\n  rust: {rust}\n  lean: {}",
                outputs[at]
            )
        })
        .collect();
    assert!(
        wrong.is_empty(),
        "{name}: {} answers differ\n{}",
        wrong.len(),
        shown.join("\n")
    );
    let first = complaints.lines().next();
    assert_eq!(first, None, "{name}: the model was not given all it needs");
    outputs
}

fn size_to_compare() -> Size {
    test_knobs::check();
    match std::env::var("ANTHOLOGY_LINKS_SIZE").as_deref() {
        Err(VarError::NotPresent) | Ok("large") => Size::Large,
        Ok("small") => Size::Small,
        other => panic!("ANTHOLOGY_LINKS_SIZE is small or large, not {other:?}"),
    }
}

fn case_count(var: Result<String, VarError>, unset: usize) -> usize {
    match var {
        Err(VarError::NotPresent) => unset,
        Ok(v) => test_knobs::some_cases(
            "ANTHOLOGY_LINKS_CASES",
            v.parse()
                .unwrap_or_else(|e| panic!("ANTHOLOGY_LINKS_CASES={v:?} is not a case count: {e}")),
        ),
        Err(e) => panic!("ANTHOLOGY_LINKS_CASES is not a case count: {e}"),
    }
}

#[test]
fn the_case_count_is_anthology_links_cases_or_20000_when_unset() {
    assert_eq!(case_count(Err(VarError::NotPresent), 20_000), 20_000);
    assert_eq!(case_count(Ok("300000".to_owned()), 20_000), 300_000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_LINKS_CASES=\"300k\" is not a case count")]
fn a_mistyped_case_count_fails_loudly() {
    case_count(Ok("300k".to_owned()), 20_000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_LINKS_CASES=0 would run no cases; it is 1 or more")]
fn a_case_count_of_zero_fails_loudly() {
    case_count(Ok("0".to_owned()), 20_000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_LINKS_CASES=\"\" is not a case count")]
fn an_empty_case_count_fails_loudly() {
    case_count(Ok(String::new()), 20_000);
}

#[test]
#[should_panic(expected = "ANTHOLOGY_LINKS_CASES is not a case count")]
fn a_non_unicode_case_count_fails_loudly() {
    case_count(Err(VarError::NotUnicode("x".into())), 20_000);
}

fn assert_reached(session: &Session, branches: &[&str]) {
    println!("{:#?}", session.counts);
    for branch in branches {
        let reached = session.counts.get(branch).copied().unwrap_or_default();
        assert!(reached >= 20, "only {reached} cases reach {branch:?}");
    }
}

#[test]
#[ignore = "needs the Lean toolchain; run with --ignored"]
fn lean_links_model_matches_rust() {
    let size = size_to_compare();
    let worlds = case_count(
        std::env::var("ANTHOLOGY_LINKS_CASES"),
        test_knobs::scaled(20_000),
    );
    let binary = model_binary();
    let mut small = Session::new();
    exhaustive(&mut small, Size::Small);
    let answers = compare(&binary, "small exhaustive", &small);
    let answers: Vec<(&str, &str)> = small
        .lines
        .iter()
        .zip(&answers)
        .map(|((input, _), answer)| (input.as_str(), answer.as_str()))
        .collect();
    assert_answers_are_the_recorded_ones(&answers);

    assert_reached(&small, EXHAUSTIVE_BRANCHES);

    if size == Size::Large {
        let mut large = Session::new();
        exhaustive(&mut large, Size::Large);
        compare(&binary, "large exhaustive", &large);
        assert_reached(&large, EXHAUSTIVE_BRANCHES);
    }

    let mut random_session = Session::new();
    let mut rng = Rng(test_knobs::generator_seed(0x5eed_0f0a_7c4e_6001));
    for _ in 0..worlds {
        random(&mut random_session, &mut rng);
    }
    compare(&binary, "random", &random_session);
    assert_reached(&random_session, RANDOM_BRANCHES);
}
