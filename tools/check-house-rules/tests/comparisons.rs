use check_house_rules::lean_suites::{Comparison, comparison_command, comparisons_not_passed};
use check_house_rules::repository_root;

#[test]
fn only_the_comparisons_that_failed_or_did_not_run_are_reported() {
    let fixture = "tools/check-house-rules/tests/fixtures/comparisons";
    let comparisons = [
        ("first-fails", "fails"),
        ("first-fails", "passes_beside_a_failure"),
        ("second-passes", "passes_after_a_failure"),
        ("second-passes", "does_not_exist"),
    ]
    .map(|(package, test)| Comparison {
        package,
        program: "unused",
        test,
    });
    let output = comparison_command(&repository_root().join(fixture), &comparisons, "small")
        .env("CARGO_TARGET_DIR", env!("CARGO_TARGET_TMPDIR"))
        .output()
        .expect("cargo runs");
    assert!(!output.status.success());
    assert_eq!(
        comparisons_not_passed(&comparisons, &String::from_utf8_lossy(&output.stdout)),
        ["fails", "does_not_exist"],
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn an_unknown_knob_stops_the_comparisons_before_they_start() {
    for name in ["ANTHOLOGY_", "ANTHOLOGY_LINK_CASES", "OTHER_LINKS_SIZE"] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_check-house-rules"))
            .env(name, "large")
            .output()
            .expect("check-house-rules runs");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{name}: {stderr}");
        assert!(stderr.starts_with("unknown test knobs are set"), "{stderr}");
        assert!(stderr.contains(&format!("\n{name}: ")), "{stderr}");
        assert!(output.stdout.is_empty(), "{name}");
    }
}
