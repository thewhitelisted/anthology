use check_house_rules::lean_suites::{comparison_command, comparisons_not_passed};
use check_house_rules::repository_root;

#[test]
fn only_the_comparisons_that_failed_or_did_not_run_are_reported() {
    let fixture = "tools/check-house-rules/tests/fixtures/comparisons";
    let comparisons = [
        ("a", "fails"),
        ("b", "passes_beside_a_failure"),
        ("c", "passes_after_a_failure"),
        ("d", "does_not_exist"),
    ];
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
