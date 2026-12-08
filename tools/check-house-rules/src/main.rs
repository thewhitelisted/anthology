use std::env;
use std::process::{Command, ExitCode, Stdio};

use check_house_rules::lean_suites::{COMPARISONS, comparisons_not_passed};

fn main() -> ExitCode {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .args(["test", "--release", "--workspace", "--locked", "--"])
        .args(["--ignored", "--exact"])
        .args(COMPARISONS.iter().map(|(_, test)| test))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .env("STRATA_CHECK_DEPTH", "3")
        .env_remove("LAKE")
        .stderr(Stdio::inherit())
        .output()
        .expect("cargo started this program, so it can be started again");
    let report = String::from_utf8_lossy(&output.stdout);
    println!("{report}");
    let missing = comparisons_not_passed(COMPARISONS, &report);
    for test in &missing {
        eprintln!("{test} did not pass exactly once: see COMPARISONS in lean_suites.rs");
    }
    if output.status.success() && missing.is_empty() {
        println!("{} Lean comparisons passed", COMPARISONS.len());
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
