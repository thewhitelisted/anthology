use std::ffi::OsStr;
use std::process::{ExitCode, Stdio};

use check_house_rules::lean_suites::{COMPARISONS, comparison_command, comparisons_not_passed};
use check_house_rules::{repository_root, workflow};
use lake_build::lake_build_with;

fn main() -> ExitCode {
    match check() {
        Ok(()) => {
            println!("{} Lean comparisons passed", COMPARISONS.len());
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn check() -> Result<(), String> {
    let root = repository_root();
    let ci = std::fs::read_to_string(root.join(workflow::PATH))
        .map_err(|error| format!("{}: {error}", workflow::PATH))?;
    let unchecked = workflow::violations(&ci);
    if !unchecked.is_empty() {
        return Err(unchecked.join("\n"));
    }
    lake_build_with(OsStr::new("lake"), &root.join("lean"), &[]).map_err(|error| {
        format!("the Lean models were not built, so nothing was compared: {error}")
    })?;
    let output = comparison_command(&root, COMPARISONS)
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| format!("cargo did not start: {error}"))?;
    let report = String::from_utf8_lossy(&output.stdout);
    println!("{report}");
    let missing = comparisons_not_passed(COMPARISONS, &report);
    if !missing.is_empty() {
        return Err(format!(
            "these tests did not pass exactly once, see COMPARISONS in lean_suites.rs:\n{}",
            missing.join("\n")
        ));
    }
    if !output.status.success() {
        return Err("every Lean comparison passed, but cargo test failed".to_owned());
    }
    Ok(())
}
