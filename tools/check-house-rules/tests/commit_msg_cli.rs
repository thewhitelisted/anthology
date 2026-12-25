use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_check-house-rules"))
        .env_remove("CARGO_MANIFEST_DIR")
        .args(args)
        .output()
        .expect("check-house-rules runs")
}

fn write_msg(name: &str, content: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    fs::create_dir_all(&dir).expect("temp dir exists");
    let path = dir.join(format!("commit_msg_{}_{name}.txt", std::process::id()));
    fs::write(&path, content).expect("temp commit msg written");
    path
}

#[test]
fn valid_commit_msg_with_comments_and_scissors_exits_zero() {
    let path = write_msg(
        "valid",
        "feat(check-house-rules): validate commit messages\n\nBody details.\n\
         # Please enter the commit message.\n\
         # ------------------------ >8 ------------------------\n\
         diff --git a/a.rs b/a.rs\n\
         +Co-Authored-By: Claude <noreply@anthropic.com>\n",
    );
    let output = run_cli(&["--commit-msg", path.to_str().expect("UTF-8 path")]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[test]
fn invalid_format_exits_nonzero_with_diagnostic() {
    let path = write_msg("invalid_format", "feat(app): Add uppercase summary.\n");
    let output = run_cli(&["--commit-msg", path.to_str().expect("UTF-8 path")]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("must start lowercase"), "{stderr}");
    assert!(stderr.contains("must not end with a period"), "{stderr}");
    assert!(stderr.contains("<type>(<scope>): <summary>"), "{stderr}");
    assert!(stderr.contains("allowed types:"), "{stderr}");
    assert!(stderr.contains("valid scopes:"), "{stderr}");
}

#[test]
fn attribution_line_exits_nonzero() {
    let path = write_msg(
        "attribution",
        "feat(app): add sidebar\n\nCo-Authored-By: Claude <noreply@anthropic.com>\n",
    );
    let output = run_cli(&["--commit-msg", path.to_str().expect("UTF-8 path")]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("attribution line"), "{stderr}");
}

#[test]
fn fixup_commit_exits_nonzero() {
    let path = write_msg("fixup", "fixup! feat(app): add sidebar\n");
    let output = run_cli(&["--commit-msg", path.to_str().expect("UTF-8 path")]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(stderr.contains("autosquash"), "{stderr}");
    assert!(stderr.contains("git rebase -i --autosquash"), "{stderr}");
}

#[test]
fn bad_cli_arguments_exit_nonzero_with_usage() {
    for args in [
        &["--commit-msg"][..],
        &["--unknown-flag"][..],
        &["--commit-msg", "a", "b"][..],
    ] {
        let output = run_cli(args);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{args:?}");
        assert!(stderr.contains("usage:"), "{args:?}: {stderr}");
    }
}
