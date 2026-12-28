use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;

fn run_cli(vault: &Path, cache: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anthology"))
        .env("ANTHOLOGY_CACHE_DIR", cache)
        .args(args)
        .arg("--vault")
        .arg(vault)
        .output()
        .expect("anthology binary should execute")
}

#[test]
fn index_builds_sqlite_database_outside_vault_and_reports_counts() {
    let vault = tempfile::tempdir().unwrap();
    let cache = tempfile::tempdir().unwrap();
    fs::create_dir_all(vault.path().join("notes")).unwrap();
    fs::create_dir_all(vault.path().join(".hidden")).unwrap();
    fs::write(
        vault.path().join("index.md"),
        "# Home\n\nSee [target](<notes/target.md>) and [missing](<nowhere.md>).\n\n- [ ] First task\n",
    )
    .unwrap();
    fs::write(
        vault.path().join("notes/target.md"),
        "# Target\n\n- [ ] Second task @due(2026-12-15)\n- [x] Done task\n",
    )
    .unwrap();
    fs::write(
        vault.path().join(".hidden/secret.md"),
        "- [ ] Hidden task should not be indexed\n",
    )
    .unwrap();

    let out = run_cli(vault.path(), cache.path(), &["index"]);
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(stdout.trim(), "Indexed 2 notes, 3 tasks, 2 links");

    let json_out = run_cli(vault.path(), cache.path(), &["index", "--json"]);
    assert!(
        json_out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&json_out.stderr)
    );
    let value: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    assert_eq!(value["notes"], 2);
    assert_eq!(value["tasks"], 3);
    assert_eq!(value["links"], 2);
    assert_eq!(value["resolved_links"], 1);
    let db_path = value["db"].as_str().unwrap();
    assert!(Path::new(db_path).exists());
    assert!(
        !Path::new(db_path).starts_with(vault.path()),
        "SQLite index must live outside the vault"
    );
}

#[test]
fn agenda_prints_all_four_sections_with_scheduled_days_ago_and_json() {
    let vault = tempfile::tempdir().unwrap();
    let cache = tempfile::tempdir().unwrap();
    fs::write(
        vault.path().join("tasks.md"),
        "\
# Tasks

- [ ] Overdue report @due(2026-12-08) !high
- [ ] Rolled forward item @sched(2026-12-08)
- [ ] Due today item @due(2026-12-10) !med
- [ ] Future sprint @sched(2026-12-14)
- [ ] Unscheduled inbox idea
- [x] Already finished @due(2026-12-01)
",
    )
    .unwrap();

    let out = run_cli(
        vault.path(),
        cache.path(),
        &["agenda", "--today", "2026-12-10"],
    );
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Overdue\n"), "{stdout}");
    assert!(stdout.contains("Overdue report"), "{stdout}");
    assert!(stdout.contains("Today\n"), "{stdout}");
    assert!(stdout.contains("Scheduled 2d ago"), "{stdout}");
    assert!(stdout.contains("Due today item"), "{stdout}");
    assert!(stdout.contains("Upcoming\n"), "{stdout}");
    assert!(stdout.contains("2026-12-14"), "{stdout}");
    assert!(stdout.contains("Future sprint"), "{stdout}");
    assert!(stdout.contains("Inbox\n"), "{stdout}");
    assert!(stdout.contains("Unscheduled inbox idea"), "{stdout}");
    assert!(!stdout.contains("Already finished"), "{stdout}");

    let json_out = run_cli(
        vault.path(),
        cache.path(),
        &["agenda", "--today", "2026-12-10", "--json"],
    );
    assert!(json_out.status.success());
    let value: Value = serde_json::from_slice(&json_out.stdout).unwrap();
    assert_eq!(value["today"], "2026-12-10");
    assert_eq!(value["overdue"].as_array().unwrap().len(), 1);
    assert_eq!(value["today_tasks"].as_array().unwrap().len(), 2);
    assert_eq!(value["today_tasks"][0]["text"], "Due today item");
    assert_eq!(value["today_tasks"][1]["text"], "Rolled forward item");
    assert_eq!(value["today_tasks"][1]["scheduled_days_ago"], 2);
    assert_eq!(value["upcoming"].as_array().unwrap().len(), 1);
    assert_eq!(value["upcoming"][0]["date"], "2026-12-14");
    assert_eq!(value["inbox"].as_array().unwrap().len(), 1);
}

#[test]
fn backlinks_lists_inbound_notes_and_errors_on_missing_file() {
    let vault = tempfile::tempdir().unwrap();
    let cache = tempfile::tempdir().unwrap();
    fs::create_dir_all(vault.path().join("notes")).unwrap();
    fs::create_dir_all(vault.path().join("sub")).unwrap();
    fs::write(vault.path().join("notes/target.md"), "# Target\n").unwrap();
    fs::write(
        vault.path().join("a.md"),
        "Link to [target](<notes/target.md>).\n",
    )
    .unwrap();
    fs::write(
        vault.path().join("sub/b.md"),
        "Relative [target](<../notes/target.md>).\n",
    )
    .unwrap();
    fs::write(vault.path().join("unrelated.md"), "No links here.\n").unwrap();

    let out = run_cli(
        vault.path(),
        cache.path(),
        &["backlinks", "notes/target.md"],
    );
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let lines: Vec<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
    assert_eq!(lines, vec!["a.md", "sub/b.md"]);

    let missing = run_cli(vault.path(), cache.path(), &["backlinks", "notes/nope.md"]);
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("file not found"),
        "stderr: {}",
        String::from_utf8_lossy(&missing.stderr)
    );
}

#[test]
fn mv_moves_file_exclusively_and_rewrites_inbound_and_outbound_links() {
    let vault = tempfile::tempdir().unwrap();
    let cache = tempfile::tempdir().unwrap();
    fs::create_dir_all(vault.path().join("notes")).unwrap();
    fs::create_dir_all(vault.path().join("archive")).unwrap();
    fs::write(
        vault.path().join("a.md"),
        "See [target](<notes/target.md>).\n",
    )
    .unwrap();
    fs::write(
        vault.path().join("notes/target.md"),
        "Back to [other](<../other.md>).\n",
    )
    .unwrap();
    fs::write(vault.path().join("other.md"), "# Other\n").unwrap();

    let out = run_cli(
        vault.path(),
        cache.path(),
        &["mv", "notes/target.md", "archive/renamed.md"],
    );
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "Updated 1 links in 1 files"
    );
    assert!(!vault.path().join("notes/target.md").exists());
    assert_eq!(
        fs::read_to_string(vault.path().join("a.md")).unwrap(),
        "See [target](<archive/renamed.md>).\n"
    );
    assert_eq!(
        fs::read_to_string(vault.path().join("archive/renamed.md")).unwrap(),
        "Back to [other](<../other.md>).\n"
    );

    let out_deep = run_cli(
        vault.path(),
        cache.path(),
        &["mv", "archive/renamed.md", "other-moved.md"],
    );
    assert!(
        out_deep.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_deep.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out_deep.stdout).trim(),
        "Updated 2 links in 2 files"
    );
    assert_eq!(
        fs::read_to_string(vault.path().join("a.md")).unwrap(),
        "See [target](<other-moved.md>).\n"
    );
    assert_eq!(
        fs::read_to_string(vault.path().join("other-moved.md")).unwrap(),
        "Back to [other](<other.md>).\n"
    );

    let collision = run_cli(
        vault.path(),
        cache.path(),
        &["mv", "other-moved.md", "other.md"],
    );
    assert!(!collision.status.success());
    assert!(vault.path().join("other-moved.md").exists());
    assert_eq!(
        fs::read_to_string(vault.path().join("other.md")).unwrap(),
        "# Other\n"
    );
}

#[test]
fn done_completes_plain_task_preserves_bom_and_crlf_and_advances_repeating_task() {
    let vault = tempfile::tempdir().unwrap();
    let cache = tempfile::tempdir().unwrap();
    let initial = concat!(
        "\u{feff}# Tasks\r\n",
        "- [ ] Plain task\r\n",
        "- [ ] Weekly review @sched(2026-12-01) @due(2026-12-03) @every(1w)\r\n",
        "- [ ] After task @after(3d)\r\n",
        "Not a task\r\n",
    );
    let path = vault.path().join("tasks.md");
    fs::write(&path, initial.as_bytes()).unwrap();

    let plain = run_cli(
        vault.path(),
        cache.path(),
        &["done", "tasks.md:2", "--today", "2026-12-10"],
    );
    assert!(
        plain.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&plain.stderr)
    );
    let after_plain = fs::read(&path).unwrap();
    assert!(after_plain.starts_with("\u{feff}".as_bytes()));
    let after_plain_str = String::from_utf8(after_plain).unwrap();
    assert!(after_plain_str.contains("- [x] Plain task\r\n"));
    assert!(
        !after_plain_str.replace("\r\n", "").contains('\n'),
        "CRLF must be preserved"
    );

    let repeat = run_cli(
        vault.path(),
        cache.path(),
        &["done", "tasks.md:3", "--today", "2026-12-10", "--json"],
    );
    assert!(
        repeat.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&repeat.stderr)
    );
    let repeat_json: Value = serde_json::from_slice(&repeat.stdout).unwrap();
    assert_eq!(repeat_json["repeated"], true);
    assert_eq!(repeat_json["next_sched"], "2026-12-15");
    assert_eq!(repeat_json["next_due"], "2026-12-17");

    let after = run_cli(
        vault.path(),
        cache.path(),
        &["done", "tasks.md:4", "--today", "2026-12-10"],
    );
    assert!(
        after.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&after.stderr)
    );

    let final_text = fs::read_to_string(&path).unwrap();
    assert!(
        final_text
            .contains("- [ ] Weekly review @sched(2026-12-15) @due(2026-12-17) @every(1w)\r\n"),
        "{final_text:?}"
    );
    assert!(
        final_text.contains("- [ ] After task @after(3d) @sched(2026-12-13)\r\n"),
        "{final_text:?}"
    );

    let non_task = run_cli(
        vault.path(),
        cache.path(),
        &["done", "tasks.md:5", "--today", "2026-12-10"],
    );
    assert!(!non_task.status.success());

    let already_done = run_cli(
        vault.path(),
        cache.path(),
        &["done", "tasks.md:2", "--today", "2026-12-10"],
    );
    assert!(!already_done.status.success());
}
