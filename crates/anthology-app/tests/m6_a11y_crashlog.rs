use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

use anthology_app::a11y::{
    LABEL_AGENDA_CHECKBOX, LABEL_AGENDA_REPEAT, LABEL_CLOSE_DIRTY_TAB, LABEL_CLOSE_TAB,
    LABEL_CLOSE_VERSIONS_PANEL, LABEL_DISMISS_NOTICE, LABEL_HIDE_SIDEBAR, LABEL_READ_ONLY_NON_UTF8,
    LABEL_REMOVE_MISSING_VAULT, LABEL_SHOW_SIDEBAR, LABEL_TAB_DOWNLOADING, LABEL_TOGGLE_AGENDA,
    LABEL_TOGGLE_BACKLINKS, LABEL_TOGGLE_VERSIONS, agenda_ignored_token_label,
    agenda_section_flagged_label, modal_animation_duration, parse_reduced_motion_value,
    resolve_reduced_motion,
};
use anthology_app::caret_blink::CaretBlink;
use anthology_app::crash_log::{
    CrashReport, DEFAULT_MAX_CRASH_LOGS, crash_log_dir_for_home, is_crash_log_filename,
    prune_crash_logs, write_crash_log,
};
use anthology_app::{EditorState, OpenCommandPalette, WorkspaceView, bind_workspace_keys};
use gpui::TestAppContext;
use tempfile::tempdir;

fn sample_report(timestamp_utc: &str, pid: u32, payload: &str) -> CrashReport {
    CrashReport {
        app_name: "anthology-app".to_owned(),
        app_version: "0.1.0".to_owned(),
        timestamp_utc: timestamp_utc.to_owned(),
        os: "macos".to_owned(),
        arch: "aarch64".to_owned(),
        pid,
        thread_name: "main".to_owned(),
        payload: payload.to_owned(),
        location: "crates/anthology-app/src/main.rs:42:9".to_owned(),
        backtrace: "   0: anthology_app::main\n   1: std::rt::lang_start".to_owned(),
    }
}

#[test]
fn crash_log_dir_targets_macos_library_logs_anthology() {
    let dir = crash_log_dir_for_home(Path::new("/Users/tester"));
    assert_eq!(dir, Path::new("/Users/tester/Library/Logs/Anthology"));
}

#[test]
fn crash_report_format_contains_metadata_payload_and_backtrace() {
    let report = sample_report("2026-12-28T01:46:09.123Z", 4242, "index out of bounds");
    let formatted = report.format_log();
    assert!(formatted.contains("local-only, never uploaded"));
    assert!(formatted.contains("app: anthology-app 0.1.0"));
    assert!(formatted.contains("timestamp_utc: 2026-12-28T01:46:09.123Z"));
    assert!(formatted.contains("platform: macos/aarch64"));
    assert!(formatted.contains("pid: 4242"));
    assert!(formatted.contains("thread: main"));
    assert!(formatted.contains("location: crates/anthology-app/src/main.rs:42:9"));
    assert!(formatted.contains("payload: index out of bounds"));
    assert!(formatted.contains("anthology_app::main"));
}

#[test]
fn write_crash_log_creates_directory_and_writes_report_file() {
    let tmp = tempdir().expect("tempdir");
    let log_dir = tmp.path().join("nested").join("Logs");
    let report = sample_report("2026-12-28T01:46:09.001Z", 777, "boom");

    let path = write_crash_log(&log_dir, &report, DEFAULT_MAX_CRASH_LOGS)
        .expect("write_crash_log succeeds");

    assert!(path.starts_with(&log_dir));
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .expect("utf-8 filename");
    assert!(is_crash_log_filename(name), "unexpected filename: {name}");
    assert!(
        name.ends_with("-777.log"),
        "filename should include pid: {name}"
    );

    let contents = fs::read_to_string(&path).expect("read crash log");
    assert_eq!(contents, report.format_log());
}

#[test]
fn crash_log_retention_prunes_oldest_and_preserves_non_crash_files() {
    let tmp = tempdir().expect("tempdir");
    let dir = tmp.path();
    let unrelated = dir.join("readme.txt");
    fs::write(&unrelated, "keep me").expect("write unrelated file");

    let mut created = Vec::new();
    for i in 0..7u32 {
        let ts = format!("2026-12-28T01:46:{i:02}.000Z");
        let report = sample_report(&ts, 1000 + i, &format!("panic #{i}"));
        let path = write_crash_log(dir, &report, 10).expect("write log");
        created.push(path);
    }

    let removed = prune_crash_logs(dir, 3).expect("prune_crash_logs succeeds");
    assert_eq!(removed, 4);
    assert!(unrelated.exists(), "non-crash files must never be pruned");

    for old in &created[..4] {
        assert!(!old.exists(), "oldest log should be pruned: {old:?}");
    }
    for kept in &created[4..] {
        assert!(kept.exists(), "newest log should be retained: {kept:?}");
    }

    assert_eq!(prune_crash_logs(dir, 3).expect("second prune is no-op"), 0);
}

#[test]
fn write_crash_log_automatically_enforces_max_files_cap() {
    let tmp = tempdir().expect("tempdir");
    let dir = tmp.path();

    for i in 0..6u32 {
        let ts = format!("2026-12-28T02:00:{i:02}.000Z");
        let report = sample_report(&ts, 2000 + i, &format!("cap test #{i}"));
        write_crash_log(dir, &report, 3).expect("write log");
    }

    let crash_files: Vec<_> = fs::read_dir(dir)
        .expect("read_dir")
        .filter_map(Result::ok)
        .filter(|e| e.file_name().to_str().is_some_and(is_crash_log_filename))
        .collect();
    assert_eq!(crash_files.len(), 3);
}

#[test]
fn reduced_motion_parsing_and_precedence() {
    for truthy in ["1", "true", "TRUE", " yes ", "On"] {
        assert_eq!(parse_reduced_motion_value(truthy), Some(true));
    }
    for falsy in ["0", "false", "FALSE", " no ", "Off"] {
        assert_eq!(parse_reduced_motion_value(falsy), Some(false));
    }
    for invalid in ["", "maybe", "2"] {
        assert_eq!(parse_reduced_motion_value(invalid), None);
    }

    assert!(resolve_reduced_motion(Some("1"), || false));
    assert!(!resolve_reduced_motion(Some("0"), || true));
    assert!(resolve_reduced_motion(None, || true));
    assert!(!resolve_reduced_motion(None, || false));
    assert!(resolve_reduced_motion(Some("invalid"), || true));

    assert_eq!(modal_animation_duration(true, 160), Duration::ZERO);
    assert_eq!(
        modal_animation_duration(false, 160),
        Duration::from_millis(160)
    );
}

#[test]
fn caret_blink_stays_steady_and_skips_timer_under_reduced_motion() {
    let t0 = Instant::now();
    let mut blink = CaretBlink::new(t0);
    blink.set_reduced_motion(true, t0);
    assert!(blink.reduced_motion());

    for ms in [0u64, 500, 750, 1200, 5000] {
        let at = t0 + Duration::from_millis(ms);
        assert!(blink.visible(at), "caret stays solid at {ms} ms");
        assert_eq!(blink.next_change(at), None);
    }

    blink.set_focused(false, t0 + Duration::from_millis(5000));
    assert!(!blink.visible(t0 + Duration::from_millis(5010)));
    assert_eq!(blink.next_change(t0 + Duration::from_millis(5010)), None);

    blink.set_focused(true, t0 + Duration::from_millis(6000));
    blink.set_reduced_motion(false, t0 + Duration::from_millis(6000));
    assert!(blink.visible(t0 + Duration::from_millis(6000)));
    assert_eq!(
        blink.next_change(t0 + Duration::from_millis(6000)),
        Some(Duration::from_millis(500))
    );
    assert!(!blink.visible(t0 + Duration::from_millis(6500)));
}

#[test]
fn accessibility_labels_cover_icon_only_controls_and_agenda_ignored_tokens() {
    let static_labels = [
        LABEL_SHOW_SIDEBAR,
        LABEL_HIDE_SIDEBAR,
        LABEL_CLOSE_TAB,
        LABEL_CLOSE_DIRTY_TAB,
        LABEL_TAB_DOWNLOADING,
        LABEL_READ_ONLY_NON_UTF8,
        LABEL_TOGGLE_AGENDA,
        LABEL_TOGGLE_BACKLINKS,
        LABEL_TOGGLE_VERSIONS,
        LABEL_AGENDA_CHECKBOX,
        LABEL_AGENDA_REPEAT,
        LABEL_DISMISS_NOTICE,
        LABEL_CLOSE_VERSIONS_PANEL,
        LABEL_REMOVE_MISSING_VAULT,
    ];
    for label in static_labels {
        assert!(!label.trim().is_empty(), "a11y label must not be empty");
    }

    let specific = agenda_ignored_token_label(Some("@bad-date"));
    assert_eq!(specific, "Ignored token: @bad-date. Open the line");

    let generic = agenda_ignored_token_label(None);
    assert!(generic.starts_with("Ignored token:"));
    assert!(generic.contains("Open the line"));

    assert_eq!(
        agenda_section_flagged_label(1),
        "1 task with ignored token. Open a flagged line to inspect"
    );
    assert_eq!(
        agenda_section_flagged_label(3),
        "3 tasks with ignored tokens. Open a flagged line to inspect"
    );
}

#[gpui::test]
fn workspace_reduced_motion_keeps_modal_caret_steady_and_renders_modal(cx: &mut TestAppContext) {
    cx.update(bind_workspace_keys);
    let note = EditorState::from_text("Hello world\n");
    let (view, cx) = cx.add_window_view(|window, cx| {
        let view = WorkspaceView::new(None, Some(note), None, window, cx);
        view.focus_current(window, cx);
        view
    });
    cx.run_until_parked();

    view.update(cx, |ws, cx| {
        ws.set_reduced_motion(true, cx);
        assert!(ws.reduced_motion());
    });

    cx.dispatch_action(OpenCommandPalette);
    cx.run_until_parked();

    let later = Instant::now() + Duration::from_millis(750);
    view.read_with(cx, |ws, _| {
        assert!(
            ws.modal_caret_visible(later),
            "modal caret should remain steady visible when reduced motion is enabled"
        );
    });
}
