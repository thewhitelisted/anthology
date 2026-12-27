use anthology_vault::agenda_index::{Action, TaskDate, VaultPath};
use anthology_vault::writeback::{
    self, Abort, Request, Verdict, body_of, bom_of, is_utf8, line_start, line_stop,
};
use jiff::civil::Date;

fn select_action(tag: u8) -> Action {
    match tag % 6 {
        0 => Action::Done,
        1 => Action::Cancel,
        2 => Action::DeferOneDay,
        3 => Action::Defer(TaskDate::new(Date::constant(2026, 12, 24)).expect("valid date")),
        4 => Action::RemoveInvalidToken,
        _ => Action::RemoveRepeatToken,
    }
}

fn check_writeback_pair(base: &[u8], mutated: &[u8], offset: usize, action: Action) {
    let body_len = body_of(base).len();
    let clamped = if body_len == 0 { 0 } else { offset % body_len };
    let stored = writeback::stored_at(base, clamped);
    let path = VaultPath::new("fuzz/note.md");
    let today = TaskDate::new(Date::constant(2026, 12, 15)).expect("valid date");

    let outcome = writeback::run(
        &path,
        mutated,
        &Request::Act {
            stored,
            today,
            action,
        },
    );

    assert_eq!(outcome.base, mutated);
    if !is_utf8(mutated) {
        assert_eq!(outcome.verdict, Verdict::Aborted(Abort::NotUtf8));
        assert_eq!(outcome.file, mutated);
        return;
    }

    match outcome.verdict {
        Verdict::Aborted(_) | Verdict::Refused(_) => {
            assert_eq!(outcome.file, mutated);
        }
        Verdict::Written(w) => {
            assert!(is_utf8(&outcome.file));
            assert_eq!(bom_of(&outcome.file), bom_of(mutated));
            let old_body = body_of(mutated);
            let new_body = body_of(&outcome.file);
            assert!(w.edit.start <= old_body.len());
            assert!(w.edit.start + w.edit.old_len <= old_body.len());
            assert!(w.edit.start + w.edit.new_len <= new_body.len());

            let ls = line_start(old_body, w.edit.start);
            let le = line_stop(old_body, w.edit.start);
            assert_eq!(&old_body[..ls], &new_body[..ls]);
            let tail_len = old_body.len() - le;
            assert_eq!(
                &old_body[le..],
                &new_body[new_body.len().saturating_sub(tail_len)..]
            );

            let undone = writeback::run(&path, &outcome.file, &Request::Undo(w.receipt));
            assert!(undone.verdict.is_written());
            assert_eq!(undone.file, mutated);
        }
    }
}

#[test]
fn writeback_seed_corpus_holds_safety_and_roundtrip_invariants() {
    let basic = b"# Tasks\n\n- [ ] Ship M6 @due(2026-12-15) @every(1w) !high #work\n";
    let shifted =
        b"# Header\nAdded line\n\n- [ ] Ship M6 @due(2026-12-15) @every(1w) !high #work\n";
    let duplicated = b"- [ ] Dup\n- [ ] Dup\n";
    let bom_crlf = b"\xef\xbb\xbf- [ ] Windows task @sched(2026-12-14) @bad(nope)\r\nSecond\r\n";
    let invalid_utf8: &[u8] = b"- [ ] Broken \xff\xfe task\n";
    let with_math_and_code = b"- [ ] Check `$x$` and $y^2$ @due(2026-12-15) [link](a.md) #tag\n";

    let pairs: &[(&[u8], &[u8], usize)] = &[
        (basic, basic, 11),
        (basic, shifted, 11),
        (duplicated, duplicated, 2),
        (duplicated, b"# New\n- [ ] Dup\n- [ ] Dup\n", 2),
        (bom_crlf, bom_crlf, 2),
        (basic, invalid_utf8, 11),
        (with_math_and_code, with_math_and_code, 2),
        (b"", b"", 0),
    ];

    for &(base, mutated, offset) in pairs {
        for tag in 0..6 {
            check_writeback_pair(base, mutated, offset, select_action(tag));
        }
    }
}
