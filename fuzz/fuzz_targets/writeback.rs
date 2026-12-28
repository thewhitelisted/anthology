#![no_main]

use anthology_vault::agenda_index::{Action, TaskDate, VaultPath};
use anthology_vault::writeback::{
    self, Abort, Request, Verdict, body_of, bom_of, is_utf8, line_start, line_stop,
};
use jiff::civil::Date;
use libfuzzer_sys::fuzz_target;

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

fn fuzz_writeback(data: &[u8]) {
    if data.len() < 4 {
        return;
    }
    let action = select_action(data[0]);
    let offset_hint = usize::from(data[1]);
    let split_ratio = usize::from(data[2]);
    let payload = &data[3..];
    let split = if payload.is_empty() {
        0
    } else {
        (split_ratio * payload.len()) / 256
    };
    let base = &payload[..split];
    let mutated = &payload[split..];

    let body_len = body_of(base).len();
    let offset = if body_len == 0 {
        0
    } else {
        offset_hint % body_len
    };
    let stored = writeback::stored_at(base, offset);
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

fuzz_target!(|data: &[u8]| {
    fuzz_writeback(data);
});
