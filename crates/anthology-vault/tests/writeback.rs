use std::collections::HashMap;
use std::fs;
use std::sync::Arc;

use anthology_vault::agenda::TaskState;
use anthology_vault::agenda_index::{
    Action, AgendaIndex, Loc, Refusal, Row, TaskDate, VaultPath, WriteTicket,
};
use anthology_vault::disk_guard::{DiskHash, SaveError, save_guarded};
use anthology_vault::index::vault::Vault;
use anthology_vault::index::{
    Change, Content, Event, Index, Kind, Meta, Msg, Name, Path, Report, View,
    Written as IndexWritten,
};
use anthology_vault::links::Volume;
use anthology_vault::tasks::TaskLine;
use anthology_vault::writeback::{
    Abort, Located, Request, Verdict, WriteBackError, apply_to_disk, body_of, entries_of, follow,
    locate, run, stored_at, tasks_of, wrote_of,
};
use jiff::civil::Date;
use tempfile::tempdir;

fn date(y: i16, m: i8, d: i8) -> TaskDate {
    TaskDate::new(Date::new(y, m, d).expect("valid date")).expect("canonical date")
}

fn vp() -> VaultPath {
    VaultPath::new("notes/week.md")
}

#[test]
fn all_six_actions_and_undo_round_trip() {
    let today = date(2026, 12, 7);
    let path = vp();

    let plain = b"- [ ] Buy milk\n- [ ] Call Sam\n";
    let done = run(
        &path,
        plain,
        &Request::Act {
            stored: stored_at(plain, 0),
            today,
            action: Action::Done,
        },
    );
    assert_eq!(done.file, b"- [x] Buy milk\n- [ ] Call Sam\n");
    let Verdict::Written(w) = &done.verdict else {
        panic!("expected written");
    };
    let undone = run(&path, &done.file, &Request::Undo(w.receipt.clone()));
    assert!(undone.verdict.is_written());
    assert_eq!(undone.file, plain);

    let cancelled = run(
        &path,
        plain,
        &Request::Act {
            stored: stored_at(plain, 0),
            today,
            action: Action::Cancel,
        },
    );
    assert_eq!(cancelled.file, b"- [-] Buy milk\n- [ ] Call Sam\n");
    let Verdict::Written(w) = &cancelled.verdict else {
        panic!("expected written");
    };
    let undone = run(&path, &cancelled.file, &Request::Undo(w.receipt.clone()));
    assert_eq!(undone.file, plain);

    let deferred = run(
        &path,
        plain,
        &Request::Act {
            stored: stored_at(plain, 0),
            today,
            action: Action::Defer(date(2026, 12, 20)),
        },
    );
    assert_eq!(
        deferred.file,
        b"- [ ] Buy milk @sched(2026-12-20)\n- [ ] Call Sam\n"
    );
    let Verdict::Written(w) = &deferred.verdict else {
        panic!("expected written");
    };
    let undone = run(&path, &deferred.file, &Request::Undo(w.receipt.clone()));
    assert_eq!(undone.file, plain);

    let deferred_day = run(
        &path,
        &deferred.file,
        &Request::Act {
            stored: stored_at(&deferred.file, 0),
            today,
            action: Action::DeferOneDay,
        },
    );
    assert_eq!(
        deferred_day.file,
        b"- [ ] Buy milk @sched(2026-12-21)\n- [ ] Call Sam\n"
    );

    let repeating = b"- [ ] Pay rent @sched(2026-12-01) @due(2026-12-03) @every(1m)\n- [ ] Other\n";
    let advanced = run(
        &path,
        repeating,
        &Request::Act {
            stored: stored_at(repeating, 0),
            today,
            action: Action::Done,
        },
    );
    assert_eq!(
        advanced.file,
        b"- [ ] Pay rent @sched(2027-01-01) @due(2027-01-03) @every(1m)\n- [ ] Other\n"
    );
    let Verdict::Written(w) = &advanced.verdict else {
        panic!("expected written");
    };
    let undone = run(&path, &advanced.file, &Request::Undo(w.receipt.clone()));
    assert_eq!(undone.file, repeating);

    let invalid = b"- [ ] Tax @due(soon) @sched(fri) now\n";
    let removed_invalid = run(
        &path,
        invalid,
        &Request::Act {
            stored: stored_at(invalid, 0),
            today,
            action: Action::RemoveInvalidToken,
        },
    );
    assert_eq!(removed_invalid.file, b"- [ ] Tax @sched(fri) now\n");
    let Verdict::Written(w) = &removed_invalid.verdict else {
        panic!("expected written");
    };
    let undone = run(
        &path,
        &removed_invalid.file,
        &Request::Undo(w.receipt.clone()),
    );
    assert_eq!(undone.file, invalid);

    let past_max = b"- [ ] Audit @sched(9990-01-01) @every(10y) #tax @every(1w)\n";
    let removed_repeat = run(
        &path,
        past_max,
        &Request::Act {
            stored: stored_at(past_max, 0),
            today,
            action: Action::RemoveRepeatToken,
        },
    );
    assert_eq!(
        removed_repeat.file,
        b"- [ ] Audit @sched(9990-01-01) #tax\n"
    );
    let Verdict::Written(w) = &removed_repeat.verdict else {
        panic!("expected written");
    };
    let undone = run(
        &path,
        &removed_repeat.file,
        &Request::Undo(w.receipt.clone()),
    );
    assert_eq!(undone.file, past_max);
}

#[test]
fn preserves_bom_crlf_and_surrounding_bytes() {
    let today = date(2026, 12, 7);
    let path = vp();
    let file =
        b"\xef\xbb\xbf# Home\r\n- [ ] Rent @sched(2026-12-01) @due(2026-12-03) @every(1m) !high\r\n- [x] Call \xc3\xa9";
    let entries = entries_of(&path, body_of(file));
    assert_eq!(entries.len(), 2);
    let rent_offset = entries[0].offset();
    assert_eq!(rent_offset, 8);

    let out = run(
        &path,
        file,
        &Request::Act {
            stored: stored_at(file, rent_offset),
            today,
            action: Action::Done,
        },
    );
    assert!(out.verdict.is_written());
    assert!(out.file.starts_with(b"\xef\xbb\xbf# Home\r\n"));
    assert!(out.file.ends_with(b"\r\n- [x] Call \xc3\xa9"));
    assert_eq!(
        out.file,
        b"\xef\xbb\xbf# Home\r\n- [ ] Rent @sched(2027-01-01) @due(2027-01-03) @every(1m) !high\r\n- [x] Call \xc3\xa9"
    );
}

#[test]
fn outside_edit_unambiguous_tick_vs_ambiguous_abort() {
    let today = date(2026, 12, 7);
    let path = vp();
    let held = b"- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n";
    let moved = b"# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [ ] Plan\n";
    let one_gym = b"- [ ] Plan\n- [ ] Gym\n";

    let loc_ok = locate(
        moved,
        &entries_of(&path, body_of(moved)),
        &stored_at(held, 0),
    );
    assert!(matches!(loc_ok, Located::Found(e) if e.line == b"- [ ] Plan"));

    let out_ok = run(
        &path,
        moved,
        &Request::Act {
            stored: stored_at(held, 0),
            today,
            action: Action::Done,
        },
    );
    assert!(out_ok.verdict.is_written());
    assert_eq!(
        out_ok.file,
        b"# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [x] Plan\n"
    );

    let out_amb = run(
        &path,
        one_gym,
        &Request::Act {
            stored: stored_at(held, 21),
            today,
            action: Action::Done,
        },
    );
    assert_eq!(out_amb.verdict, Verdict::Aborted(Abort::Ambiguous));
    assert_eq!(out_amb.file, one_gym);
}

#[test]
fn non_utf8_aborts_and_closed_task_refuses() {
    let today = date(2026, 12, 7);
    let path = vp();
    let bad = b"- [ ] Plan\n\xff";
    let out = run(
        &path,
        bad,
        &Request::Act {
            stored: stored_at(b"- [ ] Plan\n", 0),
            today,
            action: Action::Done,
        },
    );
    assert_eq!(out.verdict, Verdict::Aborted(Abort::NotUtf8));
    assert_eq!(out.file, bad);

    let closed = b"- [x] Plan\n";
    let refused = run(
        &path,
        closed,
        &Request::Act {
            stored: stored_at(closed, 0),
            today,
            action: Action::Done,
        },
    );
    assert_eq!(refused.verdict, Verdict::Refused(Refusal::NotOnAgenda));
    assert_eq!(refused.file, closed);
}

#[test]
fn sibling_pending_remaps_and_follow_tracks_offset_shift() {
    let today = date(2026, 12, 7);
    let path = vp();
    let file = b"- [ ] First\n- [ ] Second\n";
    let first_stored = stored_at(file, 0);
    let second_stored = stored_at(file, 12);

    let deferred = run(
        &path,
        file,
        &Request::Act {
            stored: first_stored,
            today,
            action: Action::Defer(date(2026, 12, 15)),
        },
    );
    assert!(deferred.verdict.is_written());
    let moved_second = follow(&path, &second_stored, &deferred).expect("second task followed");
    assert_eq!(moved_second.offset, 12 + " @sched(2026-12-15)".len());
    assert_eq!(moved_second.line, b"- [ ] Second");

    let second_done = run(
        &path,
        &deferred.file,
        &Request::Act {
            stored: moved_second,
            today,
            action: Action::Done,
        },
    );
    assert_eq!(
        second_done.file,
        b"- [ ] First @sched(2026-12-15)\n- [x] Second\n"
    );
}

struct SingleView {
    path: Path,
    stat: Meta,
    content: Content,
}

impl View for SingleView {
    fn read(&self, path: &Path, expected: &Meta) -> Option<Content> {
        (path == &self.path && expected == &self.stat).then(|| self.content.clone())
    }
}

fn note_path() -> Path {
    Arc::from(vec![Name::from(&b"week.md"[..])])
}

fn note_stat(stamp: i128) -> Meta {
    Meta {
        ino: 42,
        kind: Kind::File,
        size: 0,
        mtime_ns: stamp,
        ctime_ns: stamp,
        online_only: false,
    }
}

fn to_rows(vp: &VaultPath, lines: Vec<TaskLine>) -> Vec<Row> {
    lines.into_iter().map(|t| t.at(vp.clone())).collect()
}

#[test]
fn composes_with_index_pending_on_unchanged_and_outside_edited_files() {
    let today = date(2026, 12, 7);
    let env = Vault {
        volume: Volume {
            case_sensitive: false,
        },
    };
    let np = note_path();
    let vp = VaultPath::new("week.md");

    let held = b"- [ ] Plan\n- [ ] Gym\n- [ ] Gym\n";
    let moved = b"# Week\n- [ ] Gym\n- [ ] Gym\n- [ ] Run\n- [ ] Plan\n";

    let mut index = Index::new();
    let _ = index.step(
        &env,
        &SingleView {
            path: np.clone(),
            stat: note_stat(1),
            content: Content::from(&held[..]),
        },
        &Msg::Startup {
            table: vec![(np.clone(), note_stat(1))],
            unreadable: Vec::new(),
        },
        2,
    );

    let mut agenda = AgendaIndex::build(tasks_of(&vp, held), today).expect("build");
    let t0 = agenda
        .act(
            &Loc {
                path: vp.clone(),
                byte_offset: 0,
            },
            Action::Defer(date(2026, 12, 15)),
        )
        .expect("act 0");
    let t1 = agenda
        .act(
            &Loc {
                path: vp.clone(),
                byte_offset: 11,
            },
            Action::Done,
        )
        .expect("act 1");
    let mut tickets: HashMap<u64, WriteTicket> = HashMap::new();
    let id0 = t0.id();
    let id1 = t1.id();
    tickets.insert(id0, t0);
    tickets.insert(id1, t1);

    let out_unchanged = run(
        &vp,
        held,
        &Request::Act {
            stored: stored_at(held, 0),
            today,
            action: Action::Defer(date(2026, 12, 15)),
        },
    );
    assert!(out_unchanged.verdict.is_written());
    let idx_out = index.step(
        &env,
        &SingleView {
            path: np.clone(),
            stat: note_stat(3),
            content: Content::from(out_unchanged.file.as_slice()),
        },
        &Msg::Own {
            reports: vec![Report {
                event: Event::Changed(np.clone(), Kind::File),
                stat: Some(note_stat(3)),
            }],
            written: Some(IndexWritten {
                path: np.clone(),
                what: wrote_of(id0, &out_unchanged),
                since: 4,
            }),
        },
        5,
    );
    for ch in idx_out.agenda {
        match ch {
            Change::Ours {
                tasks, id, edit, ..
            } => {
                let ticket = tickets.remove(&id).expect("ticket");
                agenda
                    .succeed(ticket, &vp, to_rows(&vp, tasks), edit)
                    .expect("succeed");
            }
            other => panic!("unexpected change: {other:?}"),
        }
    }
    let shifted_gym = 11 + " @sched(2026-12-15)".len();
    assert_eq!(
        agenda
            .row(&Loc {
                path: vp.clone(),
                byte_offset: shifted_gym,
            })
            .expect("remapped sibling")
            .state,
        TaskState::Done
    );

    let mut index2 = Index::new();
    let _ = index2.step(
        &env,
        &SingleView {
            path: np.clone(),
            stat: note_stat(1),
            content: Content::from(&held[..]),
        },
        &Msg::Startup {
            table: vec![(np.clone(), note_stat(1))],
            unreadable: Vec::new(),
        },
        2,
    );
    let mut agenda2 = AgendaIndex::build(tasks_of(&vp, held), today).expect("build");
    let t0 = agenda2
        .act(
            &Loc {
                path: vp.clone(),
                byte_offset: 0,
            },
            Action::Done,
        )
        .expect("act 0");
    let _t1 = agenda2
        .act(
            &Loc {
                path: vp.clone(),
                byte_offset: 11,
            },
            Action::Done,
        )
        .expect("act 1");
    let id0 = t0.id();

    let out_moved = run(
        &vp,
        moved,
        &Request::Act {
            stored: stored_at(held, 0),
            today,
            action: Action::Done,
        },
    );
    assert!(out_moved.verdict.is_written());
    let idx_out2 = index2.step(
        &env,
        &SingleView {
            path: np.clone(),
            stat: note_stat(3),
            content: Content::from(out_moved.file.as_slice()),
        },
        &Msg::Own {
            reports: vec![Report {
                event: Event::Changed(np.clone(), Kind::File),
                stat: Some(note_stat(3)),
            }],
            written: Some(IndexWritten {
                path: np.clone(),
                what: wrote_of(id0, &out_moved),
                since: 4,
            }),
        },
        5,
    );
    assert!(
        idx_out2
            .agenda
            .iter()
            .any(|c| matches!(c, Change::External { .. }))
    );
    for ch in idx_out2.agenda {
        match ch {
            Change::External { tasks, .. } => {
                agenda2
                    .apply_file(&vp, to_rows(&vp, tasks))
                    .expect("external");
            }
            Change::Ours { tasks, edit, .. } => {
                agenda2
                    .succeed(t0, &vp, to_rows(&vp, tasks), edit)
                    .expect("ours");
                break;
            }
            Change::Failed { .. } => panic!("unexpected failure"),
        }
    }
    let final_rows: Vec<&Row> = agenda2.rows().collect();
    assert_eq!(final_rows.len(), 4);
    assert_eq!(
        final_rows
            .iter()
            .find(|r| r.text == "Plan")
            .expect("Plan row")
            .state,
        TaskState::Done
    );
    assert!(
        final_rows
            .iter()
            .filter(|r| r.text == "Gym")
            .all(|r| r.state == TaskState::Open)
    );
}

#[test]
fn apply_to_disk_writes_with_cas_guard_and_undoes() {
    let dir = tempdir().expect("tempdir");
    let file_path = dir.path().join("week.md");
    let initial = b"- [ ] Ship feature\n- [ ] Write docs\n";
    fs::write(&file_path, initial).expect("seed");

    let path = vp();
    let today = date(2026, 12, 7);
    let res = apply_to_disk(
        &file_path,
        &path,
        &Request::Act {
            stored: stored_at(initial, 0),
            today,
            action: Action::Done,
        },
    )
    .expect("apply to disk");
    assert!(res.saved.is_some());
    assert_eq!(
        fs::read(&file_path).expect("read"),
        b"- [x] Ship feature\n- [ ] Write docs\n"
    );

    let Verdict::Written(w) = res.outcome.verdict else {
        panic!("expected written");
    };
    let undo_res = apply_to_disk(&file_path, &path, &Request::Undo(w.receipt)).expect("undo");
    assert!(undo_res.saved.is_some());
    assert_eq!(fs::read(&file_path).expect("read"), initial);

    let stale_hash = DiskHash::of_bytes(b"something else");
    let conflict = save_guarded(&file_path, stale_hash, b"overwrite");
    assert!(matches!(conflict, Err(SaveError::Conflict(_))));
    assert_eq!(fs::read(&file_path).expect("read"), initial);

    let missing = dir.path().join("missing.md");
    let err = apply_to_disk(
        &missing,
        &path,
        &Request::Act {
            stored: stored_at(initial, 0),
            today,
            action: Action::Done,
        },
    )
    .expect_err("missing file fails");
    assert!(matches!(err, WriteBackError::Read(_)));
}
