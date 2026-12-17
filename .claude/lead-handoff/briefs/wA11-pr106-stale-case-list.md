# PR #106 stage 1, round 2: listed folders count as looked at (owner case list)

Head bf86106 (ac9c1d5 plus a merge of main that resolves lean/lakefile.toml). Lean and SPEC only; no Rust changed. The Rust-Lean diff stays red until stage 2.

## Not done: ruling 2 (stopped)

Ruling 2 says: if a report shows `d/c.md` changed and readable while `d/` still cannot be listed, `d/c.md` shows its fresh content as current and `d/` stays in the set. That cannot be pinned without changing signed statements other than the FollowsMessages conjunct the ruling names. With `d` in the unreadable set, `d/c.md` is "blocked", and:

- NeverReadsOnlineOnly (already proved, `never_reads_online_only`) says the index never reads a blocked path. Showing fresh content means reading `d/c.md`.
- ReadsOnlyNeeded says every read is of a path the index must know, and "must know" excludes blocked paths.
- RowsShowLastKnown says a row is current exactly when it is not online-only, not blocked, and its stat matches. A current `d/c.md` row under `d` breaks this.
- UnreadableIsKept says a row under a blocked path stays stale through any batch that does not name it. If `d/c.md` stays current after the next unrelated batch, this breaks; if it does not, the row flips back to stale on that batch.

It also needs a choice you can see: how long `d/c.md` stays current. Options:
- (A) Current only for the batch that read it; the row goes stale again on the next unrelated batch. The first three statements still change.
- (B) The index remembers which paths under a lock were read since, and the four statements say "blocked and not read since". You would also decide what ends that: `d` being looked at again, or a later report finding `d/c.md` unreadable.
- (C) Drop ruling 2 and pin that `d/c.md` stays stale while `d` cannot be listed. That is what the model does today, and every statement holds.

Nothing for ruling 2 is in this round. The FollowsMessages conjunct "rows under an unreadable path stay stale" is unchanged.

## Changed statements (lean/AnthologyIndex/Spec.lean)

### FollowsMessages (rulings 1 and 4)

Old Lean:

    def covers (env : Env) (rs : List Report) (rescanned unreadable : List Path) (x : Path) : Bool :=
      unreadable.contains x || rescanned.any (fun r => (env.foldPath r).isPrefixOf (env.foldPath x)) ||
        rs.any (fun r => [AnthologyWatch.preSubject r.event, AnthologyWatch.postSubject r.event].any
          (fun q => q.any (·.isPrefixOf x)))
    ...
      | .batch rs rescanned u => i.unreadable.filter (fun x => !covers env rs rescanned u x) ++ u

New Lean:

    def covers (env : Env) (rs : List Report) (rescanned unreadable listed : List Path) (x : Path) : Bool :=
      unreadable.contains x || rescanned.any (fun r => (env.foldPath r).isPrefixOf (env.foldPath x)) ||
        listed.any (fun l => (env.foldPath l).isPrefixOf (env.foldPath x)) ||
        rs.any (fun r => [AnthologyWatch.preSubject r.event, AnthologyWatch.postSubject r.event].any
          (fun q => q.any (fun q => (env.foldPath q).isPrefixOf (env.foldPath x))))
    ...
      | .batch rs rescanned u listed =>
        i.unreadable.filter (fun x => !covers env rs rescanned u listed x) ++ u

Old, in words: after a batch, the unreadable set is the old set minus every path the batch covers, followed by the batch's unreadable list. A batch covers a path when it lists that path as unreadable, when the path is under a rescanned folder (letter case folded), or when the path is at or below a reported event's old or new path (letter case kept).

New, in words: the same, with two changes. A path at or below a folder the pass listed is now covered (letter case folded). Reported paths now fold letter case, the same way rescans do. A child folder that the same pass refused is in the batch's unreadable list, so it is added back after its listed parent clears the old entries: the child stays. Every other conjunct (table, folders, rows under an unreadable path stay stale) is unchanged.

### OneFileUpdate (ruling 3)

Old Lean: `| .batch rs [] u' => onP rs && u' == u`

New Lean: `| .batch rs [] u' [] => onP rs && u'.all u.contains && !blocked u p`

Old, in words: the guarantees (at most one read, at most one write, Agenda changes only for that note, every other row and memory unchanged) apply to a save batch that rescans nothing and lists exactly the index's current unreadable set.

New, in words: they apply to a save batch that rescans nothing, lists no folder, lists as unreadable only paths already in the set (usually none), and saves a note that is not under any path in the set. The own-write case is unchanged. "Lists no folder" comes with the new field: a pass for one saved file lists no folder, because normalise.rs `seeds` walks a root only when it is a folder and `grow` only when a folder was replaced.

### Changed only by the new field (meaning unchanged)

`Msg.batch` gains a fourth list, `listed`. These change only in their batch pattern: `leavesAlone` (`.batch rs _ _ _`), `told` (`.batch rs _ _ _`) and `rescannedBy` (`.batch _ rescanned _ _`), plus the fact `NamesWhatWasReported` in Facts.lean (one more bound list; `names_what_was_reported` and its uniqueness proof follow). No other statement's text changes. `IndexMain` reads and writes batches as `B reports rescanned unreadable listed`.

## Model (lean/AnthologyIndex/Model.lean)

`coveredBy` now covers paths at or below a listed folder and folds letter case for reported paths. The double blank line is gone.

## Pinned examples (lean/AnthologyIndex/Instances.lean)

- unlocked_folder_listed_by_the_next_pass_is_current: `d` is locked; the next pass reports nothing but lists `d`. The set empties, `d/c` is current with its old content, and nothing is re-read.
- listed_parent_keeps_a_child_the_same_pass_refused: `d` is locked with `d/e` inside; a pass lists `d` and refuses `d/e`. The set is `[d/e]`, `d/c` is current, `d/e/c` stays stale.
- touched_note_inside_a_locked_folder_keeps_the_folder_stale: `d` is locked; a new note `d/b` appears and the pass reports only `d/b` unreadable. The set is `[d, d/b]`, `d/b` has no row, `d/c` stays stale. A later touch of `d/c` adds `d/c` and still keeps `d`. When a pass lists `d` and reports `d/b` created, the set empties and `d/b` gets a current row.
- report_coverage_folds_letter_case: `D/c` is recorded unreadable; a batch reporting `d` and `d/c` removed clears it; an edit of `a` leaves it.
- save_beside_a_locked_folder_touches_only_that_note: `d` is locked; a save of `a` with an empty unreadable list reads only `a`, writes only `a`'s row, keeps `[d]` and keeps `d/c` stale.
- Every round-1 example still holds unchanged.

## Wrong models (lean/AnthologyIndex/WrongModels.lean)

- Listed folders cover nothing (`listedIgnored`, the behaviour before this round): `d` locked, then a pass that lists `d`. Correct empties the set; the wrong model keeps `d`. wrong_listed_folders_cover_nothing_breaks_follows_messages.
- A listed parent clears a child the same pass refused (`listedClearsRefused`): `d` locked, then a pass lists `d` and refuses `d/e`. Correct keeps `[d/e]`; the wrong model drops it. wrong_listed_parent_clears_a_refused_child_breaks_follows_messages.
- Reported paths keep letter case (`reportsKeepCase`): `D/c` unreadable, then `d` and `d/c` reported removed. Correct clears `D/c`; the wrong model keeps it. wrong_reports_keep_letter_case_breaks_follows_messages.
- The batch list is the whole set, against the widened OneFileUpdate (`unreadableListIsWhole`): `d` locked, then a save of `a` with an empty list. The wrong model clears `d`, so `d/c` turns current and a row other than `a` changes. wrong_batch_list_is_the_whole_set_breaks_one_file_update.
- The four round-1 FollowsMessages wrong models still fail it.

## Witnesses (lean/AnthologyIndex/Witnesses.lean)

- sat_follows_messages_covers now also shows that a listed folder covers a path under it with case folded, and that a removed `D` covers `d/c`. It still shows that a path outside every way is not covered.
- sat_one_file_update_beside_a_lock: every OneFileUpdate hypothesis holds together for a save of `a` while `d` is locked, with an empty list. A list of `[d]` is also accepted. These are refused: a list of `[e]` (not in the set), a save of `d/c` (under the lock), and a batch that lists `d`. sat_one_file_update (no lock) still holds.

## Bounded check (lean/AnthologyIndex/Bounded.lean)

`seenLocked`, which built each batch's unreadable list from the model's own `coveredBy`, is gone. Each batch is now built from the paths the change touched, plus the reported paths and rescan roots, the way a pass is built. "Locked" means the folder can be neither listed nor entered.

- A launch, or a pass that walks a folder holding locked folders, sends only the outermost one: with `d` and `d/e` both locked it sends `[d]`. Mirrors normalise.rs `Disk::descendants`, which recurses only into children it listed; a failed listing calls `Disk::seal` and stops there.
- A touched path inside a locked folder is sent unreadable and produces no report: an edit of `L/x` under a locked `L` sends `u = [L/x]`. Mirrors normalise.rs `Disk::observe`, which records `Observed::Unreadable` under the touched path, and `Disk::excluded`, which then drops that path's events.
- A touched or rescanned folder that can be listed is listed with every subfolder it reaches: unlocking `L` is a batch whose listed folders include `L`, and any locked subfolder reached is sent unreadable. Mirrors normalise.rs `seeds`, which calls `descendants` on every walk root that is a folder, and `walk_roots`, which takes touched paths and rescan roots alike.
- Unlocking is enumerated four ways: the touched folder (new), a rescan of it, a whole-vault rescan, and a tick. Locking sends the folder unreadable with nothing listed. The `nested` family also rescans `D/e`, so a lock can be recorded in another letter case.

Result: 282,826 histories (was 278,450), every statement holds, 60 to 82 s locally. bounded-wrong catches 69 of 73 wrong models, with the same four allowed misses, in 123 s locally. The four new wrong models are caught by these histories:
- `listedIgnored`: lock `d`, then the unlock pass that lists `d`.
- `listedClearsRefused`: lock `d`, then a whole-vault rescan that lists the vault and refuses `d`.
- `reportsKeepCase`: a rescan of `D/e` while `d` is locked, then removing `d`.
- `unreadableListIsWhole` against OneFileUpdate: a launch with `d` locked, then an edit of `a`.

OneFileUpdate's hypotheses now hold in 29,441 of 1,222,050 instances. BoundedSound is unchanged and still covers every statement.

## SPEC

- "Unlocking a folder causes no event" is gone. The rule now says that unlocking is reported and the next pass lists the folder, so its notes become current, while a folder inside it that still cannot be listed stays stale. It also says that listing a folder counts as looking at what it holds, and that letter case is ignored when matching these paths.
- New: a new note inside a folder that still cannot be listed gets no row until a report looks at that folder.
- Interim limit rewritten: access that comes back without any change to the folder itself causes no event, so its notes stay stale until the next change there or the next rescan.
