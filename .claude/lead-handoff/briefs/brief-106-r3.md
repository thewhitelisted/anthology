You are a fresh writer on PR #106 (thewhitelisted/anthology, Draft, branch m1/index-model, head 4f5ad43). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA4-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wA4-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, then `git diff 4c8240c^ 4f5ad43 -- lean/AnthologyWatch` (the persistent unreadable set: LockModel/LockSpec/LockWitnesses/LockWrong; ten unproved Prop-def statements incl. RecheckFrees, RecheckEvents, BatchFreesLikeRecheck). Your predecessor's bounded checker is at /private/tmp/claude-501/s/421203994506/scratchpad/wA3-lean/Check.lean; reuse it.

Owner behaviour (signed off): (a) unreadable paths' notes stay stale across unrelated edits/batches; (b) after becoming readable, refresh within ~5 s via a recheck timer that runs only while the set is non-empty; (c) if deleted, their notes leave the index at the next recheck; a single unreadable file is handled exactly like a locked folder. NEW owner decision: when a locked folder is renamed (or moved) while still locked, its stale entries MOVE to the new path, still stale, and the set holds the new path; on unlock they refresh as the same notes (changed, not created). The old path is free, so a new folder that takes the old name must not collide with the moved entries.

Round-2 independent review asked for changes. Fix all:
B1. Ordinary batches are unpinned. Add: (i) with an empty set and nothing locked, `handleWith` equals the plain existing watcher exactly (`settle` table and `normalise(widen …)` events), tying the lock layer to the proven watcher; (ii) every batch event names no path within (new set ++ locked). Wrong models: batch returns no events when nothing is freed; batch computes events on the raw disk while the table settles on the frozen view.
B2. Revive events under-pinned (replay to kinds does not force `changed`). Take the stronger form: recheck events equal the plain normaliser's events on the disk with set ∪ locked shown as the shadow, over the batch ⟨gone touched, back rescanned⟩ (as a permutation or exact list). This also pins renames, so drop the no-reappearing-inode hypothesis if it is no longer needed. Wrong models: drop `changed` for a re-read file; spurious `changed` for an unchanged file; removed+created instead of changed/renamed.
Rename (owner A): statement(s) pinning that a rename of a locked folder moves its shadow entries to the new path exactly, keeps them stale, replaces the old path with the new one in the set, emits a rename (not removals) so the index moves the notes, and a later unlock refreshes them as `changed`. Plus a case where a new folder later appears at the old path and is indexed independently. Wrong models: removes on rename (today's behaviour, from the reviewer's probe on `holding`); keeps the old path in the set; recreates on unlock. If the watcher cannot see that a locked folder was renamed (it cannot read inside, but the folder's own inode is readable), state what is observable; if the rule cannot be stated from observable data, stop and report.
N1. Drop FreedApart's pairwise clause or add a witness where nested folders unlock at once (lock d/e, then d, unlock both).
N2. BatchFreesLikeRecheck: compare events with List.Perm or equality after dedup, not membership.
N3. Mixed batches: add a composes statement (a batch that frees some paths and also touches paths outside them = the freeing part plus the plain part) with a wrong model that drops the outside edits when something is freed.
Also: update the PR body's "Open for the owner" paragraph to the persistent-set contract (keep ~20 lines prose, no lists/tables).
For stage 2 later (record now in your report, no Rust): Rust must record the topmost unreadable path; the differential harness compares the set up to order.

STAGE 1 ONLY. No Rust. Witnesses for every hypothesis, joint and non-trivial. Bounded #eval checks (scratch only). Push, stop, report. Another independent review follows, then owner sign-off.

Report: head sha; each statement added/changed with plain meaning; each wrong model and the statement it fails; witnesses; lake build + tools/lean-audit.sh output (expect only existing AnthologyIndex sorryAx); bounded checks; CI; not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the existing normaliser model; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; CI red only on existing index sorrys; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
