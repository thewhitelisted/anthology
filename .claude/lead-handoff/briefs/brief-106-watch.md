You are a fresh writer on PR #106 (thewhitelisted/anthology, Draft, branch m1/index-model, head 6f8d9eb). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree (on the branch). Use CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA2-target and scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wA2-*. Run heavy builds through /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md first.

#106 is the SQLite note index plus the watcher integration. Index statements live in lean/AnthologyIndex/ (28 signed off, 23 still to prove; stage 2 Rust done and differential-tested). The watcher's event normaliser model lives in lean/AnthologyWatch/. Do not touch the index proofs; that is a later stage.

Open bug B2 (locked folders): the watcher's list of unreadable folders lives only for one pass, so an unrelated later batch clears it and the locked folder's notes are wrongly treated as fresh. The fix is a persistent watcher unreadable set, rechecked on a timer, and reported in full with every batch.

Owner decisions (signed off as behaviour; the statements still need owner sign-off):
(a) While a folder is unreadable, its notes stay marked stale across any number of unrelated edits and batches.
(b) After the folder becomes readable again, its notes refresh within about 5 s with no user action, via a recheck timer. The timer runs only while the unreadable set is non-empty.
(c) If the unreadable folder is deleted, its notes are removed from the index at the next recheck.
Also decided: the iCloud eviction race is accepted for v1 (issue #133, zero `unsafe`); `@done(bad-date)` counts in the Agenda ⚠ invalid-token count, consistent with editor diagnostics. Check whether the index's ⚠ count already includes it after the main merge; if it does, add a test pinning it (shown able to fail); if not, report it — do not change it in this stage.

Your job: STAGE 1 ONLY. Write the Lean model and theorem statements for the persistent unreadable set in lean/AnthologyWatch/ (or a new module beside it, following the existing Spec/Model/WrongModels/Witnesses layout). Cover at least: the set is unchanged by batches that do not touch its folders; every batch reports the whole set; a recheck that finds a folder readable removes it and emits refresh events for exactly its notes; a recheck that finds it gone removes it and emits deletions for exactly its notes; the timer is armed iff the set is non-empty; an own-write (announce_write/announce_stopped) ordering still holds with the set present. Statements are equalities that pin results, not bounds. Each case gets its own wrong model that fails it for that case's reason (e.g. clears the set per pass; reports only the delta; keeps the timer armed on an empty set; deletes on unlock; refreshes on delete). Witnesses for every hypothesis. Unproved statements as Prop defs like the existing ones (lakefile warningAsError). Model the timer as an abstract recheck event; do not encode the 5 s figure in Lean unless an existing model already does time. No Rust in this stage. Push, then stop and report. The lead runs an independent review and the owner signs off before any Rust.

Report: head sha; each statement with its plain-language meaning; each wrong model and the statement it fails; witnesses; `lake build` and tools/lean-audit.sh output; the @done ⚠ finding; CI; anything not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the existing parser/validators/normaliser model; never write a second one.
4. Each test you add is shown able to fail; run `cargo test --workspace` locally before any push touching Rust.
5. Any owner-visible choice not settled above: stop and report, do not decide.
6. Never wait with `pgrep -f` or while/until polling loops. Run long jobs in the background and wait for their exit. One `gh run watch` per push. One `gh run rerun <id> --failed` on a "not acquired by Runner" cancel. CI is expected red on the existing index `sorry`s only. Stop all background jobs before reporting.
7. House rules: zero code comments, no new .md files, commit format `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution lines, never `--no-verify`. PR body ~20 lines of prose if touched.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
