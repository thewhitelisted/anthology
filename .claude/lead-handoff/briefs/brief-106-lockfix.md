You are a fresh writer on PR #106 (thewhitelisted/anthology, Draft, branch m1/index-model, head 4c8240c). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA3-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wA3-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, then `git show 4c8240c`: lean/AnthologyWatch/LockModel.lean, LockSpec.lean, LockWitnesses.lean, LockWrong.lean (a persistent set of unreadable folders in the watcher; 10 unproved Prop-def statements, 9 wrong models).

Owner behaviour (signed off): (a) while unreadable, notes stay stale across unrelated edits/batches; (b) after it becomes readable, refresh within ~5 s via a recheck timer running only while the set is non-empty; (c) if deleted, its notes leave the index at the next recheck. NEW owner decision: a single unreadable note (not its folder, e.g. chmod 000 on one file) is handled exactly like a locked folder — kept stale, rechecked on the timer, dropped if deleted. So the set holds unreadable paths (folders or files); Rust already records failing paths (normalise.rs:95).

An independent review asked for changes. Fix all of these:
B1. RecheckRevives/RecheckDropsGone (LockSpec.lean:42,:53) only cover the freed path at the head of the set (`u :: rest`). A head-only recheck model passes all ten. Restate for any group of freed paths anywhere in the set, none inside another: new set = old set minus the group (plus newly found locked paths, see B2); rescanned = the present freed ones in set order; each present one's notes are refreshed exactly; each deleted one's entries are removed exactly. Add a wrong model `recheckHeadOnly` that fails it.
B2. Locked paths nested strictly under a freed folder are excluded (LockSpec.lean:43). Allow them; pin that they join the set and their shadow entries stay unchanged. Add a wrong model that computes newly found paths from the raw batch instead of the widened one, failing it.
B3. RecheckRevives does not pin `.events`. Pin them exactly (as RecheckDropsGone does): every event names only paths under the freed folders, with the exact list/iff. Add a wrong model that emits removals outside the freed paths.
B4. Batches also probe set paths they reach (unpinned). Keep that behaviour and add a statement: a batch that reaches a freed path refreshes or drops it exactly as a recheck does. Wrong model: batches never probe.
B5. Single unreadable files: extend VaultOK/model so a file can be locked; statements cover files and folders alike; witnesses include a locked file that is unlocked, and one that is deleted.
Review notes to keep in mind for stage 3 (no action needed now unless a statement is false): frozen view may break `linksShare`/`treeClosed` assumptions; OwnThenRecheck reasoning looked sound.

STAGE 1 ONLY. No Rust. Satisfiability witnesses for every hypothesis, joint and non-trivial. Bounded #eval checks of the correct model against each unproved statement (scratch only, not committed). Push, stop, report. The lead runs another independent review and the owner signs off before Rust.

Report: head sha; each statement added/changed with plain meaning; each wrong model and the statement it fails; witnesses; lake build and tools/lean-audit.sh output (expect only existing AnthologyIndex sorryAx failures); bounded checks; CI; not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the existing normaliser model; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; CI expected red only on existing index sorrys; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose if touched.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
