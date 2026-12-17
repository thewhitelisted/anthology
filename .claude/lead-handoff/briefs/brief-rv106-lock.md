You are an independent reviewer of a Lean stage-1 commit on PR #106 (thewhitelisted/anthology, branch m1/index-model, head 4c8240c). Never edit the repo. Work in your own copy: `git -C /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree worktree add --detach /private/tmp/claude-501/s/421203994506/scratchpad/rv106d-src 4c8240c` (remove it when done). Scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/rv106d-*. Run lake via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md first.

Scope: commit 4c8240c only (`git show 4c8240c`): lean/AnthologyWatch/LockModel.lean, LockSpec.lean, LockWitnesses.lean, LockWrong.lean. It models a persistent set of unreadable (locked) folders in the watcher. Owner-decided behaviour:
(a) while a folder is unreadable its notes stay stale across any unrelated edits and batches;
(b) after unlock its notes refresh within ~5 s via a recheck timer that runs only while the set is non-empty;
(c) if the locked folder is deleted, its notes leave the index at the next recheck.
Every batch reports the whole set. Own writes (announce_write/announce_stopped ordering) must still compose.

Try to refute that the statements are correct and complete. In particular:
1. Is each statement an equality pinning the result, not a bound? Could a plausibly wrong model satisfy all ten? Try to construct one (e.g. refresh on recheck but never remove a freed folder from the set; emit refresh for notes outside u; duplicate the set; arm the timer on a deleted-only set).
2. Are hypotheses so strong a statement is vacuous or only covers trivial cases (e.g. RecheckRevives requiring `rest` all still locked and no nesting — is multi-folder unlock, or nested locked folders, left unpinned)? Check each `sat_*` witness really satisfies all hypotheses jointly and is non-trivial.
3. Does each wrong model fail its statement for that case's reason, not incidentally?
4. Does the model reuse the existing normaliser (no second normaliser)? Does the frozen view correctly keep stale entries stale?
5. Are any statements likely false (so stage 3 would get stuck)? Writer flagged OwnThenRecheck's doubted-link widening and case-folded paths outside u.
6. Writer's open decisions: batches also probe set folders (unpinned); set holds folders while Rust records failing paths; frozen view hides chmod on the locked folder; set equality for unreadable. Say which need owner input and which are fine.
7. House rules: no comments, no sorry, no native_decide, audit shows only propext/Classical.choice/Quot.sound for AnthologyWatch.

Verify by running `lake build` and `tools/lean-audit.sh` yourself. Never wait with pgrep -f or while/until loops; stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with file:line and a concrete counter-model or witness, non-blocking notes, which open decisions need the owner, what you did not verify.
