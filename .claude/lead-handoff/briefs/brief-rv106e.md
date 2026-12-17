You are an independent reviewer of a Lean stage-1 commit on PR #106 (thewhitelisted/anthology, branch m1/index-model, head 4f5ad43). Never edit the repo. Work in your own copy: `git -C /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree worktree add --detach /private/tmp/claude-501/s/421203994506/scratchpad/rv106e-src 4f5ad43` (or `git archive 4f5ad43` into it if the guard blocks worktree add; copy the .lake cache from wA-worktree) (remove it when done). Scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/rv106e-*. Run lake via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md first.

Scope: commits 4c8240c and 4f5ad43 (`git diff 4c8240c^ 4f5ad43 -- lean/`): lean/AnthologyWatch/LockModel.lean, LockSpec.lean, LockWitnesses.lean, LockWrong.lean. It models a persistent set of unreadable (locked) folders in the watcher. Owner-decided behaviour:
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

This is round 2. Round 1 found: recheck only pinned the head of the set; nested locked paths excluded; revive events unpinned. The writer replaced RecheckRevives/RecheckDropsGone with RecheckFrees + RecheckEvents, added BatchFreesLikeRecheck, and extended the set to unreadable files (owner decision: a single unreadable note is handled exactly like a locked folder). Check those fixes hold, then rule on the writer's three open points with a concrete recommendation each:
1. Revived-region events are pinned only as names-only plus replay-to-kinds; a model dropping a `changed` for a re-read file (same kind, new stamp) passes. Should a per-file changed iff be added? (Lead's prior: yes, unless you show replay already forces it.)
2. "Widened batch" read as batch + gone touched + back rescanned, excluding doubted-link `widen`. Correct?
3. The deletion iff assumes no inode under a deleted freed path reappears under a present freed path (else the normaliser reports a rename). Acceptable, or should a statement pin the rename case instead?
Also attempt your own wrong models against all ten statements, especially ones that pass every statement but break owner rules (a)–(c) or the single-file rule.
