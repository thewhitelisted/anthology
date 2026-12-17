You are a fresh writer on PR #106 (thewhitelisted/anthology, Draft, branch m1/index-model, head 0d7e1f5, CI green). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA8-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wA8-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, `gh pr view 106`, `git show 0d7e1f5` (round 6: batches hold gone set paths like rechecks; topmost-only holding; SplitRenameMoves; UnseenMoveIsRemoved; merge gate in tools/lean-audit.sh --merge-gate and ci.yml). Reuse the bounded checker /private/tmp/claude-501/s/421203994506/scratchpad/wA7-lean (Check.lean, mut.sh).

Owner decisions (2026-12-15):
1. Merge gate trigger: relax the house rule in tools/check-house-rules/src/workflow.rs (TRIGGERS) to allow exactly `pull_request: types: [opened, synchronize, reopened, ready_for_review]` and nothing looser (any other types list or filter still fails). Add that trigger to .github/workflows/ci.yml so marking a Draft ready reruns CI and the --merge-gate step runs automatically. House-rules tests: the exact list passes; a list missing any of the four, an extra type, or any other filter fails (show each test can fail).
2. Reverse split rename (batch naming new path Work/ arrives before the batch naming old path Projects/): match a gone/held set path by recorded inode and kind against locked paths already in the set, so split batches work in either order; notes move as renames, stay stale, nothing removed. Also pin:
   a. Hard links: only match a destination locked path that has no cached entries of its own (exclude destinations whose shadow already holds entries), so deleting one hard link never clobbers an already-indexed sibling. Pin a scenario where it must NOT match, and state what happens instead (plain removal at the next recheck).
   b. Locked subfolders: when Projects/ matches an already-seen Work/, set paths under Projects/ (e.g. Projects/Sub/) move to Work/Sub/ with it, exactly as in the forward split rename.
   State with exact equalities (extend SplitRenameMoves or add ReverseSplitRenameMoves); wrong models: today's behaviour (removes at the next recheck), matches a destination that has cached entries, leaves nested set paths behind. Witnesses for every hypothesis. Check consistency with N1 (pending moves onto a locked path already in the set).

STAGE 1 for the Lean (no Rust). Bounded checks over all seeds plus a mutation run of every flag; lake build; tools/lean-audit.sh exit 0; cargo run -p check-house-rules exit 0; cargo test -p check-house-rules. Update the PR body "Open for the owner" paragraph (prose). Push, watch CI once (rerun once on a runner cancel), stop, report. Report ends with an "Owner case list" for every statement changed or added this round (and a one-line pointer that the rest is unchanged from round 6), every new pinned scenario with inputs and results, and every new wrong model and the statement it fails.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every statement has a wrong model that fails it while the correct model satisfies it.
3. Reuse the existing normaliser model; never write a second one.
4. Each test shown able to fail.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on a cancel with no steps; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. tests/fixtures/showcase.md only gains cases.
9. Report: head sha; changes; wrong models; witnesses; build/audit/house-rules; bounded checks; CI; not verified; open decisions; Owner case list.
