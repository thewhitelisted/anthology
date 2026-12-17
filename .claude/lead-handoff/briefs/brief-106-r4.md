You are a fresh writer on PR #106 (thewhitelisted/anthology, Draft, branch m1/index-model, head efbf45a). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA5-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wA5-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, then `git show efbf45a` (lean/AnthologyWatch/Lock*.lean: LockedRename / LockedRenameMoves / MovedRefreshesOnUnlock / OldPathIsFree, movesOf, NoLockedMove). Reuse the bounded checker at /private/tmp/claude-501/s/421203994506/scratchpad/wA4-lean/Check.lean and mut.sh.

Owner decisions (2026-12-15):
1. Lock and rename before the watcher notices: the rename rule also applies when the old path was NOT yet in the unreadable set. If a readable folder or file (present in the shadow with a recorded inode and kind) vanishes and, in the same batch, exactly one newly found locked path has that same inode and kind (topmost only), its shadow entries move there, stay stale, are sent as renames (no removals), and the set gains the new path. On unlock they refresh as changed. Generalise LockedRename/LockedRenameMoves (or add a sibling statement) with exact equalities; wrong model: the current set-paths-only rule, failing on "lock Projects/ then rename to Work/ with no batch in between"; witness for that scenario, including a folder and a file.
2. Hard-linked notes inside a moved locked folder: accepted as removed + created, matching the plain watcher's readable rename. Keep the distinct-inode hypothesis, and add one pinned example showing the removed+created result so the behaviour is stated, not just excluded.
Other statements stay. STAGE 1 ONLY, no Rust. Witnesses, bounded checks, lake build, tools/lean-audit.sh (expect only the existing AnthologyIndex sorryAx). Update the PR body's "Open for the owner" paragraph for these two decisions (prose). Push, stop, report. An independent review of rounds 3 and 4 follows, then owner sign-off.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the existing parser/normaliser/classifier; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose.
8. tests/fixtures/showcase.md only gains cases.
9. Report: head sha; what changed; tests/wrong models with fail-first evidence; build/audit output; CI; not verified; open decisions.
