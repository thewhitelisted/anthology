# #138 fixes from owner rulings (writer brief)

Repo thewhitelisted/anthology, PR #138 (branch m3/app-shell, head f9a98df). Make a fresh worktree from origin/m3/app-shell at /private/tmp/claude-501/s/421203994506/scratchpad/wC11-worktree; CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC11-target; scratch prefix wC11-. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, DESIGN.md, tokens.json, the PR body, and the original brief /private/tmp/claude-501/s/421203994506/scratchpad/brief-skeleton.md.

## Owner rulings (2026-12-15), all binding
1. Keep per-pane tab strips forming the 40 px title bar. Verify, and fix if needed: the leftmost pane leaves clearance for the traffic-light buttons, and the bar keeps empty space that drags the window.
2. Tab titles drop a trailing `.md` only; any other extension is shown.
3–5, 10, 11: keep as built.
6. `:q` on the last tab leaves an empty vault window. Keep.
7. Add ⌘W: closes the active tab with the same unsaved guard as `:q`. On a window with no tabs, ⌘W closes the window (macOS convention).
8. Status bar column counts characters, 1-indexed: grapheme clusters, using the editor's existing grapheme helpers (no second segmentation rule). Line stays 1-indexed.
9. Keep notices in the status bar for now (issue #140 tracks placement).
12. Closing an unsaved tab (`:q` or ⌘W) is allowed whenever at least one other open tab, in any pane, still holds that note; refused only on the last open tab for that unsaved note. Same rule for both commands.
13. Word count stays out of #138 (issue #141).

Also fix any blocker in the review report at /private/tmp/claude-501/s/421203994506/scratchpad/rv138-report.md, if that file exists; list each one and how it was fixed.

## Constraints
- The close guard in 12 is a pure decision over the workspace model: put it in `workspace.rs` (or beside it) with unit tests for every case: last tab of the note, another tab in the same pane, another tab in another pane, clean note, empty window.
- Each new test shown able to fail by breaking its rule.
- Push to m3/app-shell (new commits, no force-push). Update the PR body's Decisions & Risks with the rulings in prose (~20 lines total).
- Run the app on tests/fixtures/vault/Welcome.md and take screenshots of the title bar (traffic lights) and status bar column on a line with accented or CJK text. Stop every app process you start; never save fixture files.

## Standard checklist
1. Stage 1 strictly before stage 2; any new pure decision logic beyond item 12's guard stops for statements first.
2. Equalities, not bounds.
3. Reuse existing helpers (graphemes, registry dirty rule); never write a second one.
4. Every new test shown able to fail; run `cargo test --workspace` locally before pushing.
5. Stop on any owner-visible choice this brief does not settle.
6. Never wait with `pgrep -f` or while/until polling; one `gh run watch` per push; one `gh run rerun --failed` on a runner-acquisition cancel; stop background jobs before reporting.
7. Zero comments, no new .md files, commit format `<type>(<scope>): <lowercase>` ≤72 chars, noreply email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. `tests/fixtures/showcase.md` only gains cases.

## Report
Head sha; a "Try it" list (the `.claude/lead-handoff/try-pr.sh 138 --vim` line and exact keys to press, normal and Vim); what changed per ruling and per review blocker; tests with fail-first evidence; CI; screenshot paths; not verified; open decisions.
