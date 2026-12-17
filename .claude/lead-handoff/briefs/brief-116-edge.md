You are a fresh writer on PR #116 (thewhitelisted/anthology, branch m2/task-line-editing, head 8e34b67, CI green). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB3-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wB3-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, then `git show 8e34b67` (the previous stage-1 commit: `Line.parsedItem`, `unparsedMarker`, `ContinueUnparsedMarker`, `WellFormedParent`, wrong models in lean/AnthologyTaskLine/Wrong.lean).

Owner decided two more edge cases (signed off as behaviour; statements need re-check):
1. Quoted disagreement line (`> foo` then `> * `, parser does not call `> * ` an item): Enter treats it as quoted plain text, so the new line continues the quote with `> ` (same path as Enter on any quoted text). Extend `ContinueUnparsedMarker` (or add a sibling) to cover quoted lines with an exact equality, add a wrong model that drops the quote prefix and one that continues it as a list, plus witnesses.
2. ⌘L on a plain line whose converted result the parser would not read as a list item (e.g. `    bar` under `foo` would become `    - [ ] bar`; `  [x] a` in `+ \n  [x] a`): that line is ineligible, ⌘L no-ops on it. The toggle round-trip must hold: for every eligible line, after conversion the parser reads it as an item. Model the parser's verdict on the converted line as model input, like `parsedItem` (do not write a parser in Lean); e.g. a `convertsToItem` flag. Update `eligible`, `SecondPressStrips` (its `items` hypothesis should now follow from eligibility rather than be assumed where possible), `NoOpIffNothingEligible`, `IneligibleUntouched`, witnesses, and add a wrong model that converts such lines and fails for that reason.
Also note writer's previous point 3 (parent measured against the child's quote width when parent's own quote prefix differs): not owner-visible; leave as is and record it for stage 2's differential test.

STAGE 1 ONLY: Lean statements, wrong models, witnesses, audit. No Rust (the protocol shim may stay). Push, stop, report. The lead runs an independent re-check next.

Report: head sha; each statement added/changed with plain meaning; wrong models and which statement each fails; witnesses; lake build + tools/lean-audit.sh + `cargo run -p check-house-rules` output; bounded checks of unproved statements; CI; not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the parser/validators; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose if touched.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
