You are a fresh writer on PR #116 (thewhitelisted/anthology, branch m2/task-line-editing, head 6ab29ff, CI green). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree (already on the branch). Use CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB2-target and scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wB2-*. Run heavy builds through /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

PR #116 is task-line editing (⌘L toggle, Enter list continuation, outdent) with a Lean model in lean/AnthologyTaskLine/ (Spec.lean, Model.lean, Witnesses.lean, Theorems.lean) and Rust in crates/anthology-app (task_line / list_editing). Stage 1 statements were signed off; 18 are proved, 7 are not yet (PlainRoundTrip, ToggleTwiceStrips, SetKindShape, SelectionAlignment, SecondPressStrips, NoOpIffNothingEligible, ContinueUtf8). Read CLAUDE.md first.

The owner has just decided two changes (sign-off covers both statement updates):

1. Parser vs line-shape disagreement (~3.7% of lines, e.g. `foo\n* `, `foo\n    - bar`, `+ \n  [x] a`): if the line-shape reading sees a list marker but the CommonMark parser (anthology_parse) does not classify the line as a list item, the line is ineligible: ⌘L is a no-op on it and Enter inserts a plain newline. Never produce doubled markers.
2. Tabs in nested lists: the `wellFormed` parent rule must compare indentation by column, using CommonMark's 4-column tab stops, not by bytes. A tab-indented child then finds its parent and outdents to the parent marker's column.

Your job, in this order:

Stage 1 (stop after it). Update the Lean statements, wrong models and satisfiability witnesses for both changes. Statements are equalities pinning the result, not bounds. Each new case gets its own wrong model that fails for that case's reason (e.g. a model that trusts line shape over the parser and fails on `foo\n* `; a model that compares bytes and fails on a tab child; one that uses 8-column tabs). Witnesses for every hypothesis, including a tab case and each of the three disagreement examples. The eligibility input must come from the parser's own classification; do not write a second parser in Lean or Rust — if the model needs parser output, take it as the model's input the way existing statements do. Keep `sorry`-free builds by writing new unproved statements as Prop defs as the existing ones are. Push, then stop and report. Do not touch Rust in this stage. The lead will run an independent re-check before stage 2.

Report: head sha; every statement added or changed with its plain-language meaning; each wrong model and which statement it fails; witnesses; `lake build` and tools/lean-audit.sh output; CI; anything not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the existing parser/validators; never write a second one.
4. Tests (later stages) must each be shown able to fail; run `cargo test --workspace` locally before any push touching Rust.
5. Any owner-visible choice not settled above: stop and report, do not decide.
6. Never wait with `pgrep -f` or while/until polling loops. Run long jobs in the background and wait for their exit. One `gh run watch` per push. One `gh run rerun <id> --failed` on a "not acquired by Runner" cancel. Stop all background jobs before reporting.
7. House rules: zero code comments, no new .md files, commit format `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution lines, never `--no-verify`. If you touch the PR body keep it ~20 lines of prose, no lists/tables.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
