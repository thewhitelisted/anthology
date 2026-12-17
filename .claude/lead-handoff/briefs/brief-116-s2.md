You are a fresh writer on PR #116 (thewhitelisted/anthology, branch m2/task-line-editing, head 1a1eb84, CI green). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB9-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wB9-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, SPEC.md:75-76, `gh pr view 116`, lean/AnthologyTaskLine/*.lean, and the Rust in crates/anthology-app (task_line.rs, list_editing.rs, editor glue) and its tests (list_editing.rs, lean diff harness). The parser probe used to record readings is /private/tmp/claude-501/s/421203994506/scratchpad/wB7-probe.

The owner SIGNED OFF all stage-1 statements at 865ff89 plus the examples-only commit 1a1eb84 (2026-12-15). Do stage 2, then stage 3.

Stage 2 (Rust), matching Model.lean's .correct policy exactly:
- ⌘L/⇧⌘L: multi-line set presses judged top to bottom against the working document; a line converts only if the parser reads the candidate line in the candidate document as a list item holding prose at the same quote depth (the guard), and only if eligible (not verbatim/heading/rule/unparsed marker/blank/numbered); strip presses judged on the original document; caret computed from the caret line's reading at its turn; undo 0 for no-op else 1. No state between presses. Reuse anthology_parse for every reading; never write a second parser.
- ↩: quoted text with only whitespace between the prefix and caret → prefix line above, line kept; otherwise split and drop leading whitespace from the moved half; parser-rejected markers → plain split (quoted: quoted-text path); tab columns with 4-wide stops for parent/outdent.
- Protocol.lean: remove the shim; RETURN and TOGGLE run .correct; TOGGLE must receive the parser readings of every candidate document the press consults (design a protocol where Rust supplies readings on demand or precomputes the visited set), so the Rust-Lean differential test exercises the guard, sequential judging and quoted Enter. Extend the differential generator to multi-line documents with outlines (tabs, 2 and 4 spaces), quotes, setext-like lines, HTML, frontmatter, empty bullets.
- Add a test that regenerates every Recorded.lean reading from the production list_editing.rs glue and asserts equality (so the probe and production agree).
- Property-test the parser hypotheses on generated documents in Rust: weakened ItemVerdictLooksUp, AcceptedConversionKeepsAbove, SetsAgainOnlyBelowSetext.
- Rust test that no state carries between presses.
- Every pinned Lean example has a Rust test. Show each new test can fail (mutations). cargo test --workspace, clippy -D warnings, fmt, cargo run -p check-house-rules (exit codes).
- SPEC.md wording (lead decision, matching the signed-off model): add one sentence that when the setext exception fires, the next press is a set press for the whole selection (only the skipped lines get the kind, nothing is stripped); and say "run of non-blank lines" instead of "same paragraph". No other SPEC change.
Push and watch CI once (rerun once on runner cancel). Then:
Stage 3: prove all 15 stated-only policy statements for .correct (PlainRoundTrip, ToggleTwiceStrips, SetKindShape, QuotePrefixKept, IneligibleUntouched, SelectionAlignment, SecondPressStrips, StripThenSetRestores, ConvertedLinesAreProseItems, NoOpIffNothingEligible, ContinueUnparsedMarker, ContinueQuotedUnparsedMarker, WellFormedParent, ContinueUtf8, ToggleCaret), converting each Prop def into a proved theorem with the statement text unchanged. tools/lean-audit.sh exit 0 (only propext, Classical.choice, Quot.sound); no sorry, no native_decide. If a proof shows a statement false, STOP and report the counterexample; never change a signed-off statement. Then mark the PR ready for review and stop.

Checklist (mandatory):
1. Stage order: Rust only against the signed-off statements; no new decision logic without statements.
2. Equalities, not bounds.
3. Reuse the parser; never write a second one.
4. Each test shown able to fail; run `cargo test --workspace` locally before pushing.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose with required sections, updated for stages 2–3.
8. tests/fixtures/showcase.md only gains cases.
9. Report: head sha; what's built; tests with fail-first and mutation evidence; differential coverage; proofs and audit; CI; not verified; open decisions.
