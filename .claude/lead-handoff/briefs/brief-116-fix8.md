# #116: close the differential gap (writer brief)

Repo thewhitelisted/anthology, PR #116, head 07d29220dd102e4ec75a4850a887ec34aeef0466. Worktree /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree (yours alone); CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB10-target; scratch prefix wB10-. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Review blocker. When Lean reads a document Rust never sent, recordParser falls back to `v` (verbatim) or `i` (prose item with quoteLen 0). On a quoted line both fallbacks reject, so the differential cannot see Rust wrongly rejecting a quoted conversion. The reviewer's mutant shows this: in convert_at, after the effective_shape line, `if line.quote_len > 0 && line.text.contains(&b'\t') { return None; }`. That stops `> a\tb` from becoming `> - [ ] a\tb`, and every test still passed, including the ignored Lean differential. Mutant copy: /private/tmp/claude-501/s/421203994506/scratchpad/rv116i-mut.

## Do
1. Close the gap in the harness, not the model. Lean answers MISS on any lookup of a document Rust did not send, and the Rust side treats MISS as a test failure naming the document. Rust must therefore send every document the Lean `.correct` run reads, so make Rust record the candidate documents its press would judge even where it short-circuits. If that is impossible without changing production behaviour, stop and report. If MISS cannot work, use the reviewer's alternative: the `i` fallback takes the head record's quoteLen and quoteOuterLen.
2. Show the gap is closed: the reviewer's mutant above is now killed by the differential. Also add quoted lines with tabs (`> a\tb`, `> \tfoo`, `>\tfoo`) to the differential atoms, and add a Rust test pinning `> a\tb` → `> - [ ] a\tb`. Do not edit Spec.lean, which is owner-signed.
3. Rerun your M0–M11 mutations plus the reviewer's mutant, and report which test kills each.
4. In list_editing.rs `readings`, replace the panicking slice `texts[parent_line][parent_quote..parent_col]` with a `.get(..)` that keeps behaviour.
5. Fix the PR body sentence that claims an unsent document would show as a mismatch; state the protocol as it now is.

## Standard checklist
- Signed statements are untouched. A failing signed statement is a stop.
- Equalities, not bounds. Reuse the parser; never write a second one.
- Every new test shown able to fail. Run `cargo test --workspace` locally before pushing.
- Stop on owner-visible choices.
- No `pgrep -f` or while/until polling. One `gh run watch` per push. One `gh run rerun --failed` on a runner-acquisition cancel. Stop background jobs before reporting.
- Zero comments, no new .md files, commit format `<type>(<scope>): <lowercase>` ≤72 chars, noreply email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, new commits only.
- `tests/fixtures/showcase.md` only gains cases.

## Report
Head sha; what changed; mutation table; tests with fail-first evidence; CI; not verified; open decisions.
