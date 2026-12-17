You are a fresh writer on Draft PR #136 (thewhitelisted/anthology, branch m3/emphasis-word, head 9fd3856): Lean stage-1 statements for issue #131 (double-click inside emphasis selects the word without delimiters). The branch exists on origin; check it out in your own assigned worktree (`git fetch origin m3/emphasis-word && git checkout -B m3/emphasis-word origin/m3/emphasis-word`). CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC7-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wC7-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, `gh pr view 136`, `git show 9fd3856` (lean/AnthologyVim/EmphasisWord*.lean).

Owner decisions (2026-12-15): Vim double-click (entering v) changes along with Insert-mode double-click (same mouse path); keyboard motions iw/w/e stay unchanged. A delimiter next to punctuation joins it, consistent with `*` (`(_x_)` click on `_` gives `(_`). `__init__` in prose selects `init`; inside inline code it stays whole. Reveal after selection is fine.

Independent review asked for CHANGES. Fix:
BLOCKER. The parser bridge mixes char and byte offsets: EmphasisWordExamples.lean:25-31 `parserSpans` passes `scanInlines` (char indices over List Char) into `EmphasisSpan`, which the model reads as byte offsets (Rust maps to bytes in crates/anthology-parse/src/inline.rs:84-87). Probe: `parserSpans 0 "_é_ x"` gives 0..3 / 1..2; true bytes are 0..4 / 1..3; clicking é returns ⟨0,3⟩ instead of ⟨1,3⟩. All scenarios are ASCII with width-1 clusters, so this is unwitnessed. Fix: convert parserSpans from char to byte offsets (reuse the existing UTF-8 width facts; no second parser); add scenarios with real UTF-8 cluster widths at least `_é_`, `_🙂_`, `é_x_`, and a multi-codepoint grapheme next to `_` (e.g. `_é_`); add an eighth wrong model that masks by cluster index (`delimiterAt (lb.start + i)`) instead of `lb.start + widthBefore`, failing on those scenarios.
Non-blocking, do them too: pin `_a_ snake_case` (issue's named case; parser gives 0..3 / 1..2); add a statement that off-boundary clicks return none (or a `maskDelimitersWith_toBuffer` lemma statement); replace the big `#eval` at EmphasisWordWrong.lean:163 with `#guard`s; scope `set_option synthInstance.maxSize 4096` with `in` to the declarations that need it; rename `AnthologyVim.EmphasisPolicy` to avoid clashing with `AnthologyParse.Inline.EmphasisPolicy`; add a scenario pinning `` `__init__` `` (inline code) as whole.
Record for stage 2 (report only): Rust must filter to Emphasis/Strong spans; paragraphs continued under `> ` or list indentation have non-contiguous offsets, so stage 2 needs Rust tests for `> _two\n> words_` and a multi-line list item; Vim double-click shares mouse_selection.rs:241-255.

STAGE 1 ONLY. No Rust. Push, update the PR body's Decisions & Risks with the owner's decisions (~20 lines prose), stop, report. A re-check and owner sign-off follow.

Report: head sha; changes; each wrong model and what it fails; new scenarios with pinned byte results; build/audit output; CI; not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the parser's spans and the existing classifier; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; CI red only on the two stage-1 sorrys; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
