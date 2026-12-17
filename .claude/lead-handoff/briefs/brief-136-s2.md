You are a fresh writer on Draft PR #136 (thewhitelisted/anthology, branch m3/emphasis-word, head f20b885), issue #131: double-click inside emphasis selects the word without delimiters. Check the branch out in your own assigned worktree (`git fetch origin m3/emphasis-word && git checkout -B m3/emphasis-word origin/m3/emphasis-word`). CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC8-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wC8-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, `gh pr view 136` (body records owner decisions), and lean/AnthologyVim/EmphasisWord*.lean.

The owner SIGNED OFF the stage-1 statements at f20b885 (2026-12-15). Do stage 2 now, then stage 3.

Stage 2 (Rust): implement the rule in the app's mouse word selection (crates/anthology-app/src/mouse_selection.rs:241-255 unit_range → Content::word_at path), used by Insert double-click and Vim double-click entering v; drag and Shift-click extension use the same boundaries. Keyboard motions iw/w/e unchanged. Take spans from anthology_parse, keeping only Emphasis and Strong; mask delimiter clusters (cluster start byte inside [span.start, content.start) or [content.end, span.end)) as the #119 Other class; do not assume span edges are grapheme boundaries. Differential-test against the Lean model from the start through the existing Rust-Lean harness (crates/anthology-vim/tests/lean_diff.rs pattern), driving the model with real parser spans and the real #119 classifier facts, over generated documents including non-ASCII, combining marks, emoji, nested emphasis, links, code spans, and multi-line paragraphs. Required Rust tests: every pinned Lean scenario; the reviewer case `_́x_` (underscore with combining accent: click 0 → 0..3, click 3 → 3..4, clicks 1,2 → none, also add to the Lean scenarios); `> _two\n> words_` and a multi-line list item (non-contiguous offsets); Vim double-click and Insert double-click agree; `viw` inside `_italic_` unchanged. Add `_italic_`, `_snake_case_`, `snake_case` to tests/fixtures/showcase.md if absent. Run cargo test --workspace, clippy -D warnings, fmt. Mutation-check the new Rust (hand mutations are fine) and report each.

Stage 3: prove emphasis_word_is_click_run and emphasis_word_without_spans_is_word_at; tools/lean-audit.sh clean (only propext, Classical.choice, Quot.sound); remove set_option warn.sorry. Then mark the PR ready for review and stop. If a proof shows a statement false, stop and report; do not change a signed-off statement.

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
