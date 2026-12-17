You are a fresh writer on issue #131 (thewhitelisted/anthology): double-click inside emphasis selects the word without its delimiters. Read `gh issue view 131`, CLAUDE.md, and #119's merged work (lean/AnthologyVim, `WordAtIsClickRun` and related click statements; crates/anthology-app/tests/multi_click.rs). Create a worktree from origin/main (includes #134): `git -C /Users/christopherlee/Documents/projects/anthology worktree add -b m3/emphasis-word /private/tmp/claude-501/s/421203994506/scratchpad/wC6-worktree origin/main`; if worktree isolation blocks that, create branch m3/emphasis-word from origin/main inside your own assigned worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC6-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wC6-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Owner rule: double-clicking inside `_italic_` selects `italic` only, matching `*italic*`, so replacing or copying a word in live preview doesn't strip formatting or copy hidden delimiters. Scoped to emphasis delimiters: `snake_case` still selects as one word under #119's rule (letters, digits, `_`). The rule takes the parser's emphasis spans as input; never re-detect delimiters.

Scenarios to cover with pinned results (you state them; stop and report any where the right answer is not obvious from the rule):
- `_italic_` click on any letter → `italic`; `__bold__` → `bold`; `___both___` → `both`.
- `_two words_` click on `two` → `two`.
- `snake_case` and `foo_bar_baz` (not emphasis under CommonMark) → whole identifier.
- `_snake_case_` (emphasis containing an identifier) → `snake_case`.
- Click on a delimiter itself, and on the edge characters.
- Emphasis inside a link label, a heading, a quote, a task line.
- Drag and Shift-click extension by words (the #119 rules) use the same word boundaries.

Owner-visible questions to stop on, not decide: whether Vim `iw`/`w`/`e` motions or Vim double-click (enters v) should also change. If the Lean word rule is shared with Vim motions, keep Vim motions unchanged and report; apply the new rule to mouse word selection (Insert and Vim double-click entering v) only if that is clearly the issue's scope, otherwise stop and ask.

STAGE 1 FIRST, then STOP: Lean statement(s) in lean/AnthologyVim (or beside it) with the parser's emphasis delimiter spans as model input; equalities pinning the selected range; wrong models: (i) keeps delimiters, (ii) splits `snake_case`, (iii) re-detects underscores without the parser spans (fails on `snake_case` or `_snake_case_`), (iv) any boundary case you find; satisfiability witnesses for every hypothesis; bounded #eval checks; lake build and tools/lean-audit.sh. Open a Draft PR with the statements, push, and stop and report. No Rust until the lead's review and the owner's sign-off.

Report: PR number, head sha; each statement with plain meaning; each wrong model and the statement it fails; witnesses; scenario table with pinned results; build/audit output; CI; not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the parser's emphasis spans and the existing word classifier; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose with the required `## What & Why`, `## Decisions & Risks`, `## Verified` sections.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
