You are a fresh writer on issue #130 (thewhitelisted/anthology): bundle Source Serif 4 as the body font. Read `gh issue view 130` and CLAUDE.md. Create a worktree from origin/main (now includes #128, merge 87adfe9): `git -C /Users/christopherlee/Documents/projects/anthology worktree add -b m3/source-serif /private/tmp/claude-501/s/421203994506/scratchpad/wC5-worktree origin/main`. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC5-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wC5-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Owner decisions: bundle Source Serif 4 as tokens.json and DESIGN.md specify, replacing the system Iowan Old Style fallback. Ship roman, italic, semibold, semibold italic (if headings can be italic), bold and bold italic. Headings use true Semibold so `# Title **bold**` shows visibly heavier bold. Include the SIL OFL licence text alongside the fonts in a way the house rules allow (check tools/check-house-rules for what files are permitted; a plain OFL.txt licence file is not a .md doc; if the rules forbid it, stop and report). Load faces through GPUI with no synthesis. Update crates/anthology-app/tests/body_font_faces.rs to assert every face comes from the bundled family; show the test fails before the change. Verify heading and body line metrics on tests/fixtures/showcase.md: compare line heights/baselines before and after (layout tests and a screenshot of the app running `cargo run -p anthology-app -- tests/fixtures/showcase.md`), report any change in line height or reflow, and stop to report if metrics shift in a way DESIGN.md does not already specify.

Font source: download only the official Adobe release (github.com/adobe-fonts/source-serif releases), static OTF or TTF desktop faces; record version and SHA-256 in your report. Keep the bundle small: only the faces needed, no variable/webfont extras unless smaller and supported.

One behaviour: fonts only. No other UI changes. Open a PR, ~20 lines of prose body, no lists/tables. Run `cargo test --workspace` locally before pushing.

Report: PR number, head sha; what's built; font version, file sizes, hashes, licence placement; tests with fail-first evidence; metrics comparison and screenshot path; CI; not verified; open decisions.

Checklist (mandatory):
1. Any new pure decision logic: stop for Lean statements first.
2. Equalities, not bounds, in any new statements.
3. Reuse existing layout/classifier code; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before pushing.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs (including the app) before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. tests/fixtures/showcase.md only gains cases.
9. Report shape above.
