You are an independent light reviewer of the new commits on PR #145 (thewhitelisted/anthology, base m3/app-shell, branch m4/vim-key-routing), head e17744270862ec99a8103d7c479ae2091289de00. Review the commits after 34cf05b: 582e9fb (merge of m3/app-shell, which brings in main and #116), 730856b, c235ca8 and e177442. Never edit the repo, commit or push. Read `git diff 34cf05b e177442`, `git show --cc 582e9fb`, `gh pr view 145`, and the brief /private/tmp/claude-501/s/421203994506/scratchpad/brief-145-fix.md.
Scratch copy: `git archive e177442` into /private/tmp/claude-501/s/421203994506/scratchpad/rv145b-src. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv145b-target. Run heavy builds through /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Owner rulings:
- 6A: with Vim on, Insert-mode Tab (including over a selection) inserts the same four spaces as with Vim off, through Vim, so that `.` repeats it.
- 7A: arrows, Home, End and Delete stay on the editor.

Check:
- The merge keeps both sides. `on_enter` runs the routing guard first and then list continuation. List continuation works in Vim Insert, and Insert-mode Enter with `.` still works.
- `INDENT` is the only indent literal. The engine change in the anthology-vim crate (`engine.rs`, Insert Tab types INDENT) is pure engine logic. Is it covered by any Lean statement or differential? If not, say whether this needs Lean statements under CLAUDE.md, since it changes what a key types rather than adding a decision.
- The IME test kills the mutant.
- What Shift-Tab does over a selection: with Vim off, with Vim on in Insert, and with Vim on in Normal. The writer flags that Shift-Tab over an Insert selection now types four spaces. Report exactly what happens with Vim off, so the owner can choose to match it.
- Spot-check one mutation.
- House rules: zero comments, commit format, noreply email, no attribution, PR body about 20 lines.

Run cargo fmt --check, clippy --workspace --all-targets -D warnings and cargo test -p anthology-app -p anthology-vim. Never wait with pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, Shift-Tab behaviour table, notes, not verified.
