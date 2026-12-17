You are an independent reviewer of PR #145 (thewhitelisted/anthology), which fixes issue #142. It is stacked on PR #138: base m3/app-shell, branch m4/vim-key-routing, head 34cf05b847d1c769185c6c5ea3e56d2974e711ca, commits 7f35a66 and 34cf05b. Never edit the repo, commit or push. Read `gh pr view 145`, `gh pr diff 145`, issue #142 and the writer's brief /private/tmp/claude-501/s/421203994506/scratchpad/brief-142.md.

Scratch copy: `git archive 34cf05b` into /private/tmp/claude-501/s/421203994506/scratchpad/rv145-src. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv145-target. Heavy builds go through /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that it is correct and complete:
- `routes_to_vim` and `passed_on_to_vim` use the one existing predicate and no second rule. `cx.propagate()` really reaches `on_key_down` exactly once, with no double handling. Check:
  - Esc;
  - IME composition, where `marked_range` is set (an IME candidate Enter must not run a command);
  - a dead key;
  - a key repeat.
- The gpui `test-support` dev-dependency stays out of release builds. The tests really dispatch through the keymap, and each is shown able to fail; spot-check two mutations of your own. The surviving mutant (predicate replaced with `vim.is_enabled()`) shows that the IME guard is untested. Say whether a test is feasible.
- Behaviour changes the owner can see: Normal, Visual and Operator-pending Enter, Tab and Backspace become no-ops, and so do Replace-mode Enter and Tab. List anything else that changed.
- Vim off behaves exactly as before.
- The future merge with main, where #116 continues lists on Vim-Insert Enter inside `VimHost::step`: do a trial merge of origin/main into a scratch copy of the branch, without pushing, and confirm list continuation in Vim Insert works after it. If the merge conflicts, describe the resolution.
- House rules: zero comments, commit format, noreply email, no attribution, and a PR body of about 20 lines with the three sections, closing #142.

Run cargo fmt --check, clippy --workspace --all-targets -D warnings and cargo test -p anthology-app. Never wait with pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, owner-visible changes, notes, not verified.
