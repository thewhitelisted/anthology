You are an independent light reviewer of PR #138 (thewhitelisted/anthology, branch m3/app-shell). Review the five commits from 2a2c5f9, which earlier reviews approved, to head 0b79189030c624b7a802ce53a3305f3d2ac8596a. Never edit the repo, commit or push. Read `git diff 2a2c5f9 0b79189` and `gh pr view 138`.

Scratch copy: `git archive 0b79189` into /private/tmp/claude-501/s/421203994506/scratchpad/rv138c-src. Set CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv138c-target. Run heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Owner rulings these commits implement:
- Quit the app when its last window closes.
- The unsaved-close refusal message depends on the mode. With Vim off it reads "Unsaved changes. Save with ⌘S". With Vim on it keeps the `:w`/`:q!` wording. It applies to ⌘W and `:q`.
- ⌘W refuses on a conflict banner exactly as `:q` does, even when another tab holds the note.
- One shared open-time helper decides whether a file is text: valid UTF-8 and no 0x00 in the first 8000 bytes. It runs on the bytes already read. Launch uses it. The core text loader, reload, scratch buffers and InvalidUtf8 are untouched.
- The catch-up guard test now sees `pub`/`pub(crate)` fns and any `_with_edits(` call.

Check:
- Each ruling is built exactly.
- No path discards unsaved edits without `:q!`: ⌘W, `:q`, `:wq`, window close button, quit on last window. Pay particular attention to whether quit on last window close can lose unsaved edits, for example the red close button on a window with a dirty tab.
- The conflict guard: does moving the conflict check out of `file.close` change any other caller?
- `is_text_file` boundaries at 7999/8000, and that launch reads the file once.
- The guard test's new fn splitting is sound.
- Spot-check two mutations.
- House rules: zero comments, commit format, noreply email, no attribution, PR body about 20 lines.

Run cargo fmt --check, clippy --workspace --all-targets -D warnings, and cargo test -p anthology-app. Never wait with pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, notes, not verified.
