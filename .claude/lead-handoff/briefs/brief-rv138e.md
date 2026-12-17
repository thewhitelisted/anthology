You are an independent light reviewer of one commit on PR #138 (thewhitelisted/anthology, branch m3/app-shell): d93fb779b9e742d7c54b583e6a4a253677d3e350, on top of 1b9b2d9. The commit changes only crates/anthology-app/tests/note_views.rs and the PR body. Never edit the repo, commit or push. Read `git show d93fb77` and `gh pr view 138`. Brief: /private/tmp/claude-501/s/421203994506/scratchpad/brief-138-guardtest.md.

Scratch copy: `git archive d93fb77` into /private/tmp/claude-501/s/421203994506/scratchpad/rv138e-src. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv138e-target. Use /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Check:
- The reviewer's mutation now fails: in `on_enter`, bind `let entered = enter(&mut self.note.state());` before `self.catch_up_with_other_views();`. Do the same for `run_command`.
- The `set_enabled` / `drag` exemption is truly caret-only (vim_host.rs:138, mouse_selection.rs:130).
- The hand-written list of text-changing methods covers every `&mut self` method of EditorState that changes text. List any it misses.
- The PR body is about 20 lines, and names Dock quit, logout, restart and shutdown with #149.
- House rules.

Run `cargo test -p anthology-app --test note_views`, clippy and fmt. Never use pgrep -f or while/until loops.

Report: verdict (APPROVE / CHANGES), blockers, notes.
