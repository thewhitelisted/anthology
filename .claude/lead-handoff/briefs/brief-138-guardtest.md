# #138: tighten the catch-up guard test (writer brief)

PR #138, branch m3/app-shell, head 1b9b2d9. Work in your own worktree from origin/m3/app-shell. Scratch prefix wC16-.

Review blocker. `paths_that_edit_before_catching_up` (crates/anthology-app/tests/note_views.rs:340) finds a function's first edit by `self.vim.notify_edited(`, `self.vim.step(` or `_with_edits(`. Since the merge with main, `on_enter` edits through `enter(&mut self.note.state())`, which none of those match, so a late catch-up in `on_enter` passes. `run_command`'s `.registry().execute(` was never matched either.

Do:
1. Make the guard treat any call that edits the note as an edit. That includes `enter(` and `.execute(` on the registry; better still, any `self.note.state()` call that edits. Prove it: the reviewer's mutation must now fail. In `on_enter`, bind `let entered = enter(&mut self.note.state());` and only then call `self.catch_up_with_other_views();`. Do the same check for `run_command`. Restore both afterwards.
2. In the PR body, add Dock quit, logout, restart and shutdown to the remaining-risk sentence. Issue #149 tracks them. Trim the body to about 20 lines of prose in the three sections.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
