# #138: merge main (writer brief)

PR #138, branch m3/app-shell, head 4e8949e. It is CONFLICTING with main since #116 (task-line editing) merged, so CI cannot run. Work in your own worktree from origin/m3/app-shell. Scratch prefix wC15-.

Do:
1. Merge origin/main into m3/app-shell with a merge commit; no rebase, no force-push. Resolve conflicts so both behaviours survive.

   A trial merge by a reviewer (scratch: /private/tmp/claude-501/s/421203994506/scratchpad/rv145-merge) found these:
   - `use crate::list_editing::enter;` in editor_view.rs, with `on_enter` calling `enter(&mut self.note.state())` in place of the old `insert_newline_with_edits` path.
   - lib.rs gains `pub mod list_editing; pub mod task_line;` and exports ToggleBulletLine and ToggleTaskLine.
   - A compile error not flagged as a conflict: `self.vim.settle_normal_caret(&mut self.state)` must become `&mut self.note.state()`.

   Find and fix any other `self.state` uses that #116 added. Every #116 edit path (⌘L, ⇧⌘L, Vim `<Space>tl` / `<Space>tb`, Enter list continuation) must go through `NoteView`, and must call `catch_up_with_other_views()` first so the guard test still passes.
2. Prove nothing from either side regressed:
   - #116's tests, including the ignored Lean differentials `task_line_lean` and `recorded_readings_match_the_production_reader`;
   - #138's tests, including window_close, workspace_model and note_views.
   Add one test for #116 behaviour in a split: ⌘L in one view of a note shows in the other view, and the other view's caret is carried.
3. `cargo test --workspace`, including `--ignored` for the two Lean differentials, plus clippy and fmt, all pass locally. Push, then run one `gh run watch`. CI must be green.
4. Note the merge and the resolution in the PR body in one sentence.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
