# #138: guard the close button and ⌘Q (writer brief)

PR #138, branch m3/app-shell, head 0b79189. Work in your own worktree from origin/m3/app-shell. Scratch prefix wC14-.

Review blocker: nothing registers `window.on_window_should_close` (gpui 0.2.2 window.rs:4329), so the red close button drops dirty or conflicted buffers, and quit-on-last-window then ends the process. ⌘Q (`Quit`, editor_view.rs:139, main.rs:73) quits with no check.

Owner ruling (2026-12-16), option A:
- The red close button and ⌘Q refuse while any tab in the window, or in any window for ⌘Q, is unsaved or conflicted.
- The window stays open. Focus moves to the first such tab, which shows the usual refusal notice: mode-aware unsaved wording, or the conflict wording.
- A Save / Don't Save / Cancel prompt is deferred to #144.
- Reuse `Workspace::closing_tab`'s guard for every tab; do not write a second rule. "First" means focus order: the focused pane's tabs first, then panes left to right.

Do:
1. Make the decision a pure function over the workspace model, with unit tests for these cases:
   - all clean, which closes;
   - one unsaved, which refuses;
   - an unsaved note also held by another tab, which still refuses for a window close, because every tab goes;
   - conflicted;
   - several dirty tabs, where the first in focus order is chosen;
   - an empty window.
   Wire it to `on_window_should_close` and to Quit.
2. A gpui TestAppContext test of the window-close and Quit paths, if the harness allows. PR #145 added the gpui `test-support` dev-dependency on its branch, so you may add the same dev-dependency here.
3. Update the PR body, including the corrected "Verified" claim.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
