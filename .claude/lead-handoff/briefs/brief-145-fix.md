# #145: review fixes (writer brief)

PR #145, base m3/app-shell, branch m4/vim-key-routing, head 34cf05b. Work in your own worktree from origin/m4/vim-key-routing. Scratch prefix wB13-.

First merge origin/m3/app-shell into the branch, because #138 gained commits. Resolve any conflicts and keep the base set to m3/app-shell.

Owner rulings (2026-12-16):
- 6A: with Vim on, Tab in Insert mode, including over a selection, inserts four spaces, exactly as with Vim off. Today it types a literal `\t` (`over_selection` maps `KeyCode::Tab` to "\t", vim_host.rs:577), and the engine's Insert Tab also types `\t`. Make Insert Tab insert the same text the editor's own Tab inserts, through Vim, so dot-repeat records it. Reuse the editor's indent text; do not hard-code a second "    ". Replace mode is unchanged (Tab is a no-op there, per #146).
- 7A: arrows, Home, End and Delete stay on their editor bindings in Normal and Visual until #146. That is already the case; state it in Decisions & Risks.

Review fixes:
1. Add a test of the IME guard. The reviewer's recipe: open with Vim on and text "ab\n", press `R`, call `replace_and_mark_text_in_range(None, "k", None, window, cx)` on the editor inside `cx.update`, then press enter. With the guard the result is "k\nab\n"; with the mutant (`routes_to_vim` replaced by the bare predicate) it is "kab\n". Show the mutant fails it.
2. Update the existing Tab test, and add a test for Tab over a selection.
3. Disclose every behaviour change the owner can see in Decisions & Risks:
   - Normal, Visual and Operator-pending Enter, Tab and Backspace become no-ops;
   - Replace-mode Enter and Tab become no-ops;
   - Insert Tab inserts four spaces;
   - command-line and search keys now work.
   Point to #146 for the engine gaps.
4. The trial merge with main (#116) showed what will be needed when this lands:
   - `use crate::list_editing::enter;` and `enter(&mut self.note.state())` below the routing guard in `on_enter`;
   - `settle_normal_caret(&mut self.note.state())` at about editor_view.rs:615;
   - `pub mod list_editing; pub mod task_line;` plus the exports in lib.rs.
   Do not merge main now. Note these in the PR body for whoever lands #138 and #145 onto main.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
