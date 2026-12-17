# #142: route Enter, Tab and Backspace to Vim (writer brief)

Repo thewhitelisted/anthology. Read issue #142 (`gh issue view 142`), CLAUDE.md, SPEC.md (Vim section) and DESIGN.md. Stack this on PR #138:
- Make a worktree from origin/m3/app-shell (head 0b79189 or later) at /private/tmp/claude-501/s/421203994506/scratchpad/wB11-worktree.
- Branch m4/vim-key-routing, and open the PR with base m3/app-shell.
- CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB11-target; scratch prefix wB11-.
- Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

## Bug
gpui dispatches key bindings before key-down listeners (gpui-0.2.2 window.rs `dispatch_key_event`: bindings, then `finish_dispatch_key_event`, then key_down). `editor_view.rs` binds `enter`, `tab` and `backspace` to actions (`on_enter`, `on_tab`, `on_backspace`), which edit the buffer directly. So `on_key_down` never sees these keys. As a result:
- Enter after `:w` inserts a newline instead of running the command;
- Backspace and Tab on the command line and in search edit the note;
- in Insert mode these keys bypass Vim, so `.` does not replay them.

## Do
1. Every action handler for a key that `VimHost::should_route_to_vim_key_down` would route to Vim hands that key to Vim, through the same path `on_key_down` uses, instead of editing the buffer. Reuse that predicate; do not write a second routing rule. Check the other bound keys too: arrows, delete and any key the predicate routes. Fix every one where the same bug applies, and list them.
2. With Vim off, behaviour is unchanged.
3. Insert mode: Enter, Tab and Backspace go through Vim, so dot-repeat records them. If this changes what Enter does in Insert mode on a list or quote line (#116's list continuation), keep #116's behaviour. Stop and report if the two conflict.
4. Tests that go through the binding path, not the engine directly. Dispatch the real keystroke through gpui if the crate can (check for a gpui test context). Otherwise, test the handler function the action calls, and say so. Cover:
   - `:w` + Enter saves;
   - `:q` + Enter closes through the workspace guard;
   - Backspace on the command line edits the command;
   - Tab in search;
   - Insert-mode Enter plus `.` repeats;
   - Vim off: Enter inserts a newline.
   Show each one failing on the current code.
5. Run the app with `try-pr.sh <your PR number> --vim` (/Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/try-pr.sh). Screenshot `:w` working and `:q` closing a clean tab. Stop every app process you start, and never save fixture files.

## Standard checklist
1. No new pure decision logic without Lean statements first. Key routing reuses the existing predicate.
2. Equalities, not bounds.
3. Reuse existing helpers.
4. Every new test shown able to fail; run `cargo test --workspace` locally before pushing.
5. Stop on any owner-visible choice this brief does not settle.
6. No `pgrep -f` and no while/until polling. One `gh run watch` per push, and one `gh run rerun --failed` on a runner cancel. Stop background jobs before reporting.
7. Zero comments, no new .md files. Commit format `<type>(<scope>): <lowercase>`, at most 72 chars. Noreply email 53957527+thewhitelisted@users.noreply.github.com. No attribution, never `--no-verify`. PR body about 20 lines with `## What & Why`, `## Decisions & Risks`, `## Verified`, closing #142.
8. `tests/fixtures/showcase.md` only gains cases.

## Report
- Head sha and PR number.
- A "Try it" list: the try-pr.sh line and exact keys, with Vim on and off.
- Which keys were affected and fixed.
- Tests, with fail-first evidence.
- CI.
- Screenshots.
- Anything not verified.
- Open decisions.
