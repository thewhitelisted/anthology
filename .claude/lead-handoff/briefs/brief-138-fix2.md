# #138 second fix round (writer brief)

Repo thewhitelisted/anthology, PR #138, branch m3/app-shell, head 2a2c5f9 (or later if a re-review fix landed; check `gh pr view 138`). Work in your own worktree from origin/m3/app-shell; CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC12-target; scratch prefix wC12-. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read the PR body and /private/tmp/claude-501/s/421203994506/scratchpad/brief-138-fix.md for context. If /private/tmp/claude-501/s/421203994506/scratchpad/rv138b-report.md exists, fix every blocker in it too.

## Owner rulings (2026-12-15), binding
1. Quit the app when its last window closes (for now; revisit when a menu bar or vault picker lands).
2. Window drag: keep the native ~28 pt band; no gpui patch. Logged as #143.
3. The unsaved-close refusal message is mode-aware, for both ⌘W and `:q`: with Vim off, "Unsaved changes. Save with ⌘S"; with Vim on, keep the current `:w` / `:q!` wording. The owner saw the Vim wording shown with Vim off. A non-Vim discard path is #144; don't build it.
4. Binary check: a file counts as text only if it is valid UTF-8 and has no 0x00 byte in its first 8000 bytes (Git's rule). Add the NUL check to the existing shared text check; don't write a second one. If that check is also used outside the launch path, and adding NUL changes behaviour there (for example a file opened another way becoming read-only), stop and report rather than deciding.
5. The launch notice stays on the empty-pane status bar until a tab opens. Keep.

## Constraints
Each new rule gets a test shown able to fail. Cover these cases:
- quit on last window close, as far as a non-gpui test can reach; otherwise drive it in the app and screenshot it;
- both message variants;
- NUL at byte 0, at byte 7999, and at byte 8000 or later (opens);
- valid UTF-8 with no NUL (opens).

Push new commits to m3/app-shell (no force-push) and update Decisions & Risks in the PR body. Stop every app process you start, and never save fixture files.

## Standard checklist
- Statements before Rust for any new pure decision logic beyond these.
- Equalities, not bounds.
- Reuse existing helpers.
- Every new test shown able to fail; `cargo test --workspace` locally before pushing.
- Stop on owner-visible choices this brief doesn't settle.
- No `pgrep -f` or while/until polling. One `gh run watch` per push. One `gh run rerun --failed` on a runner-acquisition cancel. Stop background jobs before reporting.
- Zero comments, no new .md files, commit format `<type>(<scope>): <lowercase>` ≤72 chars, noreply email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
- `tests/fixtures/showcase.md` only gains cases.

## Report
- Head sha.
- A "Try it" list: try-pr.sh lines and exact keys, with Vim on and off.
- What changed, per ruling and per blocker.
- Tests, with fail-first evidence.
- CI.
- Screenshots.
- Anything not verified.
- Open decisions.
