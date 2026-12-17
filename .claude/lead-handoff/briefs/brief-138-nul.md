# #138: open-time text-file check (writer brief)

Repo thewhitelisted/anthology, PR #138, branch m3/app-shell, head 75f4d6b. Work in your own worktree from origin/m3/app-shell; CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wC13-target; scratch prefix wC13-. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read the PR body.

## Owner ruling (2026-12-15)
- Add one shared open-time helper that decides whether bytes being opened are a text file: valid UTF-8 and no 0x00 byte in the first 8000 bytes.
- It runs on the bytes already read for opening, with no second read.
- Launch uses it now. The future file tree and ⌘P finder will call the same helper.
- Do not touch the core text loader (`TextBuffer::load` and decode in anthology-text), reload, scratch buffers or the `InvalidUtf8` error type.
- A file the helper refuses gets the existing launch behaviour: no tab, and the notice that the file can't be opened because it isn't a text file.
- Keep: a conflict refuses ⌘W even when another tab holds the note.

## Do
1. Put the helper where launch and the later tree and finder can share it, for example beside `launch::start_from` or in vault.rs. Then route `start_from` through it, so a launch file is read once and then either refused or handed to the editor.
2. Tests, each shown able to fail:
   - a NUL at byte 0 refuses;
   - a NUL at byte 7999 refuses;
   - a NUL at byte 8000 or later opens;
   - valid UTF-8 with no NUL opens;
   - invalid UTF-8 refuses;
   - an empty file opens;
   - the refused file's bytes are unchanged on disk;
   - reload and scratch behaviour are unchanged, which the existing tests should cover; point to them.
3. Update Decisions & Risks in the PR body, and remove the "waiting on ruling" note. New commits only.

## Standard checklist
- Equalities, not bounds.
- Reuse existing helpers.
- Every new test is shown able to fail.
- Run `cargo test --workspace` locally before pushing.
- Stop on any owner-visible choice this brief does not settle.
- No `pgrep -f` or while/until polling.
- One `gh run watch` per push, and one `gh run rerun --failed` on a runner cancel.
- Stop background jobs before reporting.
- Zero comments.
- No new .md files.
- Commit format `<type>(<scope>): <lowercase>`, 72 characters or fewer.
- Noreply email 53957527+thewhitelisted@users.noreply.github.com.
- No attribution.
- Never `--no-verify`.

## Report
Head sha; a "Try it" list; what changed; tests with fail-first evidence; CI; not verified; open decisions.
