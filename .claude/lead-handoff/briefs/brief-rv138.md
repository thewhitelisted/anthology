You are an independent deep reviewer of PR #138 (thewhitelisted/anthology, branch m3/app-shell, head f9a98dfde1ffe2c4449db4eccdb9752171f54d41): the app skeleton PR (a), a vault window shell with tabs, splits, a status bar, a disk vault source behind a trait, and one note shared between views with per-view caret and scroll. Never edit the repo, commit or push. Read `gh pr view 138`, `gh pr diff 138`, and each of its 4 commits. The writer's brief was /private/tmp/claude-501/s/421203994506/scratchpad/brief-skeleton.md; read it to know what was asked. Project rules: CLAUDE.md, SPEC.md, DESIGN.md (§7a especially), tokens.json.

Scratch copy: `git archive f9a98df` into /private/tmp/claude-501/s/421203994506/scratchpad/rv138-src; CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv138-target; heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that the PR is correct and complete. Focus on:
- note_views.rs and EditorState::carry_position: positions carried through other views' edits are exactly right (inserts before, at and after the caret; deletions spanning the caret or selection ends; Replaced; grapheme snap; shared undo); a view that was never activated, dropped views, three or more views of one note; Vim engines told of others' edits exactly once and never of their own.
- The cross-handle double-borrow panic the writer flagged: can any app path (render, key, mouse, close, :q, save, reload) reach it? Try to construct one.
- workspace.rs close/focus/split transitions against the brief; out-of-range rejections.
- vault.rs: the listing rule truly reuses the watcher's helpers (no second rule); symlinks, special files, dot paths, `.git`; `.gitignore` not read; resolve_launch for missing paths, symlinked files, symlinked folders, a file as vault.
- EditorView changes: CloseRequested replaces remove_window without losing the showcase path; status message handling; nothing regressed for the existing single-note launch and tests/fixtures/showcase.md.
- Each new test can fail (spot-check a few mutations the writer did not list). Intermediate commits each build (`cargo build` per commit is enough).
- House rules: zero comments, commit format, noreply email, no attribution, PR body ~20 lines with the three sections, the fixture vault's force-added file is acceptable.
- The DESIGN §7a edit and any conflict with #106's diff of the same lines (`gh pr diff 106`).
Run cargo fmt --check, clippy --workspace --all-targets -D warnings, cargo test --workspace. Do not judge the owner-visible choices listed in the PR's Decisions & Risks; just list any choice the PR makes that is visible but not listed there. Never wait with pgrep -f or while/until loops; stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, notes, unlisted visible choices, not verified.
