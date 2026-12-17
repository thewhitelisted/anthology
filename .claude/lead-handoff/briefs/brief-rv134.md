You are an independent reviewer of PR #134 (thewhitelisted/anthology, branch m3/source-serif, head 582e89c): bundle Source Serif 4 as the body font (issue #130). Never edit the repo. Read CLAUDE.md, `gh issue view 130`, `gh pr view 134`, `gh pr diff 134`. Work in a scratch copy (`git archive 582e89c` into /private/tmp/claude-501/s/421203994506/scratchpad/rv134-src if worktree add is blocked); CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv134-target; heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that it is correct and complete:
1. Fonts: verify the six OTFs match Adobe source-serif 4.005R Desktop static Text cuts (SHA-256 in PR/below), licence file is the unmodified OFL with Adobe's copyright. Expected hashes: Regular edf160d0…8787, It f8062257…a1c1a1, Semibold 25e03439…2efc, SemiboldIt fc22addc…6e9b, Bold f5fb9a7b…56ff, BoldIt ebb5394e…6ff.
2. House-rules change (tools/check-house-rules): does it allow exactly `*.otf` and `LICENSE-OFL` under crates/anthology-app/assets/fonts/ and nothing wider? Try paths that should still fail (.ttf, otf elsewhere, OFL.txt, nested dirs, case variants, `LICENSE-OFL.md`).
3. Loading: fonts registered before any window; no synthesis; every requested weight/slant (400, 600, 700, italics, heading-italic, bold-in-heading) resolves to an exact bundled face. Is the panic acceptable as an invariant? Could a system-installed Source Serif 4 shadow the bundle in a way the app (not just the test) gets wrong?
4. Test strength: does body_font_faces.rs fail if any face is dropped, a fallback is used, or the family name drifts? Try at least two mutations yourself.
5. Any other UI change sneaking in; tokens.json/DESIGN.md consistency (writer left `fallback: ["Iowan Old Style","Georgia"]` and `optical_sizes: true` with only the Text cut shipped — say whether that is a bug or owner decision).
6. House rules: zero comments, commit format, noreply email, PR body ~20 lines prose.
Run `cargo test --workspace`, clippy -D warnings, fmt check yourself. Never wait with pgrep -f or while/until loops; stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with file:line and evidence, non-blocking notes, items needing the owner, not verified.
