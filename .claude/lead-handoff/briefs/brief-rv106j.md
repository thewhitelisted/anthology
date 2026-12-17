You are an independent deep reviewer of PR #106 (thewhitelisted/anthology, draft, branch m1/index-model), head 616fd4a8bdcdd2ca4fa173f992e5aca71187521e.

Background: the owner split #106 on 2026-12-15. It is now the index only. The locked-folder model is dropped and moves to #139, to be re-modelled by inode. The PR keeps:
- the 28 index statements the owner signed off in lean/AnthologyIndex/Spec.lean, unchanged;
- the stage-2 Rust in crates/anthology-vault/src/index;
- a new exhaustive small-case check of every statement, required by a new owner rule.

Never edit the repo, commit or push. Read `gh pr view 106`, `gh pr diff 106` and the new commits 7f49cbf, 419c26a, 5b28e20, 9a1b5e9, fed3a4f, 42cd821 and 616fd4a. Read the writer's brief at /private/tmp/claude-501/s/421203994506/scratchpad/brief-106-split.md, and CLAUDE.md.

Scratch copy: `git archive 616fd4a` into /private/tmp/claude-501/s/421203994506/scratchpad/rv106j-src. Set CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv106j-target. Run heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that the PR is correct and complete.

The exhaustive check:
- Does each check in lean/AnthologyIndex/Bounded.lean instantiate its Spec statement literally? Look for a weakened or restated copy.
- Does BoundedSound.lean really prove "statement implies check" for all 28? Look for vacuous instantiations and for hypotheses decided in a way that skips cases.
- Is the enumeration deterministic and does it cover what it claims (22 vaults, the step alphabet, depth 3 from scans)? Check that the CI step fails on a failure.
- Four wrong models get past the bound: tracks_disk_alone with trustsView, remembers_last_read with newestWins false, known_content_follows_file with forgetsUnindexed, and never_indexed_is_name_only with evictedKeepsBorrowed. Confirm that existing WrongModels theorems refute each one.
- Say whether `bounded-wrong` should run in CI, and what it would cost.
- Try one or two hand-built small histories of your own against `.correct` for statements touching renames, evictions and own writes.

The split:
- Lock* is fully gone, with no dangling references.
- The watcher Rust carries no lock-set behaviour.
- index/feed.rs "rescan paths no longer listed as unreadable" matches owner decision (c): refresh when the path reads again.
- The SPEC edits are accurate. The new v1 limit is stated, no SPEC text promises behaviour the code lacks, and the two removed accepted-limit lines really contradict the new limit.
- The ci.yml trigger and its house-rule test are kept as approved.
- The merge of main is correct.

House rules: zero comments, commit format, noreply email, no attribution, PR body of about 20 lines with three sections.

Run lake build, tools/lean-audit.sh, the bounded check itself, cargo fmt --check, clippy --workspace --all-targets -D warnings, and cargo test --workspace. check-house-rules failures that come only from a git-archive copy are expected. Never wait with pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, notes, not verified.
