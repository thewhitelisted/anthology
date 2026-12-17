You are an independent reviewer of a stage-1 rewrite on PR #106 (thewhitelisted/anthology, draft, branch m1/index-model). Review commits a8028e0, c61410a and dfa3226, up to head dfa322668dbcfde4ffd9c5440e7ee349acc922de. Never edit the repo, commit or push. Read:
- `git diff 616fd4a dfa3226` and `gh pr view 106`;
- the brief at /private/tmp/claude-501/s/421203994506/scratchpad/brief-106-stale.md;
- the owner case list at /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr106-stale-case-list.md.

The owner ruled "stay stale until seen":
- A locked path stays in the index's unreadable set until a report covers it and finds it readable or removed.
- Unrelated batches leave it stale.
- A whole-vault rescan clears newly readable paths and keeps still-locked ones.
FollowsMessages was rewritten. Every other signed statement must be byte-identical. Rust-Lean is expected to stay red until stage 2.

Scratch copy: `git archive dfa3226` into /private/tmp/claude-501/s/421203994506/scratchpad/rv106k-src. Set CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv106k-target. Run heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that the statements say what the owner ruled:
- Is `covers` right? Check each of these:
  - report prefixes are exact, but rescans are case folded;
  - a report on `locked/c.md` does not clear `locked/`;
  - the old and new subjects of a rename are both covered;
  - a startup covers everything;
  - own writes, ticks and a lost root keep the set.
  Can a real watcher batch clear a still-locked path? Can a path that is readable or removed stay stale forever even after a report looked at it? Check the watcher's real pass scope in crates/anthology-vault/src/watcher/normalise.rs: does `covers` match what a pass actually looks at? Rust only needs to be able to compute the same thing in stage 2.
- Is the `filter ... ++ u` list equality right? Look at duplicates, ordering, and a path both kept and re-listed.
- Each new wrong model fails for its own reason, and the witnesses are real.
- OneFileUpdate: confirm the writer's claim that it now says nothing about the common case of a save while something else is locked. Say what widening it would look like.
- The bounded check:
  - `seenLocked` sends what a real watcher would;
  - the coverage counts are plausible;
  - BoundedSound is still sound;
  - the bounded-wrong CI step and its allowlist fail correctly.
- SPEC edits match the model, and the restored line is verbatim.
- House rules hold: zero comments, commit format, noreply email, no attribution, PR body of about 20 lines.

Run `lake build`, `tools/lean-audit.sh`, `bounded` and `bounded-wrong`. Never wait with pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, owner-facing questions, notes, not verified.
