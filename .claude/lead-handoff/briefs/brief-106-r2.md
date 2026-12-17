# #106: stale-until-seen round 2, stage 1 (writer brief)

PR #106, draft, branch m1/index-model, head dfa3226. Worktree /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree (yours alone). Scratch prefix wA11-.

First read:
- the earlier brief, /private/tmp/claude-501/s/421203994506/scratchpad/brief-106-stale.md;
- the review findings, summarised below;
- the probe at /private/tmp/claude-501/s/421203994506/scratchpad/rv106k-probe/Probe.lean.

Review finding. `covers` credits less than a watcher pass looks at. When a folder is unlocked, FSEvents reports the folder path, and the next pass walks and lists `L` successfully. Yet the batch carries `u = []`, no rescan and no report, so `L` stays in the set. Later edits under `L` (`L/x`) don't cover `L` either. So an unlocked folder stays stale, and new notes in it get no row, until the next launch or rescan.

Owner rulings (2026-12-16):
1. A folder the watcher successfully listed in a pass counts as covered. Add to `Msg.batch` the folders the pass listed: walk roots and walked folders, minus sealed or refused ones. `covers` then includes every path at or below a listed folder. Clearing a listed parent must not clear a child subfolder that the same pass reports refused; that child stays in the set because it is in `u`. Pin this. Changing `Msg` changes many statements' text mechanically. Keep each statement's meaning identical apart from these rulings, and show a side-by-side diff of every statement in the case list.
2. If a report shows `d/c.md` changed and readable while `d/` is still unlistable, `d/c.md` shows its fresh content as current, and `d/` stays in the set for everything else. Pin it. Adjust the "rows under an unreadable path stay stale" conjunct to exempt paths a report read successfully.
3. Widen OneFileUpdate so it holds whenever the save is outside every locked path, instead of requiring the save batch to list exactly the current set. The reviewer's sketch: `u'.all i.unreadable.contains` or `u' = []`, plus "p is not under any path in `i.unreadable`".
4. Event-report coverage ignores letter case, the same way rescans already do (`foldPath`).
5. SPEC.md:
   - Fix "unlocking a folder causes no event". It does cause one, and the pass lists the folder.
   - State that new notes inside a still-locked folder get no row until a report looks at that folder.
   - Rewrite the interim limit to match the new behaviour.

Also fix these:
- Bounded.lean's `seenLocked` is built from the model's own `coveredBy`, so it cannot find a gap. Make it send what a real watcher pass sends:
  - a launch or whole-vault rescan with `d` and `d/e` both locked sends `[d]` only, because the pass cannot see past sealed `d`;
  - a touched `L/x` under a locked `L` sends `u = [L/x]`;
  - an unlock is a batch whose listed folders include `L`.
  Cite the normalise.rs code each rule mirrors.
- Delete the double blank line in Model.lean.
- Trim the PR body to about 20 lines.

Keep every other signed statement byte-identical, except for the mechanical `Msg` change. Rust-Lean stays red until stage 2; say so in the PR body. Write the case list to /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr106-stale-case-list.md, replacing the old one. Cover every changed statement old vs new in plain words, every pinned example and every wrong model with its scenario. Then STOP for review and owner sign-off. Do not touch Rust.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
