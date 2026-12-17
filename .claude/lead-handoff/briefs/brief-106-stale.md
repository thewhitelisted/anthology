# #106: locked paths stay stale until seen — stage 1 rewrite (writer brief)

Repo thewhitelisted/anthology, PR #106 (draft, branch m1/index-model, head 616fd4a). Worktree /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree (yours alone); CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA10-target; scratch prefix wA10-. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, SPEC.md (index and watcher), the PR body, issue #139, and the review at /private/tmp/claude-501/s/421203994506/scratchpad/rv106j-probe.rs.txt (the probe showing the bug).

## The bug
The watcher's `WatchBatch.unreadable` lists only the unreadable paths that pass touched. `index/feed.rs` `Feed::batch` and the Lean model (`FollowsMessages`, which sets `j.unreadable` to the batch's `u`) both treat it as the complete set. So any batch about an unrelated note clears a still-locked folder's stale mark, and its old content shows as current. Bounded.lean hides this by always sending the full lock set.

## Owner ruling (2026-12-15): option A, stay stale until seen
- A locked path stays in the index's unreadable set, with its notes stale, until a report covers that path and finds it readable or removed.
- An incremental batch that touches only unrelated paths leaves every untouched locked path stale.
- A whole-vault rescan covers every path: it clears all newly readable paths and keeps the still-unreadable ones.
- Never show stale content from a still-locked folder as current. No rechecking or timer; that is #139.

## Do (stage 1 only; no Rust change in this round)
1. Find what a batch "covers" in the existing watcher: the scope of the paths it touched, including any rescanned subtree, and the whole vault on a rescan or startup. If `WatchBatch` does not expose that scope, the model must still state it; report what Rust would need, but do not change Rust.
2. Rewrite the affected statement(s) in lean/AnthologyIndex (Model.lean and Spec.lean): the index's unreadable set after a message equals (old set minus covered paths) plus the batch's reported unreadable paths. Use exact equalities. Update every statement that depends on it, and keep every other signed statement byte-identical. Add:
   - a wrong model for "the batch list is the whole set" (today's behaviour);
   - a wrong model for "never clear";
   - a wrong model for "a rescan clears even still-unreadable paths";
   - a wrong model for "a removed covered path stays";
   - satisfiability witnesses for every hypothesis.
   Pinned examples: an unrelated edit leaves `locked/` stale; a batch covering `locked/` and finding it readable refreshes it; a batch covering it and finding it removed removes its rows; a rescan clears a newly readable path and keeps a still-locked one; a nested lock under a covered readable parent.
3. Bounded.lean: batches now carry only the touched paths' unreadability, as the real watcher does. The enumeration must include partial batches that touch only unrelated paths while something is locked, covering batches that find the path readable or removed, and rescans with a mix of readable and still-locked paths. Keep BoundedSound covering every statement. Run it; if any statement fails, stop and report the smallest history.
4. Add `bounded-wrong` to CI as its own step, with an allowlist of exactly the four known misses, each tied in the allowlist to the Lean theorem that refutes it (wrong_storing_whatever_is_there_breaks_tracks_disk_alone, wrong_smallest_path_wins_breaks_remembers_last_read, wrong_forgetting_unindexed_files_breaks_known_content_follows_file, wrong_keeping_borrowed_content_after_eviction_breaks_never_indexed). The step fails if any other wrong model escapes, or if an allowlisted one stops escaping. The new wrong models from step 2 must be caught by the bound.
5. SPEC.md:
   - Restore the removed line: "If a folder and its parent are both replaced and the inner one cannot be listed, the old notes stay there, marked stale."
   - State the new rule in plain words.
   - Next to the existing interim limit, add the temporary catch: unlocking a folder with no later event inside it can leave its notes stale until the next change there or the next rescan.
6. PR body: say the bounded check uses one fixed test environment (`toy`), alongside the other scope notes (StartupIsRebuild only at `.startup t []`, a fixed set of `today` and Agenda states).
7. Write the owner case list to /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr106-stale-case-list.md (local file, not committed). Cover every changed statement in plain words, every new pinned example, and every new wrong model with the scenario that breaks it, plus the bounded check's new coverage and run time. Push, keep the PR draft, get CI green, then STOP for owner sign-off. Do not touch feed.rs.

## Standard checklist
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has its own wrong model.
3. Reuse existing helpers; never write a second parser or rule.
4. Every new check is shown able to fail.
5. Stop on any choice the owner can see that this brief does not settle.
6. No `pgrep -f` or while/until polling; one `gh run watch` per push; one `gh run rerun --failed` on a runner cancel; stop background jobs before reporting.
7. Zero comments, no new .md files in the repo, commit format `<type>(<scope>): <lowercase>` ≤72 chars, noreply email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. `tests/fixtures/showcase.md` only gains cases.
9. A signed statement other than the ones this ruling rewrites that fails is a stop; report it and do not change it.

## Report
Head sha; changed statements, old and new; wrong models and witnesses; bounded check coverage, run time and result; bounded-wrong CI step; SPEC edits; case list path; CI; not verified; open decisions.
