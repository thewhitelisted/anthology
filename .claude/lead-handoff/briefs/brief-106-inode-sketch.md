# #106 design sketch: inode-based locked-folder model (READ ONLY)

You are a design agent. Do not edit, commit, push, or build anything. Read code and write your answer as your final report only.

## Context
Anthology is a Rust/GPUI Markdown editor. PR #106 adds the index plus the watcher's handling of locked (unreadable) folders and files. Its Lean model is in `/private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree/lean/AnthologyWatch/` — read `LockModel.lean`, `LockSpec.lean`, `LockWrong.lean`, `LockWitnesses.lean` (the worktree has uncommitted round-7 edits; also read `git -C <worktree> show HEAD:lean/AnthologyWatch/LockSpec.lean` for the committed round-6 state). The existing readable-folder watcher model is in the same folder (`Model.lean`, `Moves.lean`, `Spec.lean`, `Events.lean`); it already tracks folders by inode. Project rules: `CLAUDE.md` and `SPEC.md` in that worktree (index and watcher sections).

The current lock model is event-driven: each review found a new scenario and each fix added a special rule (hold gone paths until next recheck, the same for batches, move matching for old+new seen together, split renames, reverse-order split renames, nested set paths moving with parents, a hard-link guard). The owner suspects the model is built around the wrong idea.

## Owner decisions any model must keep
- (a) locked folders and single unreadable notes are remembered: their cached notes stay in the index, marked stale, not removed.
- (b) a recheck timer runs only while the locked set is non-empty.
- (c) when a locked item becomes readable, its contents refresh.
- Rename A: a locked folder renamed or moved keeps its cached notes at the new path.
- Wait window: a gone locked path is not removed at once; it waits one settle/recheck, then is removed if still gone and unmatched.
- Split renames (old and new reported in separate batches, either order) still count as moves.
- Hard links: a destination that already has cached entries of its own is never treated as the moved item.
- Nested locked subfolders move with their parent.
- The index ignores `.gitignore`. iCloud eviction race is out of scope (#133); zero `unsafe`.

## Task
Sketch a state-reconciling model where locked items are tracked by inode (and kind), their cached notes belong to the inode, and the watcher's job is to make its picture match what it can observe:
1. The state and the observation, as Lean-shaped definitions (prose plus signatures; no proofs).
2. The small set of general statements (target: a handful) that would replace the current special-case statements. For each, say in plain language what it promises, and name a wrong model it rejects.
3. A table-free mapping: for every owner decision above and every current Lock* statement, say which new statement covers it, or that it is dropped and why. Flag anything the new model would change that the owner can see.
4. Honest risks: where inode tracking breaks (inode reuse after delete, filesystems without stable inodes, iCloud, cross-volume moves, a locked folder whose inode we can't stat), and what the settle window must be.
5. Effort estimate versus finishing the current model, and whether #106 should be split into index-only and locked-folder PRs.

Keep the report under about 150 lines. Plain prose and short lists; no code comments style; no attribution.
