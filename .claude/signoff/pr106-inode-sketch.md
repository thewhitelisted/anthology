# #106 inode-based locked-folder model: design sketch (read-only, 2026-12-15)

## Idea
Locked items are keyed by inode (dev, ino, kind, birthtime). A path is only where the item was last seen. Each pass (batch or recheck; same function, different scope) reconciles the picture with what it observed. Events = diff of the old and new rendered pictures.

## Eight statements replacing 24
- G0 Conservative: no locks → exactly today's watcher.
- G1 Faithful: every observed path renders as observed; locked paths show their cache (stale) or a bare name.
- G2 Carried: nothing unobserved changes except by moving with its inode; a cache changes only on unlock, to the observed contents (c).
- G3 One owner: cached content belongs to exactly one inode, never copied or merged; holders = paths where that inode was observed.
- G4 Patient: a lock with no observed holder waits, and is removed at the first whole-vault pass after, never earlier or later.
- G5 Order-free: two passes in the wait window = one pass over their union (split renames, any order).
- G6 Diff events: events are exactly the diff of renders.
- G7 Timer: armed exactly while locks exist (b).

## Both new findings
- Round-6 counterexample: its inputs (two folders sharing an inode) can't exist in this model, and G6 forbids the extra event anyway.
- Round-7 hard-link twin: the twin is a second holder of the same lock, not a move target. No extra hypothesis.

## Visible changes for owner decision
1. A locked hard-link twin with no notes shows the cached content as soon as seen (today: name only until its twin is deleted).
2. A locked item renamed over a destination holding a different inode's cache: the moved item's notes show, the other's wait then drop.
3. A hard link that vanishes while its twin is still seen loses its content at once (today: waits one recheck).
4. Removal only after a whole-vault pass (makes SPEC's existing rescan rule the removal rule).

## Risks
Inode reuse (HFS+; key on birthtime too); exFAT/FAT fall back to path identity; iCloud swaps inodes (#133); cross-volume moves look like delete + new; G5 is the hard proof.

## Split
Index PR now: watcher reports refused paths, index remembers and marks them stale (a, c). Interim v1 limit: a locked folder renamed or vanished loses its stale rows until readable. Inode lock model + timer in a second PR.
