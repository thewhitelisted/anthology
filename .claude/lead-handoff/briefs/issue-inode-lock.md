Split out of #106. The path-keyed locked-folder model kept needing a new rule per scenario, and two signed statements were later found false, so locked items are re-modelled by inode.

Locked folders and unreadable notes are keyed by (dev, ino, kind, birthtime); a path is only where the item was last seen. A batch and a recheck are one reconcile function over different scopes, and events are the diff of the old and new rendered pictures. Eight statements: G0 conservative, G1 faithful, G2 carried, G3 one owner, G4 patient, G5 order-free, G6 diff events, G7 timer.

Accepted visible behaviour: a hard-link twin shows cached content at once; a locked item renamed onto another lock's path moves and the displaced inode waits then drops; a vanished hard link with a visible twin drops at once; removal only after a whole-vault pass.

Pinned up front: a lock under an observed locked ancestor is occluded and never evicted as missing; routine timer ticks stat only known locked paths, escalating to a whole-vault walk only when some lock has no observed holder.

Until this lands, a renamed or vanished locked folder loses its stale rows until it is readable again (documented in SPEC as a v1 limit). Model-first: statements, wrong models, witnesses and exhaustive small-case checks reviewed before any Rust.
