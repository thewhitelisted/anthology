## What & Why

Stage 1 under `lean/AnthologyIndex` states 28 properties of incremental index updates, signed off by the owner on 2026-12-14 and unchanged here. Stage 2 adds the Rust side in `anthology-vault::index`: `Index::step` returns the reads, database writes and Agenda changes the model computes for each watcher message. `Vault` parses notes with the shared task rules, ending lines where the parser does. `Files` reads a note only if every stat around the read matches the table, and never through a symlink inside the vault. `Feed` turns watcher messages into index messages, and an own write is recorded and announced in one call. `store` keeps the index in `index_*` tables at schema version 2.

## Decisions & Risks

Open for the owner: the watcher contract becomes a persistent unreadable set, stated in `lean/AnthologyWatch/Lock*` and not yet in Rust. A locked path's notes stay stale across unrelated batches; a recheck timer, armed only while the set is non-empty, refreshes paths that read again as changed and drops notes whose path is gone. A locked folder or file renamed while locked keeps its stale notes under the new name, sent as renames, and the old name is free for a new folder. Per the owner's 2026-12-15 rulings, the same holds when a readable folder or file is locked and renamed before any batch sees the lock: if it vanishes in the same batch as exactly one newly found locked path with its inode and kind, its notes move there and refresh as changed on unlock. Hard-linked notes inside a moved locked folder are reported as removed and created, as the plain watcher reports them for a readable rename. These statements await review and owner sign-off. Refusing a download for a file evicted between stat and open needs `setiopolicy_np`, which only an unsafe exception could reach. Settled: the WAL checkpoints every 100 pages and shrinks to 1 MiB; a version-1 database, `file_versions` included, is rebuilt; `@done` with a bad date counts as invalid, per DESIGN.md. Not done: Stage 3 proofs (23 `sorry`s).

## Verified

`lean_index_model_matches_rust` finds 0 mismatches over 81 named histories, 20,000 random ones of 2 to 8 steps and 2,000 of 30 to 60 steps. Every new test failed before its fix, and 58 mutations of the changed code are all caught. Release, 10k notes: cold index on disk 1.17 s; one-note update plus save 142 µs median, 1.4 ms p95, 1.7 ms worst. Workspace tests, clippy and fmt pass; house rules fail only on the Stage-1 `sorry`s.



