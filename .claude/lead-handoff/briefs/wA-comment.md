Checkpoint at `d02f76d` (Stage 2, part 1).

**Done:** Rust index core (`anthology-vault::index`): `Index::step` follows the model's `correct` configuration, including its ordering, and updates incrementally. SQLite store in new `index_*` tables, covering the table, folder inodes, unreadable set, remembered content, rows and link targets; load checks content hashes and links. `anthology-index-model` and `lean_index_model_matches_rust` are in COMPARISONS. Over 81 named witness and wrong-model histories plus 20k random ones, there were 0 mismatches. 24 deliberate bugs were each caught. Timing on a 10k-note vault: one-note update plus save took 105 µs at the median, 127 µs at p95 and 7.9 ms at the worst; the cold step plus save took 0.79 s. The cold figure leaves out disk reads and task parsing.

**Not done:** production `Env`/`View` (parse to Agenda rows, link keys through `links`, real file reads); the `WatchBatch` to index-message adapter with the watcher contract corrections from the stage-2 notes; Rust tests on a real folder for hidden, `.git`, symlink and `.gitignore`; independent review; Stage 3 proofs.

**Next:** production Env/View, then the watcher adapter and its contract tests, then the real-folder tests and an end-to-end cold-index timing.

**Open decisions:** whether to leave very large notes out of the index, with what size limit; whether to drop the old `files`/`links` tables, which link the first-listed spelling (the `sqliteToday` wrong model), now that the index uses `index_*`.
