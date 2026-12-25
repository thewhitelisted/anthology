# Anthology

## Core logic is model-first

For pure core logic with a statable spec (parsing and incremental reparse, dates and repeats, agenda, write-back locate, rename rewrite, incremental index update, the watcher's event normaliser), work in this order:

1. State the properties in plain language. Write the Lean definitions and theorem statements in `lean/`, with wrong models that fail each theorem and satisfiability witnesses for every hypothesis. `sorry` is allowed only at this stage. The statements are reviewed before any Rust is written.
2. Implement in Rust, differential-tested against the executable Lean model from the start. The Rust may use a different representation from the model; the model fixes what is computed, not how.
3. Complete the proofs. Nothing merges with a `sorry`, a `native_decide` presented as a proof, or `#print axioms` showing anything beyond `propext`, `Classical.choice` and `Quot.sound`.

Glue, I/O shells (the FSEvents adapter, file and database access) and the UI are covered by tests, not Lean. Pure decision logic inside an I/O feature, such as the watcher's event normaliser, is core logic.

## Pull Requests

- **Review:** Every code PR gets a fresh independent reviewer agent before merge (light/fast for small diffs, deep for core/Lean/I/O); pure docs PRs may skip. Escalate to the owner after 3 rounds without approval.
- **Merge:** Merge with `gh pr merge N --merge --match-head-commit <sha>` only after review approval and green CI, on explicit owner approval (`merge N`) — or autonomously during an owner-authorized overnight/unattended session when `Decisions & Risks` has no open owner questions.
- **Pause / resume:** On pause, push a formatted checkpoint commit to a Draft PR and post a short comment (`Done / Not done / Next / Open decisions`). On resume in any new session or machine, check `gh pr list` and `gh issue list` (or resume a specific `#N`).
