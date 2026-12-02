# Strata

## Core logic is model-first

For pure core logic with a statable spec (parsing and incremental reparse, dates and repeats, agenda, write-back locate, rename rewrite, incremental index update), work in this order:

1. State the properties in plain language. Write the Lean definitions and theorem statements in `lean/`, with wrong models that fail each theorem and satisfiability witnesses for every hypothesis. `sorry` is allowed only at this stage. The statements are reviewed before any Rust is written.
2. Implement in Rust, differential-tested against the executable Lean model from the start. The Rust may use a different representation from the model; the model fixes what is computed, not how.
3. Complete the proofs. Nothing merges with a `sorry`, a `native_decide` presented as a proof, or `#print axioms` showing anything beyond `propext`, `Classical.choice` and `Quot.sound`.

Glue, I/O, the watcher and the UI are covered by tests, not Lean.
