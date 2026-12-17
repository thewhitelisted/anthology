**Done**
Merged `origin/main` through #119 at `8ca17e0`. SPEC.md conflict on the Tasks bullets: kept this branch's line ↔ task and continuation text and main's "(removing `@done`)" on task cancel. `lean/Audit.lean` regenerated with `tools/lean-audit.sh --write`. No statement changed. Locally: `lake build` 479 jobs, `tools/lean-audit.sh` 3517 theorems clean, `check-house-rules` passes and its tests 96/96.

**Not done**
CI on `8ca17e0` (run 49387831003) not yet observed. On `d352bcf`, Fast checks, Lean and Rust passed; Rust-Lean was cancelled three times because no macOS arm64 runner was acquired, so it never ran. Proofs of the 8 Prop-only statements.

**Next**
Light re-review of the caret round, then owner sign-off on the statements, then stage 2 Rust differential-tested via `AnthologyTaskLine.runLine`.

**Open decisions**
None.
