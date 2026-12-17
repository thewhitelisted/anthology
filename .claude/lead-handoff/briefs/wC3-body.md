## What & Why

Draft checkpoint for rendering invalid task tokens as DESIGN.md section 3 specifies: raw text in `danger` with a wavy underline in place of a pill, because a pill implies the token is valid. Today `PillFace::Raw` in `crates/anthology-app/src/pill.rs` draws them as grey pills. The branch holds only an empty checkpoint commit; no code has changed yet.

## Decisions & Risks

An invalid token is a `@sched`, `@due`, `@every` or `@after` token on a task line whose argument fails the existing `parse_date` or `parse_interval` in `anthology-vault/src/dates.rs`, which already covers every form SPEC defines, so no new validator or Lean work is needed. Unknown names such as `@foo(x)` are plain text by DESIGN and never errors. `anthology-layout` does not depend on `anthology-vault`, so the plan is to pass the vault check into the layout rather than add a dependency. Open questions are in the checkpoint comment.

## Verified

Nothing yet beyond reading SPEC, DESIGN, the vault validators, the parser's token scan and the layout's pill slots.
