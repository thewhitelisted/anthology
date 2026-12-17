## What & Why

Track A, issue #27: emphasis (`**bold**`, `*italic*`, `_italic_`) in the inline model.

- Stage 1 (`f38322c`): Lean emphasis model, theorem statements, wrong models and witnesses in `lean/AnthologyParse/`.
- Checkpoint (`b721178`): in-progress Rust emphasis scanner in `anthology-parse`, Lean differential harness, layout runs, and revisions to the Lean statements.

## Decisions & Risks

- Stage 1 statements have not been reviewed yet; per `CLAUDE.md` they must be before the Rust continues.
- The checkpoint commit was made from an idle worktree to keep the work safe; it has not been built or tested.

## Verified

- Not yet verified; checkpoint only.
