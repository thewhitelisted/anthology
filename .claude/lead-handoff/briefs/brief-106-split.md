# #106 split: index only (writer brief)

Repo thewhitelisted/anthology. PR #106 (draft, branch m1/index-model, head 0d7e1f5). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wA-worktree (yours alone). CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wA9-target; scratch prefix wA9-. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, SPEC.md (index and watcher sections), the PR body, and issue #139.

## Owner decision (2026-12-15)
#106 is split. This PR becomes the index only. The locked-folder model (`lean/AnthologyWatch/Lock*.lean`, the persistent unreadable set, pending/held paths, rename matching, the recheck timer) moves to a later PR tracked as #139, re-modelled by inode. Do not port any of it.

## Do
1. The worktree has uncommitted round-7 edits. First save them: `git diff > /private/tmp/claude-501/s/421203994506/scratchpad/wA9-round7.diff`. Keep only the edits to `.github/workflows/ci.yml` and `tools/check-house-rules/src/workflow.rs` (the `types: [opened, synchronize, reopened, ready_for_review]` trigger, required exactly, and its tests); revert the rest.
2. Remove `lean/AnthologyWatch/LockModel.lean`, `LockSpec.lean`, `LockWitnesses.lean`, `LockWrong.lean`, their import in `lean/AnthologyWatch.lean`, their names in `lean/Audit.lean`, and any house-rules or audit entry that exists only for them. Check nothing else in Lean or Rust depends on them.
3. Watcher contract for this PR: keep exactly what the watcher already reports for refused (unreadable) paths. The index remembers them, marks their notes stale, and keeps them; when a path reads again it refreshes (owner decisions a and c). If any Rust on the branch implements lock-set behaviour beyond that (persistent set, timer, pending removal, rename matching), stop and report it rather than deleting or keeping it on your own judgement.
4. SPEC.md: write the accepted v1 limit in the watcher or index section, one or two sentences: a locked folder or unreadable note that is renamed, moved or deleted while locked loses its stale rows until it is readable again; a later release tracks locked items by inode. Remove any SPEC wording that promises the lock-set behaviour this PR no longer has. Do not mention issue numbers in SPEC.
5. New owner rule, applied to the signed index statements: before proofs, check every statement in `lean/AnthologyIndex/Spec.lean` (and the Theorems props) exhaustively against the `.correct` model on all inputs up to a small stated bound (choose the largest bound that runs in CI in under about 2 minutes, e.g. 3 paths, 2 folders deep, histories of up to 3 steps; state it). Deterministic enumeration, not random seeds; run it in CI (Lean `decide` over a finite enumeration, or the existing Rust-Lean differential harness enumerating instead of sampling; reuse what exists). If any signed statement fails, STOP: do not change the statement or its hypotheses; report the smallest counterexample.
6. Rebase or merge onto current origin/main as needed so CI is green. Update the PR body to the index-only scope (~20 lines, `## What & Why`, `## Decisions & Risks`, `## Verified`; mention the split and #139 in prose). Keep the PR draft.
7. Stop after this. Do not start Stage 3 proofs.

## Standard checklist
1. Stage 1 strictly before stage 2; no new decision logic without statements.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the parser and existing helpers; never write a second one.
4. Every new test shown able to fail; run `cargo test --workspace` locally before pushing.
5. Stop on any choice the owner can see that this brief does not settle.
6. Never wait with `pgrep -f` or while/until polling; one `gh run watch` per push; one `gh run rerun --failed` on a runner-acquisition cancel; stop background jobs before reporting.
7. Zero comments, no new .md files, commit format `<type>(<scope>): <lowercase>` ≤72 chars, noreply email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`.
8. `tests/fixtures/showcase.md` only gains cases.
9. A signed statement that fails is a stop, reported, never quietly narrowed.

## Report
Head sha; what was removed and kept (files, one line each); the exhaustive check's bound, run time and result; tests with fail-first evidence; CI; not verified; open decisions.
