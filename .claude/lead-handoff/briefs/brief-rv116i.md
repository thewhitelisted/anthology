You are an independent deep reviewer of PR #116 (thewhitelisted/anthology), stages 2 and 3, head 07d29220dd102e4ec75a4850a887ec34aeef0466. The owner signed off the stage-1 statements (lean/AnthologyTaskLine/Spec.lean, unchanged here). Never edit the repo, commit or push. Read `gh pr view 116`, `gh pr diff 116`, and the commits 8c8b326, 4f9ce38, ee84c17, df77bea, e8e2648 and 07d2922. The writer's brief is /private/tmp/claude-501/s/421203994506/scratchpad/brief-116-s2.md; the owner's case list is /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr116-case-list.md. Project rules: CLAUDE.md, SPEC.md (task lines and list editing).

Scratch copy: `git archive 07d2922` into /private/tmp/claude-501/s/421203994506/scratchpad/rv116i-src; CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/rv116i-target; heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that the PR is correct and complete:
- The proofs: all 15 statements are proved as `theorem x : Stmt .correct` exactly as signed (diff the statements against Spec.lean; no restated or weakened copy). Run `lake build` and `tools/lean-audit.sh`; no sorry, no native_decide, axioms only propext, Classical.choice and Quot.sound. Check whether any proof leans on a hypothesis it should not (e.g. `second_press_strips` taking ItemVerdictLooksUp unused), and whether the three parser hypotheses are stated as signed.
- The Rust port in task_line.rs and list_editing.rs matches Model.lean's `.correct` policy: guard, top-to-bottom set against the working document, strip against the original, caret at its turn, undo 0 or 1, Enter rules. Look for inputs the differential cannot reach, especially given its protocol limit: a document Lean reads but Rust never sent is filled in by a fallback. Try to build a case where that hides a mismatch.
- The parser hypotheses are only property-tested for anthology-parse. Try to find a counterexample with a small hand-built document (setext-like lines, lazy continuation, HTML blocks, frontmatter, tabs, nested quotes, CRLF). If you find one, report it as a blocker with the document.
- Lines keeps mixed CRLF/LF; no second parser anywhere (`parsed_item` must be the same rule as the probe).
- Each new test can fail: spot-check mutations beyond the writer's M0–M11, especially M7 (Enter trusts the line shape: killed by the differential only).
- SPEC.md edits are exactly the two the brief asked for.
- The merge of origin/main into the branch: conflict resolution in Cargo.toml, Cargo.lock and lean_suites.rs is right; Audit.lean is regenerated, not hand-edited.
- House rules: zero comments, commit format, noreply email, no attribution, PR body ~20 lines with the three sections.
Run cargo fmt --check, clippy --workspace --all-targets -D warnings and cargo test --workspace (check-house-rules failures in a git-archive copy that come only from "not a git repository" are expected). Never wait with pgrep -f or while/until loops; stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, notes, not verified.
