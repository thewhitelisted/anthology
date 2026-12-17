You are a fresh writer on PR #116 (thewhitelisted/anthology, branch m2/task-line-editing, head 9a7589a, CI green). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB5-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wB5-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, then `git show 9a7589a` (sequential top-to-bottom conversion with a parser oracle, lean/AnthologyTaskLine/{Model,Recorded,Spec,Witnesses,Wrong}.lean; SecondPressStrips carries a KeepsReading premise for the converted-form-changes-block case, pinned as sat_converted_form_changes_block).

Owner decision (2026-12-15): tighten the guard. A line converts (⌘L or ⇧⌘L) only if the candidate line, in the candidate document, is read by the parser as a list item whose content is ordinary prose with the same quote, not raw HTML, code, or another verbatim block. Example: `foo` / `<span x>`, ⇧⌘L on line 2 → no-op (undo 0), because `- <span x>` reads as List > Item > Html. Then the round trip (convert then strip, and strip then set) must hold everywhere except where a line's stripped form changes block type (`- [ ] # foo`, `- [ ] ---`). Remove the KeepsReading premise from SecondPressStrips if the tightened guard makes it follow; otherwise state exactly what remains and stop and report.

STAGE 1 ONLY: update convertAt and the statements; extend Recorded.lean with the parser readings needed (record them from anthology_parse with a scratch probe as before, and keep the records exact); wrong model: the guard as in 9a7589a (item-only), failing the tightened round-trip statement on `foo` / `<span x>`; add scenarios: `<span x>`, `<div>` alone, a line that would become an indented code block inside the item, and `foo` / `- [ ] ` still behaving as pinned; witnesses; bounded checks; lake build; tools/lean-audit.sh; cargo run -p check-house-rules (read its exit code). Update the SPEC.md toggle sentence if wording changes. Push, stop, report. An independent re-check follows.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the existing parser/normaliser/classifier; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose.
8. tests/fixtures/showcase.md only gains cases.
9. Report: head sha; what changed; tests/wrong models with fail-first evidence; build/audit output; CI; not verified; open decisions.
