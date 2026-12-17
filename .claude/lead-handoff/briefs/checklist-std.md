## Standard checklist (binding)
1. Stage 1 strictly before stage 2. Statements, wrong models and witnesses are pushed, reviewed and signed off by the owner before any Rust. Any new pure decision logic stops for statements first.
2. Statements pin results as equalities, never bounds only. Every case has its own wrong model that fails for that case's reason.
3. Hypotheses come from one shared well-formedness predicate of what the real system can produce, with witnesses. No per-statement ad-hoc exclusions.
4. Before sign-off, check every statement exhaustively on all inputs up to a stated small bound: deterministic, in CI, and not only random seeds. Name the bound.
5. A signed statement that fails is a stop: report it, and never quietly narrow it.
6. Reuse the existing parser, helpers and predicates. Never write a second one.
7. Show every test able to fail by breaking its rule. Run `cargo test --workspace` locally before pushing.
8. Stop on any choice the owner can see that the brief does not settle.
9. Never wait with `pgrep -f` or while/until polling. Run `gh run watch` once per push, and `gh run rerun --failed` once on a runner-acquisition cancel. Stop background jobs before reporting.
10. House rules:
    - zero comments;
    - no new .md files in the repo;
    - commit format `<type>(<scope>): <lowercase>`, at most 72 chars;
    - noreply email 53957527+thewhitelisted@users.noreply.github.com;
    - no attribution;
    - never `--no-verify`;
    - new commits only, no force-push;
    - PR body about 20 lines of prose under `## What & Why`, `## Decisions & Risks` and `## Verified`.
11. `tests/fixtures/showcase.md` only gains cases.
12. Every UI PR report ends with a "Try it" list: the `/Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/try-pr.sh <N> [file] [--vim]` line and exact keys, with Vim on and off.
13. Report shape: head sha; what's built; tests with fail-first evidence; CI; not verified; open decisions.
Heavy builds go through /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Use your own CARGO_TARGET_DIR and scratch prefix under /private/tmp/claude-501/s/421203994506/scratchpad.
