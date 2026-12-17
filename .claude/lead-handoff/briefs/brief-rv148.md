You are an independent reviewer of stage 1 of PR #148 (thewhitelisted/anthology, draft, branch m4/esc-steps-back, head ba5bbd8d0f6a59ad57efe8c03a5087ae4fd1bbb9). The PR is for issue #123: Esc, Ctrl-[ or Ctrl-C leaving Insert or Replace steps the caret back one grapheme cluster. It is Lean statements only, no Rust. Never edit the repo, commit or push.

Read:
- `gh pr view 148` and `gh pr diff 148`;
- the brief at /private/tmp/claude-501/s/421203994506/scratchpad/brief-123-s1.md, which holds the owner rulings;
- the case list at /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr123-case-list.md;
- CLAUDE.md.

Scratch copy: `git archive ba5bbd8` into /private/tmp/claude-501/s/421203994506/scratchpad/rv148-src. Run heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that the statements say exactly what the owner ruled:
- Every ruling case is pinned. Each statement is an equality, not a bound.
- The wrong models each fail for their own reason. Add a code-point-step wrong model yourself and confirm the checks reject it.
- The single well-formedness rule is not an ad-hoc exclusion.
- `escExitWith` reuses `stepEsc` without changing it.
- The count rule (count − 1 copies, Ctrl-C the same as Esc) matches Vim.
- CRLF, and a caret inside a line break, are handled.
- The bounded checks are deterministic and cover what they claim.
- The case list matches the Lean.
- The SPEC bullet matches the model.
- House rules: zero comments, commit format, noreply email, no attribution, PR body about 20 lines.

Run `lake build` and `tools/lean-audit.sh`. Never wait with pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, owner-facing questions, notes, not verified.
