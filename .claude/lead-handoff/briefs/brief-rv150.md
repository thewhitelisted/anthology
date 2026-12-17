You are an independent reviewer of stage 1 of PR #150 (thewhitelisted/anthology, draft, branch m4/dot-repeat-visual-replace, head e3b53f6398b4d9413f22b552770fcb07887f6dee). The PR covers issue #121: dot-repeat after Visual operators and Replace sessions. It contains Lean statements only, no Rust. Never edit the repo, commit or push.

Read:
- `gh pr view 150` and `gh pr diff 150`;
- the brief at /private/tmp/claude-501/s/421203994506/scratchpad/brief-121-s1.md, which holds the owner rulings;
- the case list at /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr121-case-list.md;
- CLAUDE.md.

Note: the brief's rule for `3R xy Esc` ("overwrite 2, insert the rest") is wrong about Vim. The writer pinned Vim 9.1's behaviour, which overwrites 6. If `vim` is installed, verify with `vim -u NONE -es`. Also verify the writer's other Vim claims there:
- `v l d 3.` ignores the count;
- a column past a shorter line's end also deletes the line break;
- past the last line, Vim deletes backwards.

Scratch copy: `git archive e3b53f6` into /private/tmp/claude-501/s/421203994506/scratchpad/rv150-src. Run heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Try to refute that the statements say what the owner ruled ("as in Vim" throughout):
- Every ruling case is pinned. Statements are equalities.
- Each of the 21 wrong models fails for its own reason. The `DotWF` predicate is not an ad-hoc exclusion.
- The model extends the existing extent model: `recordExtent`, `extentEnd`, `selectionRanges`.
- The bounded checks are deterministic and cover what they claim. Their independent references really are independent.
- The case list matches the Lean. The SPEC bullets match the model.
- Where the model deliberately differs from Vim (the two clamps), say plainly what Vim does, so the owner can choose.
- House rules: zero comments, commit format, noreply email, no attribution, PR body about 20 lines.

Run `lake build` and `tools/lean-audit.sh`. Never use pgrep -f or while/until loops. Stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with evidence, every Vim-vs-model difference, owner-facing questions, notes, not verified.
