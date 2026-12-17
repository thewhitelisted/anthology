You are an independent reviewer of Draft PR #136 (thewhitelisted/anthology, branch m3/emphasis-word, head 9fd3856): Lean stage-1 statements for issue #131 (double-click inside emphasis selects the word without delimiters). Never edit the repo. Read CLAUDE.md, `gh issue view 131`, `gh pr view 136`, `gh pr diff 136`, and #119's word rule (lean/AnthologyVim Units.lean, `WordAtIsClickRun`). Work in a scratch copy (`git archive 9fd3856` into /private/tmp/claude-501/s/421203994506/scratchpad/rv136-src; copy a .lake cache from /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree/lean/.lake if useful). Run lake via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh.

Owner rule: `_italic_` double-click selects `italic`, like `*italic*`; scoped to emphasis delimiters, so `snake_case` stays one word under #119; the rule must take the parser's emphasis spans as input, never re-detect delimiters.

Try to refute that the statements are correct and complete:
1. Is `EmphasisWordIsClickRun` an exact equality, and does its spec really derive classes independently of the model (no circularity with `maskClusters`)? Could a wrong model pass both statements and all pinned examples (e.g. masks only the first/last cluster of a delimiter run; mishandles spans crossing lines; treats link/code spans as emphasis; masks content characters when content is empty; wrong with multi-byte graphemes like é or emoji next to `_`)? Construct one if possible.
2. Is statement 2 (no spans → #119 wordAt) enough to protect `snake_case` in a document that also has emphasis elsewhere on the same line (`_a_ snake_case`)?
3. Are the hypotheses satisfiable jointly and non-trivially (`sat_*`)? Are offsets absolute vs line-relative handled everywhere?
4. Does each wrong model fail for its case's reason?
5. Are the `#guard`s tying spans to `scanInlines` sound, and is there any path where Rust's parser spans could differ (stage-2 risk)?
6. House rules: no comments, no native_decide, the only sorrys are the two stage-1 theorems, audit otherwise clean; `set_option synthInstance.maxSize 4096` acceptable?
7. Writer's open decisions: Vim double-click shares the path (changes too); `(_x_)` delimiter click gives `(_`; `__init__` selects `init`; reveal after selection. Say which are fine and which need the owner.
Run lake build and tools/lean-audit.sh yourself. Never wait with pgrep -f or while/until loops; stop background jobs before reporting.

Report: verdict (APPROVE / CHANGES), blockers with file:line and a concrete counter-model, non-blocking notes, owner items, not verified.
