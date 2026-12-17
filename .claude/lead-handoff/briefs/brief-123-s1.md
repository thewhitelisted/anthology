# #123: Esc steps the caret back, stage 1 (writer brief)

New PR off origin/main, branch m4/esc-steps-back. Use your own worktree; scratch prefix wB12-. Read:
- issue #123;
- SPEC.md's Vim section (the Esc stack, and the Ctrl-[ and Ctrl-C aliases at lines ~292–295);
- `crates/anthology-vim/src/engine.rs` `handle_esc` and `clamp_normal_caret`;
- the existing Vim Lean model in lean/AnthologyVim (Modal.lean, Spec.lean, Units.lean, Wrong.lean, Witnesses.lean). Extend it; do not start a parallel model.

Owner rulings (2026-12-16). Leaving Insert or Replace with Esc, Ctrl-[ or Ctrl-C steps the caret back one grapheme cluster, never into the middle of a cluster. It never moves above column 0 or onto the previous line. The cases, with | as the caret:
- "foo|" goes to the last o.
- "fo|o" goes to the first o.
- "|foo" stays put.
- An empty line stays put.
- After `a`, an immediate Esc goes back onto the character.
- "日本|" goes to 本.
- Leaving Replace also steps back.
- "3ix" then Esc gives "xxx" with the caret on the last x.
- "3ix" then Ctrl-C behaves the same as Esc: the count is applied and the caret steps back. This is an explicit rule; pin it.
- Syntax reveal refreshes immediately for the new caret position. That is app-side, but state it in SPEC. A one-line test is enough in stage 2.

Stage 1 only:
- Write SPEC wording for the rule.
- In Lean, write definitions and theorem statements with equalities, plus a wrong model per case: no step, a byte step, a step across a line, count-Esc vs Ctrl-C differing, and Replace not stepping. Add witnesses and pinned examples for every case above.
- Run the exhaustive small-case check over all short lines from a small alphabet that includes a multi-byte cluster and a combining mark, up to a stated length.
- Write the owner case list at /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr123-case-list.md.
- Open the PR as a draft, get CI green, then STOP for review and sign-off. No Rust.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
