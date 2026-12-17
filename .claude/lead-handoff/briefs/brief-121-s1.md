# #121: dot-repeat after Visual operators and Replace, stage 1 (writer brief)

Open a new PR off origin/main, on branch m4/dot-repeat-visual-replace, in your own worktree. Scratch prefix wB14-. Read:
- issue #121;
- SPEC.md's Vim section on dot-repeat and Replace;
- the engine's dot recorder in crates/anthology-vim/src;
- the existing Lean model in lean/AnthologyVim: UndoRepeat.lean, Visual.lean, Extent.lean, Spec.lean, Wrong.lean and Witnesses.lean. Extend the existing model; do not start a parallel one.

## Owner rulings (2026-12-16): as in Vim
1. `v e d` then `.` deletes the same number of characters from the caret.
2. `V j d` then `.` deletes 2 lines.
3. Charwise across lines, `.` covers the same number of lines and the same character count on the last line.
4. Visual `c` plus typed text: `.` repeats the change over the same extent with the same text.
5. Visual `>` / `<`: `.` repeats over the same number of lines.
6. `R xy Esc`, then `.` elsewhere, overwrites 2 characters.
7. Replace past the end of the line: `.` overwrites what is there and appends the rest.
8. Replace with Backspace in the session: `.` uses the net text. Backspace is clamped at the Replace start, so it never deletes text from before the session.
9. `3.` after `R xy` overwrites with "xyxyxy". Pin the separate count rule for `3R xy Esc` too: Vim gives "xyxyxy" overwriting 2 characters and inserting the rest.
10. A mouse-made selection followed by any supported Visual operator repeats exactly like a keyboard Visual selection. Keep this consistent with how `R` treats an existing selection.

Also pin:
- end-of-line and end-of-file clamping: `.` near the end of a line or file never goes past it, except where rule 7 appends;
- grapheme-cluster units throughout.

## Stage 1 only
- SPEC wording.
- Lean definitions and theorem statements as equalities, with one wrong model per rule and witnesses.
- Pinned examples for every case above.
- The exhaustive small-case check over short documents and short key sequences, with a stated bound.
- The owner case list, at /Users/christopherlee/Documents/projects/anthology/.claude/signoff/pr121-case-list.md.

Open the PR as a draft, get CI green, then STOP for review and sign-off. No Rust.

Read and follow /private/tmp/claude-501/s/421203994506/scratchpad/checklist-std.md.
