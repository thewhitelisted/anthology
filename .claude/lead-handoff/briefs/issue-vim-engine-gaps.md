Found while fixing #142 (PR #145). Now that Enter, Tab and Backspace reach the Vim engine, four engine gaps show (all Vim engine logic, Lean first):
1. Insert-mode Backspace is not in the dot recorder: `ixy<BS><Esc>` then `.` inserts `xy` instead of `x`.
2. Replace-mode Enter and Tab do nothing; stock Vim's Replace-mode Enter breaks the line.
3. Normal-mode Enter as "first non-blank of the next line" (SPEC Vim section) is not implemented.
4. Arrows, Home, End, their Shift forms and Delete stay on their editor bindings under Vim, because the engine has no arms for them; so `d` then Left moves the caret and leaves the operator pending. DESIGN says arrow keys keep working alongside Vim keys everywhere.
