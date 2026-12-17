Found while reviewing #119; both are pre-existing on main and outside that PR.

After a keyboard Visual operator, `.` does nothing: `v e d` then `.` should repeat the deletion over the same extent from the caret, as in Vim. After a Replace-mode session, `.` inserts the typed text instead of overwriting: `R xy <Esc>` then `.` elsewhere should overwrite two characters. SPEC.md's dot-repeat rules cover both cases.

Both are Vim engine changes, so they need Lean statements before the Rust (Track B).
