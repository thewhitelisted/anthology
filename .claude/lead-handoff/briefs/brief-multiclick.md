Track C multi-click selection. Owner decisions (verbatim summary):
1. Triple-click selects the whole logical line (wrapped lines count as one); triple-click-drag extends by whole lines.
2. Double-click-drag and Shift-click extend by whole words (native macOS granularity).
3. Word = run of letters, digits, `_` (Vim `iw`); punctuation runs and whitespace runs are their own units.
4. Double-click on a metadata pill (`#tag`, `@due(...)`, repeat, `!priority`) reveals and selects the whole token. `[ ]` checkboxes excluded: stay pure toggles, never reveal/select raw on double-click.
5. Vim: from Normal, double-click enters characterwise Visual (`v`), triple-click Visual-line (`V`). In Insert mode, plain macOS selection; typing/Backspace replaces it.
Branch from #117's head after it merges (touches editor_view.rs). Add one terse SPEC/DESIGN sentence each in existing style. Tests for every rule incl. pill exception and Vim modes.

Queued separate small PR (Track C, after #117): invalid tokens such as `@due(2026-02-30)` render as raw text in the danger colour with a wavy underline, never as a pill (DESIGN.md:80, owner confirmed 2026-12-14).
