**Done:** Read CLAUDE.md, SPEC (Tasks, token parsing, `<Space>t`), DESIGN section 3 (Pills, Invalid tokens), the vault validators, the parser's `TaskToken` scan and the layout's pill-slot path. Found which tokens are invalid: a `@sched(…)` or `@due(…)` whose argument fails `anthology_vault::dates::parse_date` (`@due(2026-02-30)`, `@sched(fri)`), and an `@every(…)` or `@after(…)` whose argument fails `parse_interval` (`0w` Zero, `02w` LeadingZero, `1x` UnknownUnit, `1w1d` TrailingInput, empty, negative, missing unit, overflow). These validators already cover every form SPEC defines, so no Lean work is needed. Unknown names like `@foo(x)` are not invalid: DESIGN says they are plain text, never errors.

**Not done:** No code yet. The branch has only an empty checkpoint commit.

**Next:** `anthology-layout` does not depend on `anthology-vault` (which pulls in rusqlite and notify), so pass a token-validity check from the app into `Layout::build`. Emit invalid tokens as a text run with a new `RunStyle` instead of a `TaskPill` box, so caret placement, multi-click and the done-line strike treat them as text. Draw it in `danger` with a wavy underline under the token's own glyphs. Tests: every invalid form, the strike across one, caret by character, double-click, the colour from tokens.json, and `check_layout`. Each test must be shown to fail when its rule is broken.

**Open decisions:**
1. DESIGN says "Caret on the line: plain raw text, no styling". My plan is to drop the danger styling while the caret is on the token's line. Please confirm, since the owner can see this.
2. Unknown names (`@foo(x)`) and `@done(…)` currently show as grey `Raw` pills, but DESIGN says unknown names are plain text. Should this PR change them, or leave them for later?
3. The DESIGN tooltip and the click-to-open `@` popover for invalid tokens are out of scope, because neither surface exists yet.
4. `<Space>tf` "fix invalid token on line" exists in SPEC.md:335. It is left alone.
