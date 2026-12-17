## What & Why
Track B stage 1 for `⌘L`/`<Space>tl`, `⇧⌘L`/`<Space>tb` and list continuation on `↩`. It adds the Lean suite `AnthologyTaskLine` (statements only, no Rust) and applies the owner's answers to the two SPEC "Tasks" bullets.

The model works over a list of lines. The parser supplies each line's block kind (prose, verbatim, heading, rule), its quote prefix and outer prefix lengths, and its parent item's indentation. `wellFormed` states the input contract: no CR (the caller strips line endings, CRLF included), the quote prefix fits the line, the outer prefix is strictly shorter, and the parent indent is strictly shorter than the line's own. A verbatim block is fenced or indented code, frontmatter, an HTML block, display math or a link definition.

Proved: `documented_examples`, `continue_examples`, `toggle_caret_examples`, `strip_exact`, `quote_prefix_kept`, `ineligible_untouched`, `only_spanned_change`, `undo_steps`, `continue_split`, `continue_before_text`, `continue_outdent`, `continue_exit`, `continue_quote_exit`, `continue_quote_text`, `continue_quote_before_text`, `continue_quoted_block`, `continue_plain_elsewhere`. The examples cover frontmatter, `<div>`, `$$`, an interior math line and `[x]: url` as no-ops for both toggles; `> # foo`, `` > ``` `` and `> 1. foo` continuing the quote; `- [ ] |foo` → `- [ ] ` / `- [ ] foo`; `|> some text` → `> ` above, `|> ` → empty line above.

Not yet proved, for stage 3: `PlainRoundTrip`, `ToggleTwiceStrips`, `SetKindShape` (now also pins one space after the box), `SelectionAlignment`, `SecondPressStrips`, `NoOpIffNothingEligible`, `ContinueUtf8`, `ToggleCaret`. The caret stays on the same character of the text, or lands at the start of the text if it was inside a removed marker or the line is empty; a caret inside the quote prefix puts the quote prefix above, or an empty line only above a prose line holding only its prefix (a quoted fence keeps `> `). The `ByteArray.validateUTF8` append and ASCII lemmas that `ContinueUtf8` needs exist in the pinned toolchain; `lean/AnthologyLinks/Utf8.lean` already uses them.

Every statement fails on at least one wrong model in `Wrong.lean`, and every hypothesis has a `sat_` witness.

## Decisions & Risks
The bullet-kind round-trip and shape statements leave out bodies that start with a checkbox. For those bodies `⇧⌘L` gives a task, so a second press would not strip.
Known gap until GFM tables (#32): `anthology-parse` has no table kind, so a `| a |` line is prose and gets converted.
Not modelled: a quote inside a list item. `- > foo` + `⌘L` gives `- [ ] > foo`, and `↩` continues with `- `.
Stage 2 must build `Line` facts from real `anthology-parse` output and cross-check `classify` against `ListItem.task` and the parser's marker (for example `- [ ]\tfoo`, `-     foo`, `[X]`). There is no `lean_exe` yet; `AnthologyTaskLine.runLine` (TOGGLE now takes and returns a caret, and bytes over 255 are rejected) is ready to wrap.
When numbered lists are implemented, `↩` on `> 1. foo` continues the list inside the quote (`> 2. `).

## Verified
`lake build`: 419 jobs, build completed successfully. `tools/lean-audit.sh`: self-test passes; 3102 theorems audited, none uses an axiom beyond propext, Classical.choice, Quot.sound. `cargo test -p check-house-rules --locked`: 95 passed, 0 failed.
Bounded check, not a proof: `ToggleTwiceStrips`, `SetKindShape`, `ToggleCaret` and `ContinueUtf8` hold for the correct model on 41,371 generated lines, plain and quoted, at every caret position.
Not run: bare `cargo run -p check-house-rules`. Independent re-review pending.
