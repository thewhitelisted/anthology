# PR #116 sign-off case list (head 865ff89, reviewer APPROVED)

T = ⌘L (task), B = ⇧⌘L (bullet). `[a,b]` = lines. `0..1` = selected lines. `@n` = caret byte column. `(l,c)` = caret line, column.

## Statements (37; 22 proved, 15 stated and proved in stage 3)

Toggle:
- PlainRoundTrip: two presses on a plain line return it (B excluded when the text starts with a box).
- ToggleTwiceStrips: two presses on an eligible line lacking the kind give indent + body.
- SetKindShape: setting keeps indent, body and marker (default `-`), one space after the marker, a task gets `[ ] ` with one space.
- StripExact: stripping a line with the kind gives indent + body.
- QuotePrefixKept: in a quote the toggle acts after the prefix and keeps it.
- IneligibleUntouched: an ineligible line never changes (judged on the working document when setting, the original when stripping).
- OnlySpannedChange: line count kept; lines outside the selection untouched.
- SelectionAlignment: if any selected line can convert, every selected line becomes its conversion judged top to bottom on the working document; otherwise every selected line with the kind is stripped, judged on the original.
- ConvertedLinesAreProseItems: every converted line reads as a list item holding ordinary text at the same quote depth.
- SecondPressStrips: after a set press, the next press strips each converted line back, except the accepted setext family (SetextSkip).
- StripThenSetRestores: after a strip press, the next press restores the document, except stripped forms that change block type.
- NoOpIffNothingEligible: a press changes nothing exactly when no selected line is eligible.
- UndoSteps: 0 undo steps for a no-op, else 1.
- ToggleCaret: caret in the text stays on its character; before the text lands at the text start; past the end moves by the length change; unchanged line, caret doesn't move.

Enter (↩):
- ContinueSplit: in a task/bullet body, splits and opens `- [ ] ` / `- ` with the same indent, marker and quote; moved text loses leading spaces.
- ContinueBeforeText: before an item's text, inserts a quote-prefix line above and keeps the line.
- ContinueOutdent: at the end of a marker-only nested item, outdents to the parent's column.
- ContinueExit: at the end of a marker-only top-level item, leaves only the quote prefix.
- ContinueQuoteExit: on a blank quoted line, drops one quote level.
- ContinueQuotedBlock: in quoted code/other blocks, splits and repeats the quote prefix.
- ContinueQuoteText: quoted plain text; only whitespace before the caret → `> ` line above, line kept; else split, moved text loses leading spaces.
- ContinueQuoteBeforeText: caret inside the prefix → line above holds the prefix if after a `>`, empty if before the first `>` or the line is blank.
- ContinuePlainElsewhere: unquoted non-item line splits plainly.
- ContinueUnparsedMarker: unquoted marker the parser rejects splits plainly.
- ContinueQuotedUnparsedMarker: the same in a quote behaves like quoted text.
- ContinueUtf8: never produces invalid UTF-8.
- WellFormedParent: parent indent must be left of the item, by tab-expanded column (4-wide) including the quote.

Pinned-example statements: DocumentedExamples, SequentialExamples, SecondPressExamples, StripExamples, GuardExamples, DisagreementExamples, WellFormedExamples, TabOutdentExamples, ContinueExamples, ToggleCaretExamples (all proved; listed below).

Exception definitions:
- SetextSkip: a selected line skipped on press 1 that becomes convertible after it, with a setext-like line (`===`, `---`, `-`, `  - `, any indent or `>`) somewhere below it in the same run of non-blank lines, where this press converted that line or one between.
- Parser assumptions (checked on ~480k documents against the real parser, 0 violations): a line's item verdict depends only on lines up to it (when both readings are prose); an accepted conversion doesn't change readings above it; every set-again is a SetextSkip.

## Pinned examples

Single line (DocumentedExamples):
- T `foo`→`- [ ] foo`; T `- foo`→`- [ ] foo`; T `- [ ] foo`→`foo`; T `- [X] foo`→`foo`
- B `foo`→`- foo`; B `- [x] foo`→`- foo`; B `- foo`→`foo`
- T `  * foo`→`  * [ ] foo`; T `    + [x] foo`→`    foo`; B `\t+ [-] foo`→`\t+ foo`; B `  * foo`→`  foo`
- T `-`→`- [ ] `; T `1. foo` no-op; T `   ` no-op; B `- 1. foo`→`1. foo`; B `- - foo`→`- foo`
- T `-   foo`→`- [ ] foo`; B `*  [x]  foo`→`* foo`; T `-\tfoo`→`- [ ] foo`; B `[ ] foo`→`- [ ] foo`
- T `> foo`→`> - [ ] foo`; T `> - [ ] foo`→`> foo`; B `> > foo`→`> > - foo`
- No-ops: `# foo`, `- - -`, `    foo`, `title: x`, `<div>`, `$$`, `x^2 + y^2`, `[x]: url`

Multi-line, top to bottom (SequentialExamples):
- T `[Groceries,\tMilk,\tEggs]` 0..2 → all three tasks; again → original
- T `[- [ ] a,\t- [ ] b,\t\t- [ ] c]` 0..2 ↔ `[a,\tb,\t\tc]`; same with spaces
- T `[foo,    - bar]` 0..1 → `[- [ ] foo,    - [ ] bar]`; B same → `[- foo,    - bar]`
- T `[foo,- bar]` → `[- [ ] foo,- [ ] bar]`; T `[# Heading,bar]` → `[# Heading,- [ ] bar]`
- T `[foo,        bar]` → `[- [ ] foo,        bar]` (8-space orphan skipped); same for `        - bar` and after a blank line
- B `[--,a]` → `[--,- a]`; B `[--]` no-op, 0 undo
- B `[foo,- [ ] ]` 1..1 no-op; 0..1 → `[- foo,- ]`

Guard (GuardExamples):
- B `[foo,<span x>]` 1..1 no-op; T same 1..1 → `[foo,- [ ] <span x>]`
- B `[foo,<span x>]` 0..1 → `[- foo,<span x>]`; again → `[foo,<span x>]`
- `<div>` no-op for T and B; B `- [ ] <div>` no-op; T `- [ ] <div>` → `<div>`
- T/B `[foo,,      bar]` 0..2 → `- [ ] foo` / `- foo`, 6-space code line untouched
- T `[- ,  ===]` 0..0 no-op; 0..1 → `[- ,  - [ ] ===]`

Accepted setext family, press 1 / press 2 (SecondPressExamples):
- B `[  - [ ] ,a,  ===]` 1..2 → `[  - [ ] ,a,  - ===]` / `[  - [ ] ,- a,  - ===]`
- T `[  - ,a,  - ]` 0..2 → `[  - [ ] ,a,  - [ ] ]` / `[  - [ ] ,- [ ] a,  - [ ] ]` (same with `<span x>`)
- T `[- ,  - ]` 0..1 → `[- ,  - [ ] ]` / `[- [ ] ,  - [ ] ]`
- T `[- ,  ===]` 0..1 → `[- ,  - [ ] ===]` / `[- [ ] ,  - [ ] ===]`
- T `[- ,  *,  - ]` 0..1 → `[- ,  * [ ] ,  - ]` / `[- [ ] ,  * [ ] ,  - ]`
- T `[> - ,a,>   - ]` 0..1 → `[> - ,- [ ] a,>   - ]` / `[> - [ ] ,- [ ] a,>   - ]`
- T `[> - ,\ta,>   - ]` 0..2 → `[> - ,\ta,>   - [ ] ]` / `[> - [ ] ,\ta,>   - [ ] ]`
- T `[> - ,a,  ===,>   - ]` 0..3 → `[> - ,a,  ===,>   - [ ] ]` / `[> - [ ] ,a,  - [ ] ===,>   - [ ] ]`
- T `[> - ,a,b,>   - ]` 0..2 → `[> - ,- [ ] a,- [ ] b,>   - ]` / `[> - [ ] ,- [ ] a,- [ ] b,>   - ]`
- Not in the family (strips normally): T `[  - ,> a,  - ]` 0..2 → `[  - [ ] ,> - [ ] a,  - [ ] ]` / `[  ,> a,  ]`

Strips that change block type (StripExamples):
- T `[- [ ] a,- ]` 0..0 → `[a,- ]` (a becomes a setext heading); again → no-op
- T `[- [ ] > a,- ]` → `[> a,- ]` → `[> - [ ] a,- ]`
- T `[- [ ] ```,- ]` → `[```,- ]` → no-op
- T `[- [ ] [x] a,- ]` → `[[x] a,- ]` → no-op
- B `[- a,- ]` 0..1 → `[a,]` → `[- a,]`

Parser rejects the marker (DisagreementExamples):
- `[foo,* ]` line 1: T/B no-op; T 0..1 → `[- [ ] foo,* ]`
- `[foo,    - bar]` line 1: T/B no-op
- `[+ ,  [x] a]`: both lines, T/B no-op
- `[foo,    bar]` line 1: T/B no-op; T 0..1 → `[- [ ] foo,    bar]`
- ↩ unparsed `* `@2 → `[* ,""]`; @0 → `["",* ]`
- ↩ unparsed `    - bar`@9 → `[    - bar,""]`; @7 → `[    - b,ar]`; @5 → `[    -, bar]`
- ↩ parsed `* `@2 → `[""]`; parsed `    - bar`@9 → `[    - bar,    - ]` (1,6)
- T quoted unparsed `> * ` no-op; ↩@4 → `[> * ,> ]` (1,2)
- ↩ `>     - bar`@11 → `[..,> ]`; @9 → `[>     - b,> ar]`; @0 → `["",..]`; @2/@4/@6 → `[> ,>     - bar]`
- ↩ `> > + `@6 → `[> > + ,> > ]` (1,4); `> >   * `@5 → `[> > ,> >   * ]` (1,5)

Enter (ContinueExamples):
- `- [x] foo`@9 → `[..,- [ ] ]` (1,6); `  * [-] foo`@11 → `[..,  * [ ] ]` (1,8)
- `- [ ] buy  milk`@9 → `[- [ ] buy,- [ ] milk]` (1,6)
- `> - [ ] foo`@11 → `[..,> - [ ] ]` (1,8)
- `> `@2 → `[""]`; `> > `@4 → `[> ]`; `> > - `@6 → `[> > ]`
- `> some text`@11 → `[..,> ]`; @6 → `[> some,> text]`; @0 → `["",..]`; @1 → `[> ,..]` (1,1)
- `> hello  world`@7 → `[> hello,> world]`
- `>   foo`@3 and @2 → `[> ,>   foo]`; @5 → `[>   f,> oo]`
- `> > a`@3 → `[> > ,> > a]`; @0 → `["",..]`; @2 → `[> > ,..]`
- quoted heading `> # foo`@0 → `["",..]`; @1 → `[> ,..]`; @7 → `[..,> ]`
- quoted code `>   x = 1`@3 → `[>  ,>  x = 1]`; quoted fence `> ````@5 → `[..,> ]`
- `- [ ] foo`@0 → `["",..]`; @6 → `[- [ ] ,- [ ] foo]`; `  - foo`@1 → `["",..]`
- `- [ ] `@6 → `[""]`; `  - `@4 → `[""]`; `> - [ ] `@8 → `[> ]`
- nested `    - [ ] ` (parent `  `)@10 → `[  - [ ] ]` (0,8); nested `   - ` (parent none)@5 → `[- ]`
- `\t+ foo`@4 → `[\t+ f,\t+ oo]`; `foo`@1 → `[f,oo]`; `1. foo`@6 → `[..,""]`
- code `- [ ] foo`@9, `title: x`@8, `<div>`@5 → `[..,""]`; `> 1. foo`@8 → `[..,> ]`

Tabs (WellFormedExamples, TabOutdentExamples):
- Parent found: `\t- ` under `  `; ` \t- ` under `  `; `\t\t- ` under `\t`; 8 spaces `- ` under `\t`; `> \t- ` under none; `>   \t- ` under 5 spaces
- No parent: `  - ` under `\t`; `    - ` under `\t`; `\t- ` under 4 or 5 spaces; `> \t- ` under 3 spaces
- Outdent: `\t- ` (parent `  `) → `  - `; `\t- [ ] ` → `  - [ ] `; `\t\t* ` (parent `\t`) → `\t* `; `> \t- ` → `> - `

Caret (ToggleCaretExamples), (0,col) before → after:
- T `foo` 1→7, 2→8, 5 (past end)→11; T `- [ ] foo` 2→0, 7→1, 12 (past end)→6; T `- [ ] ` 6→0; T `- ` 2→6
- T `> foo` 0→8, 1→8, 3→9; T `> - [ ] foo` 0→2; B `>   foo` 3→6; T `  foo` 0→8; T `  - foo` 1→8
- T `  - [x] foo` 1→2; B `  - [x] foo` 5→4; T `# foo` 3→3; B `[a,> - [x] foo]` (1,9)→(1,5)
- T `[foo,    > a]` 0..1: (1,0)→(1,12), (1,5)→(1,12)

## Wrong models (113 theorems; every statement has at least one)
- Shape: strip keeps bullet; drops indent; always `-`; keeps wide gap; no gap after box; loses quote prefix.
- Eligibility: toggles code; toggles headings; converts numbered; converts blank; acts past the selection; toggles each line separately; undo step on a no-op.
- Order and guard: judges every line before the edit; bottom-up; converts lines the parser rejects; item-only guard (lets `- <span x>` through); strips top-down; ignores quote depth (test parser only).
- Parser disagreement: toggle or Enter trusts the line's shape; rejected quoted marker loses the quote or continues as a list.
- Enter: copies `[x]`; drops indent; keeps moved spaces; strips spaces before text; splits before text; clears instead of outdenting; fixed 2-byte outdent; no exit on marker-only; blank quote line stays; drops all quote levels; plain split in quotes; drops nested quote; empty line above quoted text or fence; prefix above at column 0; quoted code loses prefix; continues lists in code; splits one byte late.
- Tabs: compares bytes; 8-wide tabs; counts tabs from the content.
- Caret: never moves; stays in the prefix; stays in the indent; judged on the pre-edit document.
