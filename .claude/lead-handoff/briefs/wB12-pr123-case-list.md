# PR #123 sign-off case list (stage 1: statements only, no Rust)

`|` = caret. Esc = `Esc`, `Ctrl-[` or `Ctrl-C` unless named. Offsets are UTF-8 bytes. `é` = `e` + U+0301 (one cluster).

## Rule (SPEC Vim, Escape bullet after the stack)

Leaving Insert or Replace at stack level 5 steps the caret back one grapheme cluster. Never inside a cluster, never before column 0, never onto the previous line. A counted session first repeats its typed text count − 1 more times, and the caret lands one cluster back from the end of the repeated text. Ctrl-C and Ctrl-[ behave exactly as Esc, count included. Level 4 (cancelling a pending key in Insert) does not move the caret. Syntax reveal refreshes at once (app-side; one test in stage 2).

## Statements (7, stated; proofs are stage 3)

- EscLandsOneClusterBack: caret after column 0 and at or before the line end → lands on the previous grapheme boundary, on the same line, one cluster column left (or the start of the cluster it sits inside, same column).
- EscStaysAtLineStart: caret at column 0 (including an empty line) → stays.
- EscInLineBreakLandsOnLastCluster: caret inside a line break (only reachable when a typed `\r` joins a following `\n`) → last cluster of the line, or the line start when the line is empty.
- EscExitRepeatsCount: leaving Insert or Replace with any of the three keys → the modal result is the existing Esc stack's, mode Normal, repeat = count − 1 copies of the typed bytes at the caret (none when that is zero bytes), landing target = caret + repeated bytes.
- EscExitAliasesAgree: Ctrl-[ and Ctrl-C give exactly Esc's result in every state, count included.
- EscReplaceExitsAsInsert: Replace gives the same repeat and landing target as Insert.
- EscNoExitNoStep: any other mode, a pending key, or a key that is not Esc → Esc stack unchanged, no repeat, no caret move.

Well-formedness: buffer well-formed; target within the buffer; a confirm prompt is only active in Command-line; count ≥ 1.

## Owner cases (pinned, proved by evaluation)

- `foo|` → on the last `o` (2). `fo|o` → on the first `o` (1). `|foo` → stays (0).
- Empty line `|` → stays (0); empty middle line `a\n|\nb` → stays (2).
- After `a` on `f`: `f|oo` → back on `f` (0).
- `日本|` → on `本` (3).
- Replace: `foo|` → 2, `fo|o` → 1, `日本|` → 3.
- `3ix` Esc → `xxx`, caret on the last `x` (2).
- `3ix` Ctrl-C and `3ix` Ctrl-[ → identical to Esc (`xxx`, caret 2).

## Extra pinned cases

- Aliases: Ctrl-C / Ctrl-[ on `fo|o` → 1; Ctrl-C on `|foo` → 0; Replace Ctrl-C `日本|` → 3.
- Clusters: `é|` → 0; `aé|` → 1; `é|x` → 0; `日|本` → 0; a lone combining mark at line start `◌́|` → 0; `a\n日|` → 2.
- Lines: `a\n|b` → stays (2); `ab\r\n|c` → stays (4); `ab\r\nc|` → 4; `ab\r\n|` → 4.
- Counts: `2iab` → `abab`, caret 3; `3i日` → `日日日`, caret 6; `2ix` before `y` → `xxy`, caret 1; `2ia⏎` → `a\na\n`, caret 4 (column 0 of the new empty line); `3i` with nothing typed → nothing repeated, caret 0; `1ix` → no repeat, caret 0; `2ia` typed before a combining mark → `aa◌́`, caret 1 (the mark joins the repeated `a`); Replace `3Rx` repeat and caret equal Insert `3ix`.
- Pending key in Insert: Esc cancels it, stays in Insert, no caret move.
- Visual, Search, Command-line, Normal, or a non-Esc key: no step.

## Wrong models (each refuted by a theorem and by the bounded check)

- No step: `fo|o` stays at 2; `f|oo` stays at 1 (this is the current Rust).
- Byte step: `日本|` → 5 (inside `本`).
- Step across a line: `a\n|b` → 0 (onto the previous line).
- Ctrl-C skips the count: `3ix` Ctrl-C → `x`, caret 0 (stock Vim's Ctrl-C behaviour).
- Replace not stepping: Replace `fo|o` → no move.
- Lands before the repeat: `3ix` → caret 0.

## Bounded exhaustive check (`#guard`, runs in `lake build`)

- Landing: every text of at most 2 lines, each at most 3 characters over {`a`, `日`, U+0301}, joined by LF or CRLF (3,240 texts), at every byte offset including non-boundaries (40,884 cases).
- Exit: every mode, 4 pending shapes, confirm/search/undo flags, 7 keys, caret 0–3, typed 0–3 bytes, count 0–3, both `clear_search_on_esc` values (258,048 cases).
- End to end against an independent string reference: base texts of at most 2 lines of at most 2 characters (182), every insert caret, typed text up to 2 characters over {`a`, `日`, U+0301, LF}, counts 1–3, buffer re-segmented after the repeat (52,731 sessions), for Insert and Replace with each key.
- Every wrong model above fails at least one check.

## Open decisions

1. Which commands take an insert count: `a`, `A`, `I`, `o`, `O`, `R` (Vim: all of them; `3o` opens three lines). The brief settles `3i` only.
2. `3Rab` in Replace: the model repeats by inserting count − 1 copies at the caret after the replaced text (as Vim does). Confirm.
