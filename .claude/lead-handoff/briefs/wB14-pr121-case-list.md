# PR #121 sign-off case list (stage 1: statements only, no Rust)

PR #150, head e3b53f6.

Positions are character indices into the text shown (0-based); `/` is a line break. `.` is dot-repeat. Clusters are grapheme clusters; `á` is `a` + U+0301 (one cluster).

## Rules (SPEC Vim, two new bullets under "Undo & semantic dot-repeat")

- Visual `d`/`x`, `c`/`s`, `>`, `<`, `~`, whether the selection came from the keyboard or the mouse: `.` repeats from the caret over the same extent. On one line: the same number of clusters. Across lines: the same number of lines, and on the last line the same number of clusters counted from that line's start. Linewise: the same number of lines. Visual `c` repeats its typed text. The repeat stops at the line end and the buffer end. A count on `.` is ignored, as Vim does.
- Replace `R`: `.` overwrites as many clusters as the net typed text has, and appends the rest once the line ends. Backspace restores what it overwrote, removes a character typed past the line end, and does nothing at the session start. `.` uses the net text. A count on `.` repeats the text and is kept for later `.`. `3R xy Esc` overwrites six characters (Vim 9.1 behaviour; see open decision 1). A session with no net text keeps the previous change.

## Statements (lean/AnthologyVim/DotRepeat.lean; proofs come in stage 3)

- VisualCharRecordsExtent: a charwise selection records the extent of its range, using the existing `recordExtent` (the same one that typing over a mouse selection records).
- VisualLineRecordsLines: a linewise selection records its line count (last line minus first line).
- VisualRecordIgnoresOrigin: a mouse-made selection records exactly what the same keyboard selection records.
- VisualChangeIsTypeOver: Visual `c` records exactly the extent and typed length that typing over the same range in Replace records.
- VisualCharRepeatsExtent: a charwise `.` targets the span from the caret to `extentEnd` (the existing clamped extent end), with the same operator and the same typed text.
- VisualCharRepeatIsKeyboardSelection: that target is exactly what a keyboard `v` selection selects, from the caret to the cluster before the end.
- VisualLineRepeatsLines: a linewise `.` targets the caret's line through min(line + count, last line), which is exactly what a keyboard `V` selection of those lines selects.
- ReplaceRepeatOverwrites: a Replace `.` overwrites from the caret to `extentEnd` over count × net clusters on one line, and inserts count × net bytes.
- ReplaceRepeatStopsAtLineEnd: the same end written out as line start + the width of min(column + count × net, line length) clusters.
- ReplaceBackspaceStopsAtStart: Backspace with nothing typed changes nothing and makes no edit.
- ReplaceBackspaceUndoesKey: typing one cluster and then pressing Backspace returns the session to where it was, and restores the overwritten bytes (or removes the appended ones).
- ReplaceRecordsNetText: the recorded text is the typed keys, with each Backspace removing the last key kept.
- DotCountRepeatsReplace: `k.` repeats with count k and stores k; a plain `.` uses the stored count.
- DotCountIgnoredForVisual: any count on `.` after a Visual operator gives the same result as a plain `.`.
- CountedReplaceOverwrites: leaving `kR` overwrites (k − 1) × net more clusters from the caret and records the net text with count k. A session with no net text keeps the previous change.

Well-formedness (one shared `DotWF`): the buffer is well-formed, offsets sit on grapheme boundaries, and counts are at least 1.

## Owner cases (pinned by theorems, evaluated by the kernel)

1. `abc def ghi`, `v e d` → ` def ghi`; `.` at 0 → `f ghi`.
2. `a/b/c/d/e`, `V j d` → `c/d/e`; `.` at 0 → `e`.
3. `abcd/efgh/ijkl/mnop`, `v` from `b` to `f`, `d` → `agh/ijkl/mnop`; `.` on `g` → `akl/mnop` (2 lines, 2 clusters on the last line).
4. `abc def ghi`, `v e c XY Esc` → `XY def ghi`; `.` on `d` → `XY XY ghi`.
5. `a/b/c/d`, `V j >` → `  a/  b/c/d`; `.` on `c` → all four lines indented.
6. `abcdefghij`, `R xy Esc` → `xycdefghij`; `.` on `e` → `xycdxyghij`.
7. `abc`, `R` on `b`, `xyz Esc` → `axyz`; `.` at 0 → `xyzz`.
8. `abcdef`, `R xyz BS BS Esc` → `xbcdef`; `.` on `c` → `xbxdef`. `R` on `b`, then `x BS BS BS q` → `aqcdef` (the extra Backspaces do nothing; Vim would give `qbcdef`).
9. `R xy Esc`, then `3.` on `d` → `xycxyxyxyj`. `3R xy Esc` → `xyxyxyghij`; on `abc` → `xyxyxy`; then `.` on `g` → `xyxyxyxyxyxy` (count 3 kept). `2R xy BS Esc` → `xxcdefgh`.
10. Mouse selection followed by `d`, by Visual `c`, or by `V…d`: identical to cases 1, 4 and 2.

## Extra pinned cases

- End of line and end of file:
  - `abcdef`, `v l d`, then `.` on `f` → `cde`.
  - `a/b/c`, `V j d`, then `.` → empty.
  - `a/b/c`, `V j >`, then `.` on `c` → only `c` is indented.
  - `ab/c`, `v` from `b` to `c`, `d` → `a`; `.` → empty.
  - `ab/cd/ef`, `v` from `a` to `c`, `d` → `d/ef`; `.` → `f`.
  - `abcd/efgh/ij/mnop`, `v` from `b` to `h`, `d` → `a/ij/mnop`; `.` at 0 → `/mnop` (stops at the end of the short line and keeps its line break).
  - `.` on the final `p` with a 2-line extent → deletes only `p`.
  - `ab//cd`, `v` from `b` to the empty line, `d` → `acd`; `.` → empty.
  - `abcd/efgh`, `v` from `b` to `f`, `c X` → `aXgh`; `.` on `h` → `aXgX`.
- Clusters:
  - `日本語x`, `v l d` → `語x`; `.` → empty.
  - `áb́cd`, `v` over the 2 clusters, `d` → `cd`; `.` → empty.
  - `ab/日本語`, `v` from `b` to `本`, `d` → `a語`; `.` → empty.
  - `~` over `日本`, then `.` on `ab` → `AB`.
  - `c é` over `日本` in `x日本` → `xé`; `.` at 0 → `é`.
- Replace:
  - `ab/cd`, `R` on `b`, `xyz BS BS Esc` → `ax/cd`; `.` on `c` → `ax/xd`.
  - `abc/de`, `R` on `b`, `xyz Esc`, then `.` on `d` → `axyz/xyz` (appends past the line end).
  - `日本語`, `R x Esc`, then `.` on `本` → `xx語`.
  - `R 日` over `á`, then `.` over `b́` → `日日c`.
  - `R 日x` on `abc`, then `2.` on `c` → `日x日x日x`.
  - Typing past the end, then Backspace: `ab` + `xy BS` → `abx`.
  - Four Backspaces after three keys → text unchanged.
- CRLF (`ab\r\nc`, byte-level): Replace `.` over 3 clusters from `b` stops before the `\r\n`; a charwise one-line extent stops before it; a 2-line extent reaches `c`; linewise takes the `\r\n`; a selection ending on the `\r` includes the whole `\r\n`.
- Counts: `3.` stores 3 and a later plain `.` keeps it. An empty session keeps the previous change. `3.` after a Visual `d` gives the same result as a plain `.`.

## Wrong models (each refuted by a theorem and by the bounded check)

- Visual operators record nothing (today's bug: `.` does nothing).
- Mouse selections record nothing.
- Counts bytes, not clusters (`日本` records 6).
- Drops the head cluster (`v e d` repeats 2 of 3).
- Linewise repeats one line; `>` and `<` repeat one line.
- Visual `c` repeats without its text.
- Linewise not clamped at the last line (deletes nothing).
- A count on Visual `.` multiplies the extent.
- The existing extent wrongs: running past the line end, stopping at the caret on overflow, spilling on the last line, taking the column from the caret, no clamp at the buffer end.
- Replace `.` inserts instead of overwriting (today's bug).
- Replace `.` spills over the line break into the next line.
- Replace counts typed bytes, not clusters.
- Backspace at the session start deletes the character before it.
- Backspace only moves the caret (today's Rust).
- Records every typed key, ignoring Backspace.
- A count on `.` is ignored; or it is used once but not kept.
- `3R xy Esc` inserts the extra copies.

## Bounded exhaustive check (`#guard`, runs in `lake build`)

- Record: every LF text of at most 2 lines, each at most 3 characters over {`a`, `日`, U+0301} (1,640 texts). Every anchor and head boundary, charwise and linewise, with `d`, `c` (3 bytes) and `>`, from keyboard and mouse. Checked against an independent reference on lines of clusters, plus the four record statements on each case.
- Repeat: every text of at most 3 lines, each at most 2 characters (2,379 texts). Every caret boundary, extents of 0–2 lines × 0–3 clusters, charwise and linewise, with `d`, `c 日x`, `>` and `~`. Checked against an independent string reference, plus the three repeat statements and the count statement on each case.
- Replace session: every text of at most 2 lines, each at most 2 characters (182 texts). Every start caret, and every key sequence of up to 4 keys over {`x`, `日`, BS} (121 sequences). Checked against a string reference of Replace, with counts 1–3 on exit. Each counted session is also checked equal to `R…Esc` followed by `k.` from the start. The four session statements are checked on each case.
- Replace `.`: the same 182 texts, every caret, 6 net texts, stored counts 1–3, and `.` with no count or with 1–3. The three repeat and count statements are checked on each case.
- Every wrong model above fails at least one check.

## Open decisions

1. `3R xy Esc`: the brief says Vim overwrites 2 characters and inserts the rest. Vim 9.1 (`vim -u NONE`) overwrites 6: `abcdefghij` → `xyxyxyghij`. (If it inserted the copies, the result would be 14 characters long.) This PR pins the Vim 9.1 behaviour, which also matches ruling 9's `3.`. PR #148 (#123) says the opposite: it inserts count − 1 copies, "as Vim does". The two PRs need a single answer.
2. A count on `.` after a Visual operator is ignored, as in Vim 9.1 (`v l d 3.` deletes 2). The brief does not cover this.
3. Blockwise Visual (`Ctrl-V`) `.`: the brief does not cover it, so it is not modelled. Vim repeats with the same width and height.
4. Vim differs at two clamps, where this PR keeps the existing SPEC rule:
   - When the last-line column is past the end of a shorter line, Vim also deletes the line break: `abcd/efgh/ij/mnop` → `mnop` in Vim, `/mnop` here.
   - Past the last line, Vim deletes backwards on the last line; here the repeat runs to the buffer end.
5. The caret position after `.` is not pinned here. For `c` and `R` it stays with #123's step-back rule.
6. Replace with Enter, or with multi-character text input (paste, IME): the engine does not support these in Replace today, so they are out of scope.
