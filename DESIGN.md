# Anthology — UI design spec

Source of truth for building Anthology's UI. Values live in `crates/anthology-app/tokens.json`; this file holds behaviour.

Principles: native macOS (traffic lights, system UI font for chrome, no hamburger menus, no web-style hover cards), keyboard-first,
calm and dense. The text is the hero. No gratuitous icons, gradients or shadows; shadows only on floating things (`elevation.e2`).
Never show a half-built list that looks complete.

---

## 1. Window and layout

- One vault per window. Native title bar holds the traffic lights, then the tab strip, then right-aligned icon toggles:
  Agenda, Backlinks, Previous versions.
- **The fuzzy finder is the primary navigation.** An optional file tree sidebar exists, hidden by default (section 7a).
- **Right side panel** (`size.side_panel_w` wide, `surface-2`): one panel with a segmented control **Backlinks | Versions** (on/off/count) and key hint. Toggled from the title bar or keys.
- **Buttons:** variants `primary`, `secondary`, `ghost`, and `destructive`; `size.button_h` / `size.button_lg_h` high; with key hint where applicable.
- Editor column max measure `type.body.max_measure`, centred. Status bar (`size.statusbar_h` high): vault name · snapshot state · position · word count · mode ("Live preview" / "Source"), all `text-3`. When Vim mode is enabled, the status bar adds a mode indicator (`NORMAL`, `INSERT`, `VISUAL`, `V-LINE`, `V-BLOCK`, `REPLACE`) and pending key/count sequence (§9a).
- The caret blinks (about 530 ms on, 530 ms off); it is solid while typing or moving and for 500 ms after, solid during IME composition, and hidden when the window is not focused.
- **Snapshot state.** Anthology never commits to a branch: snapshots go to a hidden ref, and fresh vaults have no branch. Show "Snapshot 4 min ago", or "No snapshots yet". Only when the vault is an existing Git repo, prefix the current branch: "main · snapshot 4 min ago".
- **Popover placement (global).** Every popover — the `@` date popover, the math chip, the `[[` link picker and any future popover — opens below its anchor and **flips above when it would not fit in the window**. Popovers never clip.
- **Tabs and splits.** ⌘\ splits right; each pane has its own tab strip (`size.pane_tab_h` high). Unsaved tabs show a dot in place of `×`. Inactive pane content is not dimmed beyond a subtle opacity (0.92).

## 2. Editor: live preview

### Reveal rules
- **Inline spans** (link, `**bold**`, `` `code` ``, `$math$`) reveal individually when the caret is inside that span; the rest of the line stays rendered.
- **Block syntax** (`#`, list markers, `- [ ]` and task tokens, code fences, `$$`) reveals for the whole line the caret is on.
- Revealed syntax: `type.syntax_revealed` (mono, in `syntax`). Content keeps its styling (bold stays bold, link label stays `link`-coloured).
- **Revealing inline math reflows the line.** Raw TeX has a different width from the rendered box; do not try to hide this.
- Cursor line gets a `cursor-line` background tint.
- **Multi-click:** double-click selects a word (a run of letters, digits and `_`, or a run of punctuation, whitespace or emoji) and triple-click the whole logical line; dragging or Shift-clicking after either extends by that unit, double-clicking a pill reveals it and selects its raw token, and checkboxes stay toggles.

### Title
- The filename without `.md`, in the H1 style, above the text. Wraps like a heading; a right-to-left title is right-aligned. Every pane on the note shows the same title.
- **Editing:** the caret goes into the title itself: no box, no field. All panes keep the old name until the commit.
- **One line under the title while editing** (a small popover, `e2`, placed by the global rule in §1), only when there is something to say:
  - the name will change: `↩ rename and update 14 links · esc cancel`; without links, `↩ rename · esc cancel`;
  - a character cannot be in a filename: `Will be named "AB"`;
  - the name cannot be used, in `danger`, as soon as that is known: `A note called "Shrinkage" is already in this folder` · `Enter a name` · `This note is read-only` · `Still indexing. Try again in a moment` · `This disk can't rename notes safely` · `The heading can't hold this name` · `This disk treats that as the same name` · `Couldn't rename this note`.
- **Leaving with a name that cannot be used:** the old name returns and the same message shows as a toast. While indexing, the typed name and the message stay instead.
- **New note:** the caret is in the empty title, with the placeholder "Untitled" in `text-3`.
- **First heading equal to the filename:** only the title shows; the heading's line appears, in its usual caret-inside form, while the text has the focus and the caret or a selection is on it, and always in Source mode (SPEC "Title").

### Elements
| Element | Caret elsewhere | Caret inside |
|---|---|---|
| Heading | styled heading | `## ` prefix shown |
| Link `[label](<../Projects/My Note.md>)` | label only, `link` colour, 1px underline `link-underline`, offset 3 | full syntax revealed |
| Inline math | typeset (TeX quality) | raw TeX + **math chip** (below) |
| Display math `$$…$$` | typeset, centred, `type.math_display.space_above` / `space_below` | raw TeX for the block |
| Broken math | raw TeX in `danger`, wavy underline `danger-line`, tooltip with the error | **no error styling** |
| Frontmatter | one line: `› Properties · tags research, risk · aliases LRCE` (`type.ui_row_secondary`) | raw YAML in mono |
| Code block | `code-bg`, `radius.lg`, language label top-right | fences revealed |

Typeset math uses **STIX Two Math** (OpenType MATH table, SIL OFL, bundled): its weight and x-height sit well beside Source Serif 4. Scale is in `tokens.font.math`.
- **Render fallback notice:** single state (`size.render_notice_h` high): `warning` icon + one line on `warning-soft`; region below is plain text.

### Math chip
Small popover (`e2`) just under the caret line while the caret is inside inline math, showing only the render (no hint text). Follows the caret, not the mouse; placement follows the global popover rule (§1).
- TeX valid → live render.
- TeX currently broken → **last good render at `opacity.stale_math_render`**, or nothing if there has never been a good render. Never error styling while the caret is inside.
- Errors (red raw TeX + tooltip) appear only after the caret leaves the span.

## 3. Tasks

On disk: `- [ ] Draft storage engine spec @sched(2026-12-03) @due(2026-12-05) @every(1w) !high #ml`.
States `[ ]` open, `[x]` done (`accent` fill; struck through, `text-2`), `[-]` cancelled (dash; struck through, `text-3`). Checkbox size: `size.checkbox` in editor, `size.checkbox_agenda` in Agenda.
In the editor, clicking a checkbox toggles it as ⌘↩ does and ⌥-click cancels it as ⌥⌘↩ does (SPEC "Tasks").
Completing a repeating task in the editor: the checkbox shows done for about 600 ms and then returns to open, the advanced date pills flash `accent` once, and a toast says "Done · next {date}" (⌘Z undoes it).

### Pills
- A token shows as raw text only while the caret or a selection is inside it; every other token stays a pill, also on the caret's line. A revealed token is edited as text (or via `@`): `@key(value)` in the pill font with `syntax` colour and value in `text-2`, `!high` amber, `#tag` in `text-2`, and typing `@…` gets an accent underline.
- Pill kinds: scheduled (calendar icon), due (flag icon), repeat (↻), done (✓), priority, #tag.
- Labels: dates read `Today`, `Tomorrow` or `Dec 5`, with the year only outside the current year (`Dec 5, 2027`); repeats read `↻ every 2w` / `↻ after 1w`; the completion date `@done(date)` written on check-off reads `✓ Today` / `✓ Dec 14` / `✓ Dec 14, 2027`.
- At rest: hairline `pill-border`, `pill-text`, no fill. The done pill is quieter still: no outline, no fill, `text-3` text, on every line. Colour only for: overdue due date (`danger` on `danger-soft`), `!high` (`warning`), today (`accent`); each of these has a thin outline in its `-line` token. `!low` uses a dashed border. #tags use `tag-bg` fill, no outline.
- **The only pill interaction: click opens the `@` date popover** for that token. Open state: `accent-soft` fill, `accent-line` border. There is no keyboard focus onto pills (⌥→ is word-right).
- On done and cancelled lines, pills and #tags are struck through and drop their state colours.

### `@` date popover
Typing `@` on a task line opens it, anchored at the token. Placement follows the global popover rule (§1).
- Kind toggle **Scheduled / Due / Repeat** (⇥ cycles). Kind is auto-detected from input ("due fri", "every mon").
- Parsed header: date (16/600), relative hint ("in 7 days"), and the **exact canonical token that will be written** (`writes @sched(2026-12-08)`).
- Month calendar: today has an `accent-line` ring; chosen day is filled `accent`. ↑↓ ±1 day, ⌥←/→ month.
- Inputs: "next tue", "+3d", "every mon", "dec 5".
- ↩ writes the canonical token. **Esc keeps the typed text as plain text.**
- **Unparseable input** ("dec 32"): no red. Header "Not a date yet" + the input; token line "writes nothing · ↩ does nothing"; ↩ hint greyed; "Did you mean" suggestion pills (↑↓ moves through them); calendar shows no selection.
- `@` followed by words that never became a token is prose. No flag, ever.

### Invalid tokens (token-shaped but unreadable)
Come from hand edits, other editors or sync: e.g. `@due(2026-02-30)`, `@sched(fri)`, `@every(0w)`.
- A token is invalid when its name is `sched`, `due`, `every`, `after` or `done` and its argument is not a valid date or interval. Only closed `@name(…)` tokens on task lines are checked, so a token being typed is never flagged.
- Raw token in the pill font, `danger`, wavy underline under the token's own glyphs, tooltip = the message (section 8). Shown **in place of a pill** (a pill implies validity). It keeps this look with the caret on the line or inside the token, so the flag clears the moment an edit fixes it. On done and cancelled lines it keeps `danger` and the strike runs through it.
- Click → `@` popover prefilled with the raw argument, kind set from the token. While open the token shows the pill open state (accent), not red.
  Footer: `↩ replace token` · `↑↓ suggestion` · `⌫⌫ remove token` (backspace in the empty field) · `esc leave as is`.
- Removal is undoable: ⌘Z in the editor; from the Agenda, the standard write-back toast with Undo.
- **Unknown token names** (`@foo(x)`) are plain text, never errors.
- Agenda places such a task **as if the bad token weren't there** (section 4).

## 4. Agenda

Toggle **⌘J**. Opens as a tab. Title "Agenda" + date; summary "N open tasks in M notes".

Sections, in order (all section headers are collapsible — collapsed/expanded — showing their count and `· ⚠ N` when N > 0; headers are stops in the ↑↓ list, where ← collapses and → expands, same as the file tree; no global chord since ⌘. is macOS Cancel):
1. **Overdue**: past due date. Header and rule in `danger`. Row shows "Due Nov 28 · 3d" in `danger`, weight 500.
2. **Today**: placed today, plus missed scheduled tasks rolled forward with muted "Scheduled 3d ago".
3. **Upcoming**: every future task, grouped by date subheaders ("Thu Dec 3 · in 2 days"), no horizon.
4. **Inbox / Unscheduled**: no dates. Collapsed by default.

Order within a section: `!high` > `!med` > none > `!low`.

Row (`size.agenda_row_h` high): priority mark (`!` amber for high, `↓` faint for low, blank otherwise) · checkbox · title · ↻ if repeating ·
inline **#tags only** as badges (never inherited frontmatter tags) · when-label · source note name (right, `text-3`).
- When-label: overdue as above; Today rolled-forward "Scheduled Nd ago"; **if placed by scheduled date and a later due date exists, show "Due <date>"** (Today and Upcoming), so deadlines are never invisible.
- Selected row: `accent-soft`, shows key hints.
- Invalid token on the line: small ⚠ in `danger` after the title; tooltip `{token} ignored · {message} · click to open the line`; click opens the source line.

### Problem counts on collapsed sections
Any collapsed section containing flagged tasks shows `· ⚠ N` in `danger` after its count ("Inbox 12 unscheduled · ⚠ 1").
Clicking it expands the section and scrolls to the first flagged task. **When N = 0, show nothing** (never "⚠ 0").

### Keys (footer always shows them)
| Key | Action |
|---|---|
| ↑↓ | move (rows and section headers) |
| ← / → | on a section header: collapse / expand |
| ␣ | **Done.** Non-repeating: `[ ]`→`[x]`. Repeating: completes the current occurrence and **advances its dates in place**; no completed copy is written. Animate the row as "↻ Moved to <date>" (`success-soft`) then move it; do not animate a disappearing done row. |
| D | Defer: opens the `@` popover on Scheduled |
| ⇧D | Defer by one day |
| X | Cancel: always `[ ]`→`[-]`. On a repeating task this **ends the whole series**; the line keeps its @every/@after and date tokens; the row leaves the Agenda. |
| ↩ | Jump to the source line |
| ⌘J | back to editor |

Skipping one occurrence = ␣ or D; there is no separate skip.

**Defer is rescheduling, never moving a deadline.** D and ⇧D always write `@sched` (adding one if absent) and never touch `@due`.
Toast: "Moved to Tue Dec 8". If the new `@sched` lands after `@due`, allow it: the row shows its "Due <date>" label as usual and goes Overdue when the due date passes.

### Write-back toasts
Toasts float bottom-centre, `space.s4` above the footer. While one is shown, the list gains a bottom inset of `size.toast_h` + `space.s4`, so no row (including a collapsed section's ⚠ count) sits under it.
Every Agenda write-back (done, defer, cancel, token removal) shows a brief toast naming what changed, with an **Undo button** (never bound to ⌘Z, which belongs to the text buffer). After Undo, the row changes back when the write finishes. If Undo cannot restore the line safely (SPEC "Write-back"), nothing changes and an error toast says "Can't undo: the note has changed", with an "Open line" button.
- "Done · Weekly review moved to Tue Dec 8" · "Moved to Dec 8" · "Removed @due(2026-02-30) from Submit grant report"
- Ending a repeating series uses the heavy variant: ✕ icon in `danger`, 3px `danger` inset edge, outlined Undo: "Ended series: Weekly review · won't recur".

### Repeats that would overflow
- Flagged up front (`RepeatPastMax`) when one repeat step from the task's current placement date passes 9999-12-31. Depends only on the line.
- A repeating task with no `@sched` and no `@due` is not checked up front; it advances from the completion date (today) and writes `@sched`.
- Backstop at check-off (`AdvancePastMax`): error toast "Can't advance: next date would be past 9999-12-31", **line unchanged, no Undo**, "Open line" button. Row stays. Both `RepeatPastMax` and `AdvancePastMax` display `"Repeat goes past 9999-12-31"` in token/error messages.

## 5. Finding things

All three are centred overlays (`e2`) over a `scrim`, top 64–76, `radius.xl`.

- **Fuzzy finder (⌘P)**, `size.palette_w` wide. Input 48 high, result count right ("5 of 1,284 notes"). Rows: icon · name with matched characters semibold + accent underline · folder path (`text-3`) · hints on the selected row.
  ↩ open · ⌘↩ open in split · **⇥ insert a link** to the selected note · typing `>` switches to commands.
  Last row: **Create note "<query>"** showing the **sanitized filename** it will create (sanitization, collision, and atomic creation rules in `SPEC.md`), in the current note's folder (vault root if no note focused). E.g. "Risk: Q4/review" → `Projects/Risk Q4review 2.md`.
- **Command palette (⇧⌘P)**: same shell; section labels ("Commands", "Recently used"); key caps right. ⌫ on empty input returns to files.
- **Full-text search (⇧⌘F)**, `size.search_w` wide: results grouped by note with match count; hit rows show line number + snippet with `selection`-highlighted match. Toggles Aa (⌥C) and Tasks only. **No regex in MVP** (the index can't do it at the sub-10 ms target).

## 5a. Backlinks

Right panel, Backlinks tab (⌥⌘B). **Linked mentions only** (no unlinked mentions). Entry: note title (13/600), folder (`text-3`), snippet in the body serif with the link styled. ↑↓ select · ↩ open · ⌘↩ open in split.

## 5b. Linking

**On disk, links are always standard inline Markdown:** `[label](<relative/path.md>)` for notes and `[label](url)` for URLs. No wikilinks are ever written. Reference-style links are not supported in MVP.
- Note paths are relative to the current note's folder and always in angle brackets. The label is the target note's title (its filename without `.md`) unless the user's selection supplies it.
- In labels, `[`, `]` and `\` are escaped with `\`. A URL containing spaces or parentheses is written in angle brackets: `[label](<url>)`.
- A typed or pasted URL is anything starting with a scheme (`https:`, `mailto:` …) or `www.`; `www.` gets `https://` prepended.
- After any insertion the caret sits just after the closing `)`. A standard or Vim Insert-mode caret sits between characters, so a caret at a span's edge (just outside `[` or `)`) does not count as inside it, and the new link renders at once. A Vim Normal-mode block cursor sits on a character, so a block cursor on `[` or `)` counts as inside and reveals the span (SPEC.md "Vim Mode Specification"), including after `gl` at the end of a line, where the Normal cursor rests on the closing `)`.
- Every insertion or edit is **one undo step** (⌘Z).

### ⌘K — link the selection
Opens the finder shell (§5) in **link mode**. Header line above the input names the action; input placeholder "Link to note or paste URL". Rows are notes (same fuzzy match and ranking as ⌘P). When the input holds a URL, the first row becomes "Link to <url>" and is selected.
| Context | Header | Choosing a note writes | ↩ on a URL writes |
|---|---|---|---|
| Text selected | Link "<selection>" | `[selection](<path.md>)` | `[selection](url)` |
| No selection | Insert link | `[Note title](<path.md>)` at the caret | `[url](url)` |
| Caret inside a link | Edit link "<label>" | label kept, target replaced | label kept, target replaced |
- Editing an existing link pre-fills the input with the current target as written (path or URL), fully selected.
- A selection spanning more than one line: ⌘K does nothing (system beep).
- ⇥ is not used in link mode (it means "insert link" only in plain ⌘P). Esc cancels with no change.
- Footer: `↩ link` · `esc cancel`.
- ⌘K does not clash with ⌥⌘K (conflict: Keep mine): different modifiers, and the conflict keys only act while the conflict banner is shown.

### `[[` — inline link picker
- Typing `[[` opens a small **inline picker anchored at the caret** (not the full finder); placement follows the global popover rule (§1). Text typed after `[[` is the query; the editor still shows it as typed.
- **Size:** `size.link_picker_w` wide; rows `size.link_picker_row_h`; at most `size.link_picker_max_rows` visible, then the list scrolls; no input field (the query lives in the text); one-line footer `↩ insert · esc keep text` (`type.ui_hint`).
- **Row anatomy:** doc icon · note title (`type.ui_row`, matched characters at `type.ui_row.match_weight` + accent underline) · folder path right-aligned, truncated from the left (`type.ui_row_secondary`). Selected row: `accent-soft`.
- **Empty query** (just `[[`): section label "Recent" and the most recently opened notes.
- **No match:** a single row "Create note '<query>'" with the sanitized filename it will create (same rules as the finder's create row). ↩ creates the note and inserts the link.
- ↑↓ select · ↩ or ⇥ insert. The `[[` plus the query is replaced by `[Note title](<path.md>)`.
- **Esc** closes the picker and leaves the literal text typed so far (`[[query`). Moving the caret out of the `[[…` run, or typing a newline, also closes it the same way.
- **Does nothing** inside code spans, fenced code, inline or display math, frontmatter, and an existing link's target `(…)`.

## 6. History and file integrity

### Previous versions (⌥⌘H, right panel "Versions" tab)
- Two sections: **Auto-snapshots** (clock icon) and **Git commits** (git icon, short hash + message). Each entry: timestamp, subtitle, `+N −M` badge (`diff-add-text` / `diff-del-text`, mono 11).
- While indexing: "Indexing history…" in place of the list.
- While previewing, the status bar's right side reads "Today 13:05 · read-only preview" in place of position, words and mode.
- Selecting an entry shows a **read-only preview** of that version in the editor with an info banner: "Previewing Today 13:05 · auto-snapshot · read-only" · **Back to current (esc)** (in Vim mode, the editor's last `Esc` level, §9a) · **Restore this version** (primary).
- **Large files:** non-Markdown files over 10 MiB are skipped in history; notes are always kept. Non-blocking notice in the Versions panel footer: "› 2 large files aren't kept in history" (`text-3`). Click or → expands an inline list (file name, size); ↩ on an item reveals it in Finder. Omit the notice when there are none.
- **Post-MVP, do not build:** diff toggle, side-by-side diff, timeline scrubber.

### Conflict and deleted-on-disk banners
- **Conflict banner:** shown when the file changed on disk while the buffer has unsaved edits. `warning-soft` banner: "This note changed on disk while you had unsaved edits. Nothing is lost until you choose." · Hide diff · **Take theirs (⌥⌘T)** · **Keep mine (⌥⌘K, primary)**.
  Inline diff **direction: disk → your buffer** (so "Keep mine" keeps the + lines). Diff: header with timestamps and +N/−M, collapsed unchanged-line gaps, line numbers, `diff-*-bg` lines, `diff-*-mark` changed words.
- **Deleted-on-disk banner:** shown when an open tab's file is deleted externally (clean or dirty), keeping the tab open: "Deleted on disk — [Save to recreate] [Close]". Autosave is paused while either banner is active (guard and resolution rules in `SPEC.md`).

### Non-UTF-8 files
Read-only. **Never guess an encoding.** Show the file with each invalid byte as a boxed hex marker (`badbyte`: `warning` text on `warning-soft`, `warning-line` border, `radius.byte_marker`, mono 0.62 em; tooltip with offset).
Banner (lock icon, `surface-2`): "Read-only: this file isn't valid UTF-8. Anthology can't edit it without risking your bytes. N invalid bytes are boxed below; the first is on line L." · **Reveal in Finder**. Tab shows a lock icon. Status bar "Not UTF-8 · read-only · N invalid bytes".
Post-MVP: "Save UTF-8 copy…".

### Online-only files (iCloud / Dropbox evicted)
- Non-blocking info banner across the window, under the title bar: "N files are online-only. Set this folder to Keep Downloaded. Renames don't update links in files Anthology hasn't read." · Show in Finder · × (dismiss for this session; it returns on next launch while any file is still evicted).
- Opening an evicted note downloads it. Its tab shows a **downloading** state: a small determinate ring (`accent`) in place of × and the name in `text-3`; the editor area shows "Downloading from iCloud…" centred, with no content until the file is complete. On failure: "Couldn't download this note" + Retry, in the same place.
- Evicted notes are not counted as complete in indexes: the index counter includes them in its total until they're read.

### Cold cache
Backlinks, Agenda and full-text search show **"Indexing… (412 / 10,000)"** with a progress bar and one explanatory line instead of partial results. While the Agenda is indexing, its footer shows only `⌘J back to editor` (no action keys).
The file tree is the exception: it reads the filesystem, not the index, so it works immediately.

## 7. Vaults, empty state, rename

- **Vault picker**: "Open a vault · One vault per window". Recent vaults (name, path, note count, last opened). **Missing vaults** section (amber ⚠, "folder not found"): **Locate folder…** and ×.
  ↑↓ select · ↩ open · ⌘↩ open in new window. Footer: New vault… · Open folder… · Open <name> (primary).
- **× on a missing vault** opens a confirmation sheet (with a `warning` icon): "Remove 'Archive 2025' from Anthology? Its snapshot history will be **permanently deleted and can't be recovered**. The folder and its Git history aren't touched, if you find them later." Buttons: "Delete History and Remove" (destructive: `danger` text and border) · **Cancel (default, rightmost)**.
- **Locate folder…** opens the standard folder picker, then checks the chosen folder in this order:
  1. **Refusals** (below). Stop.
  2. **Already registered as another vault** → dialog "This folder is already the vault 'Notes'." Body names both vaults: "You're locating 'Archive 2025', but this folder belongs to 'Notes'[, which is open in another window]." Buttons are **stacked full width** (labels are long): **Open 'Notes' instead** (primary; reads **Switch to 'Notes'** if it's open in a window) · **Remove 'Notes' (deletes 214 snapshots)** (destructive; disabled while that vault is open, with "Close the 'Notes' window first to remove it." directly under the button) · Cancel. After Remove, the folder is assigned to the missing vault.
  3. **Low overlap with the last snapshot** → sheet "This folder doesn't look like 'Research'. Only {pct}% of its files match the last snapshot." · **Cancel (default)** · Use This Folder. Warn when overlap < 50% (`{pct}` rounded down, e.g. 11.9% → "11%"); skip when the vault has no snapshots (comparison rules in `crates/anthology-vault/src/registry/overlap.rs`).
  4. Otherwise the folder is assigned and the vault opens.
- **All vault sheets** show the chosen folder's path in a mono line under the body, so the user can see what they picked. Two-button sheets put the default button rightmost; when Cancel is the default, the other action sits to its left (including "Delete History and Remove").
- **Refusals**: a sheet that explains and offers **no override**. Applies to Open folder…, New vault… and Locate folder…. Buttons: **Choose Another Folder…** (default) · Cancel.
  - Nested vault: title "This folder is inside, or contains, the vault 'Notes'." Body: "Vaults can't overlap, because both would track the same files."
  - Network volume: title "Anthology can't watch network folders reliably." Body: "Changes from other machines could be missed. Use a folder on this Mac, including a synced folder like iCloud Drive."
  - Linked Git worktree: title "Linked worktrees can't be opened as vaults yet." Body: "Open the main working tree instead: {path}."
    - When the main working tree can't be found from the repository (e.g. `--separate-git-dir` without `core.worktree`), the body is "Open the main working tree instead." It never names the git directory.
    - When the main repository is bare (`core.bare = true`), the body is "Its main repository is bare, so there is no main working tree to open."
- **Empty vault**: centred "<Vault> is empty", path, key-capped actions (New note ⌘N, Find or create ⌘P, Command palette ⇧⌘P, Open another vault ⇧⌘O), one helper line.
- **Rename toast**: "Renamed to 'Itô calculus' · Updated 14 links in 9 files" + **Undo button** (moves the files back and inverts only the edits Anthology made, see SPEC "Rename rewrite"; not ⌘Z). A changed heading is not counted; if no link changed, the toast says only "Renamed to 'Itô calculus'".
  - Undo that leaves broken or redirected links: the toast says how many notes have links to check, and lists them.
  - Undo refused because another file is in the way: error toast "Can't undo: another file is now at '{path}'". Nothing changes.

## 7a. File tree (optional sidebar)

Hidden by default; the finder stays primary.
- **Toggle:** title-bar icon (left of the tabs, after the traffic lights) and **⌃⌘S** (the macOS "Show Sidebar" convention). Open/closed state and width are remembered **per vault**. Width `size.sidebar_w_default` (min `size.sidebar_w_min`, max `size.sidebar_w_max`), drag the right edge.
- **Contents:** same filter as the index and the finder: no `.git`, hidden files or folders, or symlinks; `.gitignore` is not read. Folders first, then notes; alphabetical with natural number order ("Lecture 2" before "Lecture 10"). Folders expand lazily.
- **Notes only by default.** A filter toggle in the sidebar header switches to all files (images, PDFs, etc.); non-`.md` files show in `text-2` with a generic file icon and open in Finder's default app.
- **Row states are distinct:** current note (open in the focused editor) = weight `type.tree_row.current_weight` + `accent` file icon, no fill · selected with tree focused = `accent-soft` fill · selected with tree unfocused = `hover` fill · drag source = opacity 0.45. The ancestors of the current note are expanded on open. Command palette: **Reveal Current Note** (selects and scrolls to it, expanding folders).
- **Keyboard** (when the tree has focus): ↑↓ move · ← collapse (or go to parent) · → expand (or go to first child) · ↩ open · ⌘↩ open in split · F2 rename inline · ⌘N new note in the selected folder (or the selected note's folder). Esc returns focus to the editor.
- **Rename inline:** the row becomes a text field with the name selected (extension hidden); ↩ commits, Esc cancels. Renames run the normal link rewrite and toast.
- **Drag a note onto a folder = move.** Runs the link rewrite and shows "Updated N links in M files" with Undo (Undo moves it back). Drop-target state on the folder: `accent-soft` fill, `border.hairline` `accent-line` ring; hovering a collapsed folder for `motion.tree_hover_expand_ms` expands it. Dropping on the note's current folder is a no-op (no drop-target state shown).
- **Cold cache:** works immediately (filesystem, not index).
- **Empty folder:** an expanded empty folder shows one muted row "No notes" (`text-3`); with notes-only on and other files present: "No notes · 3 other files".
- **Empty vault:** the tree shows "No notes yet" and a "New note ⌘N" row.

## 8. Token error messages

Exact per-error strings and parser rules are enforced in `crates/anthology-vault/src/dates.rs` and `crates/anthology-vault/src/repeat.rs`.

Where messages appear: editor tooltip = `{message}` · Agenda ⚠ tooltip = `{token} ignored · {message} · click to open the line` · fix popover header = "Not a date yet" + `{message}` · check-off failure toast = "Can't advance: next date would be past 9999-12-31".

## 9. Keybinds

Avoid every standard macOS text-editing shortcut.

| Key | Action |
|---|---|
| ⌘P | Fuzzy finder |
| ⇧⌘P | Command palette |
| ⇧⌘F | Full-text search |
| ⌘J | Toggle Agenda *(note: shadows macOS "Jump to Selection"; accepted)* |
| ⌥⌘B | Toggle Backlinks |
| ⌥⌘H | Toggle Previous versions |
| ⌃⌘S | Toggle file tree sidebar |
| ⌥⌘U | Toggle source mode (secondary chrome; palette and status bar only) |
| ⌘\ | Split right |
| ⌘↩ | Open in split (finder, backlinks) / toggle task state (editor) |
| ⌥⌘↩ | Cancel task (editor) |
| ⌘L | Line ↔ task (editor) |
| ⇧⌘L | Line ↔ bullet (editor) |
| ⌘N | New note, caret in the title (current note's folder; in the tree, the selected folder) |
| ⇧⌘O | Open vault |
| ⌃⌘M | Insert display math |
| ⌘K | Link selection / insert link / edit the link at the caret (finder in link mode) |
| `[[` | Typed trigger: inline link picker (not a chord) |
| ⌥⌘K / ⌥⌘T | Conflict: Keep mine / Take theirs |
| F2 | Rename note (editor: focuses the title; tree: inline) |

Not bound: ⌘E (macOS "Use Selection for Find"), ⌥→ (word-right), ⌘. (macOS Cancel), ⌘Z for toasts.

## 9a. Vim mode (UI & app-wide navigation)

When Vim mode is enabled (toggleable at runtime; OFF by default; full behavioral spec in `SPEC.md` → "Vim Mode Specification"):

### Editor chrome
- **Cursor shape by mode:** block cursor in Normal, Visual, and Operator-pending modes (covering the active grapheme cluster); vertical hairline bar in Insert; horizontal underline in Replace (`r`/`R`).
- **Line numbers:** gutter OFF by default to preserve the centred prose aesthetic; opt-in absolute (`number`) or relative (`relativenumber`) line numbers in `text-3` mono via config or Command Palette.
- **Status bar:** shows the current Vim mode (`NORMAL`, `INSERT`, `VISUAL`, `V-LINE`, `V-BLOCK`, `REPLACE`) and any pending count/operator/key prefix (e.g., `2d`, `<Space>t`).
- **Command & search bar:** pressing `/`, `?`, or `:` opens an inline bar anchored at the bottom of the editor (replacing the status bar while active), showing the prompt, pattern/command input, and match count (`3/14`) during search (or `(y/n/a/q/l)` confirmation with the active match highlighted during `:s/.../c`, where `Esc` = `q`). `↩` executes; `Esc` cancels.
- **Which-key hint bar:** after `which_key_delay_ms` (default 300 ms) on an incomplete prefix (`<Space>`, `<Space>t`, `<Space>l`, `<Space>m`, `g`, `]`, `[`, `Ctrl-W`), a subtle, compact one- or two-row hint strip floats above the status bar listing valid next keys and their labels. Disappears immediately on completion or `Esc`.
- **Dangling link toast:** pressing `gf` on a note link whose target does not exist shows a non-blocking toast naming the missing path with a **Create note** button (and key hint) rather than creating the file silently.
- **Config reload notice:** a syntax or binding error in `config.toml` shows a non-blocking warning toast naming the line/key while keeping the last valid keymap active.

### App-wide modal navigation (when Vim mode is ON)
Standard `⌘` chords and arrow keys keep working alongside Vim keys everywhere.
- **Cross-pane focus (`Ctrl-W`, Normal/Visual only):** `Ctrl-W h/j/k/l` moves focus seamlessly across editor splits **and** open side panels (File Tree on the left, Backlinks / Previous Versions on the right). In Insert mode, `Ctrl-W` remains delete-previous-word.
- **Agenda (§4):** `j`/`k` move rows and section headers · `h`/`l` collapse/expand a selected section header · `gg`/`G` top/bottom · `Ctrl-D`/`Ctrl-U` half-page scroll · `␣` Done · `d` Defer (`@` popover) · `D` Defer +1d · `x` Cancel · `↩` Jump to source line (pushed to `Ctrl-O` jump list) · close with `⌘J` or `Ctrl-W q` / `Ctrl-W c` (`␣` is Done here, not the leader).
- **File Tree (§7a):** `j`/`k` move · `h` collapse (or go to parent) · `l` expand (or go to first child) · `gg`/`G` top/bottom · `↩` open · `Ctrl-W v` / `⌘↩` open in split · `r` rename inline (alongside `F2`) · `a` new note in selected folder (alongside `⌘N`) · `Esc` or `Ctrl-W l` return focus to editor.
- **Backlinks (§5a) & Previous Versions (§6):** `j`/`k` move · `gg`/`G` top/bottom · `h`/`l` collapse/expand the Versions large-files footer notice · `↩` open / preview · `Ctrl-W v` / `⌘↩` open in split (Backlinks) · `Esc` or `Ctrl-W h` return focus to editor (an open Previous Versions preview stays open; in the editor, leaving it is the last `Esc` level, SPEC.md "Escape, IME, and macOS chords").
- **Overlays & popovers (Finder, Command Palette, Full-text Search, `[[` link picker, `@` date popover):** `Ctrl-N`/`Ctrl-P` and `Ctrl-J`/`Ctrl-K` move selection without leaving the input. In Insert mode with `[[` or `@` open, the first `Esc` closes the popover (keeping typed literal text and staying in Insert); a second `Esc` exits Insert to Normal.

## 10. Accessibility

- Contrast (≥ 4.5:1) and semantic lightness separation (`danger` / `warning` / `accent`) in `tokens.json` are enforced by `tools/check-house-rules`. `faint` is decoration only.
- Icon-only buttons get accessibility labels (e.g. the Agenda ⚠: "Ignored token: … Open the line").
