# Anthology — UI design spec

Source of truth for building Anthology's UI. Values live in `crates/anthology-app/tokens.json`; this file holds behaviour.
The HTML mockups and PNGs are visual reference only: do not port their DOM/CSS structure into GPUI.

Principles: native macOS (traffic lights, system UI font for chrome, no hamburger menus, no web-style hover cards), keyboard-first,
calm and dense. The text is the hero. No gratuitous icons, gradients or shadows; shadows only on floating things (`elevation.e2`).
Never show a half-built list that looks complete.

---

## 1. Window and layout

- One vault per window. Native title bar holds the traffic lights, then the tab strip, then right-aligned icon toggles:
  Agenda, Backlinks, Previous versions.
- **The fuzzy finder is the primary navigation.** An optional file tree sidebar exists, hidden by default (section 7a).
- **Right side panel** (`size.side_panel_w` wide, `surface-2`): one panel with a segmented control **Backlinks | Versions**. Toggled from the title bar or keys.
- Editor column max measure `type.body.max_measure`, centred. Status bar (`size.statusbar_h` high): vault name · snapshot state · position · word count · mode ("Live preview" / "Source"), all `text-3`. When Vim mode is enabled, the status bar adds a mode indicator (`NORMAL`, `INSERT`, `VISUAL`, `V-LINE`, `V-BLOCK`, `REPLACE`) and pending key/count sequence (§9a).
- **Snapshot state.** Anthology never commits to a branch: snapshots go to a hidden ref, and fresh vaults have no branch. Show "Snapshot 4 min ago", or "No snapshots yet". Only when the vault is an existing Git repo, prefix the current branch: "main · snapshot 4 min ago".
- **Popover placement (global).** Every popover — the `@` date popover, the math chip, the `[[` link picker and any future popover — opens below its anchor and **flips above when it would not fit in the window**. Popovers never clip.
- **Tabs and splits.** ⌘\ splits right; each pane has its own tab strip (`size.pane_tab_h` high). Inactive pane content is not dimmed beyond a subtle opacity (0.92).

## 2. Editor: live preview

### Reveal rules
- **Inline spans** (link, `**bold**`, `` `code` ``, `$math$`) reveal individually when the caret is inside that span; the rest of the line stays rendered.
- **Block syntax** (`#`, list markers, `- [ ]` and task tokens, code fences, `$$`) reveals for the whole line the caret is on.
- Revealed syntax: `type.syntax_revealed` (mono, in `syntax`). Content keeps its styling (bold stays bold, link label stays `link`-coloured).
- **Revealing inline math reflows the line.** Raw TeX has a different width from the rendered box; do not try to hide this.
- Cursor line gets a `cursor-line` background tint.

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

### Math chip
Small popover (`e2`) just under the caret line while the caret is inside inline math, showing only the render (no hint text). Follows the caret, not the mouse; placement follows the global popover rule (§1).
- TeX valid → live render.
- TeX currently broken → **last good render at `opacity.stale_math_render`**, or nothing if there has never been a good render. Never error styling while the caret is inside.
- Errors (red raw TeX + tooltip) appear only after the caret leaves the span.

## 3. Tasks

On disk: `- [ ] Draft storage engine spec @sched(2026-12-03) @due(2026-12-05) @every(1w) !high #ml`.
States `[ ]` open, `[x]` done, `[-]` cancelled (struck through, `text-3`).

### Pills (inactive lines only)
- Tokens collapse to pills **only on lines the caret is not on.** When the caret enters a task line, all tokens show as raw text and are edited as text (or via `@`).
- Pill kinds: scheduled (calendar icon), due (flag icon), repeat (↻), priority, #tag.
- At rest: hairline `pill-border`, `pill-text`, no fill. Colour only for: overdue due date (`danger` on `danger-soft`), `!high` (`warning`), today (`accent`). `!low` uses a dashed border. #tags use `tag-bg` fill.
- **The only pill interaction: click opens the `@` date popover** for that token. Open state: `accent-soft` fill, `accent-line` border. There is no keyboard focus onto pills (⌥→ is word-right).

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
- Caret on the line: plain raw text, no styling.
- Caret elsewhere: raw token in `danger`, wavy underline, tooltip = the message (section 8). Shown **in place of a pill** (a pill implies validity).
- Click → `@` popover prefilled with the raw argument, kind set from the token. While open the token shows the pill open state (accent), not red.
  Footer: `↩ replace token` · `↑↓ suggestion` · `⌫⌫ remove token` (backspace in the empty field) · `esc leave as is`.
- Removal is undoable: ⌘Z in the editor; from the Agenda, the standard write-back toast with Undo.
- **Unknown token names** (`@foo(x)`) are plain text, never errors.
- Agenda places such a task **as if the bad token weren't there** (section 4).

## 4. Agenda

Toggle **⌘J**. Opens as a tab. Title "Agenda" + date; summary "N open tasks in M notes".

Sections, in order:
1. **Overdue**: past due date. Header and rule in `danger`. Row shows "Due Nov 28 · 3d" in `danger`, weight 500.
2. **Today**: placed today, plus missed scheduled tasks rolled forward with muted "Scheduled 3d ago".
3. **Upcoming**: every future task, grouped by date subheaders ("Thu Dec 3 · in 2 days"), no horizon.
4. **Inbox / Unscheduled**: no dates. Collapsible, collapsed by default. Section headers are stops in the ↑↓ list: on a selected header, ← collapses and → expands (same as the file tree). No global chord (⌘. is macOS Cancel).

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
- Flag up front (`RepeatPastMax`) when **one repeat step from the task's current placement date** passes 9999-12-31. Depends only on the line.
- A repeating task with no @sched and no @due is not checked up front; it advances from the completion date (today) and writes @sched.
- Backstop for anything still failing at check-off: error toast "Can't advance: next date would be past 9999-12-31", **line unchanged, no Undo**, "Open line" button. Row stays.

## 5. Finding things

All three are centred overlays (`e2`) over a `scrim`, top 64–76, `radius.xl`.

- **Fuzzy finder (⌘P)**, `size.palette_w` wide. Input 48 high, result count right ("5 of 1,284 notes"). Rows: icon · name with matched characters semibold + accent underline · folder path (`text-3`) · hints on the selected row.
  ↩ open · ⌘↩ open in split · **⇥ insert a link** to the selected note · typing `>` switches to commands.
  Last row: **Create note "<query>"** showing the **sanitized filename** it will create: illegal characters stripped, " 2" suffix on collision, in the current note's folder (vault root if no note focused). E.g. "Risk: Q4/review" → `Projects/Risk Q4review 2.md`.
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
- **Large files:** files over 10 MB are skipped in history. Non-blocking notice in the Versions panel footer: "› 2 large files aren't kept in history" (`text-3`). Click or → expands an inline list (file name, size); ↩ on an item reveals it in Finder. Omit the notice when there are none.
- **Post-MVP, do not build:** diff toggle, side-by-side diff, timeline scrubber.

### Conflict banner
Shown when the file changed on disk while the buffer has unsaved edits. `warning-soft` banner: "This note changed on disk while you had unsaved edits. Nothing is lost until you choose." · Hide diff · **Take theirs (⌥⌘T)** · **Keep mine (⌥⌘K, primary)**.
Inline diff **direction: disk → your buffer** (so "Keep mine" keeps the + lines). Diff: header with timestamps and +N/−M, collapsed unchanged-line gaps, line numbers, `diff-*-bg` lines, `diff-*-mark` changed words.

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
- **× on a missing vault** opens a confirmation sheet: "Remove 'Archive 2025' from Anthology? Its snapshot history will be **permanently deleted and can't be recovered**. The folder and its Git history aren't touched, if you find them later." Buttons: "Delete History and Remove" (destructive: `danger` text and border) · **Cancel (default, rightmost)**.
- **Locate folder…** opens the standard folder picker, then checks the chosen folder in this order:
  1. **Refusals** (below). Stop.
  2. **Already registered as another vault** → dialog "This folder is already the vault 'Notes'." Body names both vaults: "You're locating 'Archive 2025', but this folder belongs to 'Notes'[, which is open in another window]." Buttons are **stacked full width** (labels are long): **Open 'Notes' instead** (primary; reads **Switch to 'Notes'** if it's open in a window) · **Remove 'Notes' (deletes 214 snapshots)** (destructive; disabled while that vault is open, with "Close the 'Notes' window first to remove it." directly under the button) · Cancel. After Remove, the folder is assigned to the missing vault.
  3. **Low overlap with the last snapshot** → sheet "This folder doesn't look like 'Research'. Only {pct}% of its files match the last snapshot." · **Cancel (default)** · Use This Folder.
     - overlap = |paths in the latest snapshot that also exist in the chosen folder| ÷ |paths in the latest snapshot|.
     - Paths are compared Unicode-normalized and case-folded according to the chosen volume's case sensitivity.
     - Warn when overlap < 50%. `{pct}` = overlap × 100, **rounded down** (11.9% shows "11%").
     - Skip the check entirely when the vault has no snapshots.
  4. Otherwise the folder is assigned and the vault opens.
- **All vault sheets** show the chosen folder's path in a mono line under the body, so the user can see what they picked. Two-button sheets put the default button rightmost; when Cancel is the default, the other action sits to its left (including "Delete History and Remove").
- **Refusals**: a sheet that explains and offers **no override**. Applies to Open folder…, New vault… and Locate folder…. Buttons: **Choose Another Folder…** (default) · Cancel.
  - Nested vault: title "This folder is inside, or contains, the vault 'Notes'." Body: "Vaults can't overlap, because both would track the same files."
  - Network volume: title "Anthology can't watch network folders reliably." Body: "Changes from other machines could be missed. Use a folder on this Mac, including a synced folder like iCloud Drive."
  - Linked Git worktree: title "Linked worktrees can't be opened as vaults yet." Body: "Open the main working tree instead: {path}."
    - When the main working tree can't be found from the repository (e.g. `--separate-git-dir` without `core.worktree`), the body is "Open the main working tree instead." It never names the git directory.
    - When the main repository is bare (`core.bare = true`), the body is "Its main repository is bare, so there is no main working tree to open."
- **Empty vault**: centred "<Vault> is empty", path, key-capped actions (New note ⌘N, Find or create ⌘P, Command palette ⇧⌘P, Open another vault ⇧⌘O), one helper line.
- **Rename toast**: "Renamed to 'Itô calculus' · Updated 14 links in 9 files" + **Undo button** (moves the files back and inverts only the edits Anthology made, see SPEC "Rename rewrite"; not ⌘Z).
  - Undo that leaves broken or redirected links: the toast says how many notes have links to check, and lists them.
  - Undo refused because another file is in the way: error toast "Can't undo: another file is now at '{path}'". Nothing changes.

## 7a. File tree (optional sidebar)

Hidden by default; the finder stays primary.
- **Toggle:** title-bar icon (left of the tabs, after the traffic lights) and **⌃⌘S** (the macOS "Show Sidebar" convention). Open/closed state and width are remembered **per vault**. Width `size.sidebar_w_default` (min `size.sidebar_w_min`, max `size.sidebar_w_max`), drag the right edge.
- **Contents:** same filter as the finder: no `.git`, hidden files, `.gitignore`'d paths or symlinks. Folders first, then notes; alphabetical with natural number order ("Lecture 2" before "Lecture 10"). Folders expand lazily.
- **Notes only by default.** A filter toggle in the sidebar header switches to all files (images, PDFs, etc.); non-`.md` files show in `text-2` with a generic file icon and open in Finder's default app.
- **Row states are distinct:** current note (open in the focused editor) = weight `type.tree_row.current_weight` + `accent` file icon, no fill · selected with tree focused = `accent-soft` fill · selected with tree unfocused = `hover` fill · drag source = opacity 0.45. The ancestors of the current note are expanded on open. Command palette: **Reveal Current Note** (selects and scrolls to it, expanding folders).
- **Keyboard** (when the tree has focus): ↑↓ move · ← collapse (or go to parent) · → expand (or go to first child) · ↩ open · ⌘↩ open in split · F2 rename inline · ⌘N new note in the selected folder (or the selected note's folder). Esc returns focus to the editor.
- **Rename inline:** the row becomes a text field with the name selected (extension hidden); ↩ commits, Esc cancels. Renames run the normal link rewrite and toast.
- **Drag a note onto a folder = move.** Runs the link rewrite and shows "Updated N links in M files" with Undo (Undo moves it back). Drop-target state on the folder: `accent-soft` fill, `border.hairline` `accent-line` ring; hovering a collapsed folder for `motion.tree_hover_expand_ms` expands it. Dropping on the note's current folder is a no-op (no drop-target state shown).
- **Cold cache:** works immediately (filesystem, not index).
- **Empty folder:** an expanded empty folder shows one muted row "No notes" (`text-3`); with notes-only on and other files present: "No notes · 3 other files".
- **Empty vault:** the tree shows "No notes yet" and a "New note ⌘N" row.

## 8. Token error messages (exact strings)

One message per error kind. Kind names are suggestions; map the parser's typed errors to them. `{braces}` are filled in.

Parser rules: dates strict `YYYY-MM-DD` (four-digit year, so 0000-01-01 … 9999-12-31; `@due(10000-01-01)` is `NotIsoDate`). A date can only go out of range by advancing a repeat, which is covered by `RepeatPastMax` and the check-off toast. Intervals (`@every`, `@after`, same parser): positive whole count, no sign, no leading zero, max 4294967295; unit `d w m y`, lowercase only (`1W` is UnitUnknown).

| Kind | Example | Message |
|---|---|---|
| `NotIsoDate` | `@sched(fri)` | Not an ISO date: use YYYY-MM-DD |
| `NoSuchDate` | `@due(2026-02-30)` | No such date: {Mon} {d}, {yyyy} |
| `NoSuchDate`, no such month | `@due(2026-13-01)` | No such date: {date as typed} |
| `IntervalEmpty` | `@every()` | Missing interval, e.g. 1w |
| `CountNegative` | `@every(-1w)` | Repeat count must be positive |
| `CountMissing` | `@every(w)` | Interval must start with a number |
| `CountLeadingZero` | `@every(02w)` | Remove the leading zero |
| `CountZero` | `@every(0w)` | Repeat count must be at least 1 |
| `CountTooLarge` | `@every(4294967296d)` | Repeat count is too large |
| `UnitMissing` | `@after(3)` | Add a unit: d, w, m or y |
| `UnitUnknown` | `@every(1W)` | Unknown unit '{u}': use d, w, m or y |
| `TrailingText` | `@after(1w2d)` | Unexpected text after the unit |
| `RepeatPastMax` | `@every(100000y)` | Repeat goes past 9999-12-31 |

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
| ⌘N | New note (current note's folder; in the tree, the selected folder) |
| ⇧⌘O | Open vault |
| ⌃⌘M | Insert display math |
| ⌘K | Link selection / insert link / edit the link at the caret (finder in link mode) |
| `[[` | Typed trigger: inline link picker (not a chord) |
| ⌥⌘K / ⌥⌘T | Conflict: Keep mine / Take theirs |
| F2 | Rename note (editor or tree) |

Not bound: ⌘E (macOS "Use Selection for Find"), ⌥→ (word-right), ⌘. (macOS Cancel), ⌘Z for toasts.

## 9a. Vim mode (UI & app-wide navigation)

When Vim mode is enabled (toggleable at runtime; OFF by default; full behavioral spec in `SPEC.md` → "Vim Mode Specification"):

### Editor chrome
- **Cursor shape by mode:** block cursor in Normal, Visual, and Operator-pending modes (covering the active grapheme cluster); vertical hairline bar in Insert; horizontal underline in Replace (`r`/`R`).
- **Line numbers:** gutter OFF by default to preserve the centred prose aesthetic; opt-in absolute (`number`) or relative (`relativenumber`) line numbers in `text-3` mono via config or Command Palette.
- **Status bar:** shows the current Vim mode (`NORMAL`, `INSERT`, `VISUAL`, `V-LINE`, `V-BLOCK`, `REPLACE`) and any pending count/operator/key prefix (e.g., `2d`, `<Space>t`).
- **Command & search bar:** pressing `/`, `?`, or `:` opens an inline bar anchored at the bottom of the editor (replacing the status bar while active), showing the prompt, pattern/command input, and match count (`3/14`) during search. `↩` executes; `Esc` cancels.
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

## 10. Components and states

| Component | Variants and states |
|---|---|
| Tab | active · inactive · unsaved (dot replaces ×) · downloading (ring replaces ×) · with icon (Agenda, lock) · in-pane (`size.pane_tab_h` high) |
| Pill | scheduled · due · repeat · !high · !med · !low (dashed) · #tag (filled); at rest · today · overdue · open |
| Raw token | `@key(value)` mono `syntax`, value `text-2` · `!high` amber · `#tag` `text-2` · typing `@…` accent underline |
| Invalid token | caret off line: `danger` + wavy underline + tooltip · caret on line: plain · popover open: pill open state |
| Task checkbox | open · done (`accent` fill) · cancelled (dash); `size.checkbox` editor / `size.checkbox_agenda` Agenda |
| Date popover | kind toggle · parsed · unparseable (suggestions, ↩ disabled) · prefilled fix mode · calendar day default / today / chosen |
| Inline link picker (`[[`) | recent (empty query) · results (default · selected · match highlight) · scrolling past max rows · no match (create row with filename) · footer hints |
| Render fallback notice | single state: `warning` icon + one line on `warning-soft`; region below is plain text |
| Math chip | live render · stale (`opacity.stale_math_render`) · hidden |
| Broken math | `danger` raw TeX + wavy underline + tooltip |
| Frontmatter | collapsed line · raw YAML |
| Agenda section header | Overdue (danger) · Today · Upcoming · collapsible collapsed/expanded · count · `· ⚠ N` when N > 0 |
| Agenda date subheader | date + relative |
| Agenda row | default · selected · overdue · rolled forward · due-label · repeating · priority · invalid-token ⚠ · moving after repeat done |
| Toast | success (✓ + Undo button) · heavy (✕, danger edge, outlined Undo) · error (⚠, danger edge, Open line, no Undo) |
| Banner | conflict (with/without diff) · read-only · info (previewing version) · online-only files (dismissible) |
| Diff | header · gap · context · removed · added · changed-word mark |
| Invalid-byte marker | single state, tooltip with offset |
| List row | default · selected · match highlight · path · key hint / key cap · create-note row with filename · search hit · section label |
| Palette input | files · commands (`>`) · link mode (header: Link "…" / Insert link / Edit link "…"; placeholder "Link to note or paste URL"; URL row) · search with toggles (off/on) · count |
| Panel header | segmented Backlinks/Versions (on/off/count) + key hint |
| Backlink entry | default · selected (linked mentions only) |
| Version entry | snapshot · commit; default · selected · +N/−M badge · "Indexing history…" |
| Versions footer notice | collapsed ("› N large files aren't kept in history") · expanded list · absent when N = 0 |
| Indexing state | "Indexing… (n / total)" + progress + one line; replaces the whole list |
| Button | primary · secondary · ghost · destructive; `size.button_h` / `size.button_lg_h` high; with key hint |
| Key cap | single |
| Confirmation sheet | warning icon · title · body with bold irreversible clause · Cancel (default) · destructive |
| Refusal sheet | title · one-line reason · Choose Another Folder… (default) · Cancel; no override |
| Locate: low-overlap sheet | title with % match · Cancel (default) · Use This Folder |
| Locate: already-registered dialog | stacked full-width buttons: Open / Switch to (primary) · Remove (destructive; enabled · disabled with reason under it) · Cancel |
| Sidebar header | vault name · notes-only / all-files toggle (off · on) |
| Tree row | folder (collapsed · expanded) · note · other file; default · selected focused (`accent-soft`) · selected unfocused (`hover`) · current note (`type.tree_row.current_weight` + accent icon) · drag source (0.45) · drop target · renaming (text field) · muted placeholder ("No notes") |
| Vault row | default · selected · missing (⚠, Locate folder…, ×) |
| Status bar | vault · snapshot state ("Snapshot N ago" · "No snapshots yet" · "branch · snapshot N ago") · position · words · mode · Vim mode + pending keys (when Vim on) |
| Vim command / search bar | `/` forward search · `?` backward search · `:` command-line; match counter (`N/M`) · error message |
| Which-key hint strip | compact pending-prefix hint bar above status bar (leader / `g` / `]` / `[` / `Ctrl-W`) |
| Empty state | title · path · key-capped actions · helper line |

## 11. Accessibility

- Every text colour in `tokens.json` passes 4.5:1 on `bg`, `surface`, `surface-2` and `chrome` in its theme. `faint` is decoration only.
- Colours that must be told apart also differ in lightness (overdue red vs !high amber vs accent blue).
- Icon-only buttons get accessibility labels (e.g. the Agenda ⚠: "Ignored token: … Open the line").
