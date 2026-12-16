# Anthology — v1 Product Spec

Anthology is a personal knowledge and work environment. The vision is one place that brings together writing, journaling, research, ideas, tasks, projects, and external information sources, so that separate thoughts and works become a connected whole. This spec covers v1 only; the parts of the vision that it does not describe are not decided.

v1 is local-first and native, with zero WebViews, and works on plain Markdown files. It pairs Obsidian's atomic linking and live math rendering with Org-mode's task scheduling, live queries, and invisible Git history, and is built for sub-frame input latency and plain-text longevity.

UI behaviour and visual design live in `DESIGN.md`; design values in `crates/anthology-app/tokens.json`.

---

## v1 Cut List & v2 Architectural Hooks

Everything deferred stays out of the v1 critical path while leaving clean seams so v2 requires zero rewrites:

| Deferred Feature | Why Cut from v1 | v1 Architectural Hook |
| --- | --- | --- |
| **Lua Scripting** | Stabilizing a public scripting API slows core editor iteration. | Route every built-in Vim motion, operator, and app action through a central `CommandRegistry` + declarative TOML keymap table (shipped in v1, including user `[vim.maps.*]` remaps). v2 exposes that registry to an embedded Lua VM. |
| **MCP Server & Client** | Agent protocols and tool UIs churn fast and distract from editor feel. | Because all reads, queries, and task mutations live in `vault-core`, the v2 MCP Server is just a thin JSON-RPC wrapper over existing library calls. |
| **Calendar Overlay (Read-Only then Two-Way)** | OAuth flows, `.ics` recurrence rules (`RRULE`), and timezone edge cases are notorious time sinks. | Build the Agenda view around a generic `ScheduleProvider` trait where Vault Tasks is Provider #1. v2 plugs read-only `.ics`/CalDAV in as Provider #2. |
| **Graph View & Canvas** | High rendering effort for low daily utility compared to fast search and backlinks. | The directed link graph already lives in SQLite; any future visual view just reads existing tables. |
| **Heading folding** (→ v1.1) | Not needed for MVP editing; adds fold state to layout. | Parser already emits heading ranges; folding is a layout-level collapse of byte ranges. |
| **Unlinked mentions** (cut) | Low value vs. FTS cost and noise. | FTS5 table can answer it later if wanted. |

---

## Decisions Log

Settled decisions for the MVP.

### Platform & scope

* **Platform:** macOS only for v1.
* **UI stack:** GPUI, pinned to a specific git revision (`runtime_shaders`, builds without full Xcode; native IME via `NSTextInputClient` and Metal rendering come with it; IME composition still needs a manual check with a real input source).
* **Unit of thought:** atomic notes, one file per note. No outline refiling.
* **Org slice kept:** tasks + Agenda, live queries over tasks/notes. **Dropped:** Babel / executable blocks, inline tables, property drawers.
* **Extensibility:** zero-plugin v1; Lua via `CommandRegistry` in v2.
* **Distribution:** desktop-only; sync is Git.

### MVP slice (first usable build)

In: live preview, inline/display math, Vim mode (core modal editing, Anthology text objects/bindings, declarative TOML config + `.vimrc` import), links + backlinks + rename-safe rewrite, YAML frontmatter, tasks with pills and `@` date popover, Agenda with write-back (incl. Inbox), autosave, local auto-commit, minimal per-note "Previous versions" list with whole-file restore.

After MVP (still v1):
* **Live query blocks:** fenced `query` blocks dynamically render filtered task or note lists that update live as the vault changes:

  ````markdown
  ```query
  type:task status:open due:<=7d tag:#ml sort:due
  ```
  ````

* **History & media:** timeline scrubber + side-by-side diffs + section restore, inline images.
* **Remote sync + conflict resolver:** run `fetch` then rebase/merge in an in-memory index; only touch the working tree when clean, otherwise surface the conflicting hunks in the UI.
* **Post-v1 Vim extensions:** macros (`q`/`@`), named registers (`"a`–`"z`), marks (`m`/`'`), rich Ex commands.

### Notes, links & frontmatter

* **Link form:** relative, angle-bracketed: `[label](<../Projects/My Note.md>)`. Renames/moves rewrite links **into** and **out of** the moved file.
* **Frontmatter:** YAML frontmatter supported; hidden in live preview on inactive lines. `tags:` and `aliases:` are indexed.
* **New note location:** same folder as the current note; if no note is focused (e.g. Agenda), vault root.
* **Filenames & note creation:** title as typed (`My Note.md`), with the raw title kept as the `# Title` heading. Sanitization strips `/`, `:`, control characters, and leading/trailing `.` and spaces; strips trailing `.md` case-insensitively and re-trims trailing `.` and spaces after both `.md` stripping and UTF-8/grapheme-safe truncation so `<stem><suffix>.md <= 255` bytes; applies `"Untitled"` fallback last if empty. Collisions are checked case- and Unicode-fold-insensitively using the vault's filename normalizer (so creation, links, and the watcher agree) and append ` 2`, ` 3`, … . Files are always created atomically via `O_CREAT | O_EXCL` (`create_new(true)`) with `EEXIST` retry (` 2`, ` 3`, …) so concurrent external writes cannot be overwritten.

### Tasks

* **Syntax:** `- [ ]` open, `- [x]` done, `- [-]` cancelled. Priority `!high` / `!med` / `!low`. Tags: inline `#tag` on the task line, plus inherited frontmatter tags of the note.
* **Inherited tags** are used for filtering only; the Agenda row shows only inline tags as badges.
* **Dates (`jiff` civil dates):** date-only in MVP (`@sched(YYYY-MM-DD)`, `@due(YYYY-MM-DD)`). Floating local dates, system time zone; "today" rolls at local midnight. Times (`T09:00`) are post-MVP.
* **Repeats (`crates/anthology-vault/src/{dates,repeat}.rs`, `lean/`):**
  * Units `d`, `w`, `m`, `y` with a positive integer count (`@every(2w)`, `@after(1m)`). Month and year steps clamp to the target month's last day; each advance starts from the on-disk date (no anchor stored).
  * `@every` steps from `sched` (else `due`); `@after` steps from today (the completion date, always passed in). Completing a repeating task **advances its dates in place** (no completed copy; Git history is the log).
  * **Catch-up:** at least one step is taken, continuing one step at a time until placement ≥ today (one click, never N clicks). When both dates exist, `new due = new sched + max(0, old due − old sched)`, so completing a repeating task never lands in Overdue and heals a `sched` past `due`. A repeating task with only `due` advances `due`. A repeating task with neither date advances from today and writes `sched`.
  * **Overflow diagnostics vs. refusal:** `RepeatPastMax` is the line-only up-front diagnostic (one repeat step from placement date > `9999-12-31`, shown before check-off; dateless repeating tasks are not checked up front). `AdvancePastMax` is the check-off runtime refusal (including catch-up to `today` and `new_due` offset). Both display `"Repeat goes past 9999-12-31"`.
* **Editor task toggle (`⌘↩` and Vim `<Space>tt`):** both share identical semantics: `[ ]` checks off (advancing repeating tasks), `[x]`/`[-]` re-opens to `[ ]` (clearing `@done` without rewinding repeat dates), and non-task lines are no-ops. Task recognition and mutations reuse the parser/Agenda rules, so `- [ ]` inside fenced code blocks or frontmatter is a no-op. Any Visual selection (char, line, or block) operates on all spanned lines as one atomic undo step; if any selected repeating task hits `AdvancePastMax`, the entire batch aborts (all-or-nothing) with a toast. A no-op or aborted batch pushes no undo entry.
* **Editor task cancel (`⌥⌘↩` and Vim `<Space>tc`):** `[ ]`/`[x]` cancels to `[-]` (removing `@done`) and `[-]` re-opens to `[ ]`, never advancing repeat dates; recognition, selection and undo as the task toggle above.
* **Line ↔ task (`⌘L` and Vim `<Space>tl`) and line ↔ bullet (`⇧⌘L` and Vim `<Space>tb`):** each sets its kind or, when the line already has it, strips the line to plain text: `foo` and `- foo` → `- [ ] foo` → `foo`; `foo` and `- [x] foo` → `- foo` → `foo`. Indentation and an existing `*`/`+` marker are kept. Numbered list items, blank lines, and lines in fenced code blocks or frontmatter are no-ops. Over a selection, if any eligible spanned line lacks the kind, all eligible lines get it; otherwise all are stripped. A line gets the kind only if the parser reads its new form as a list item holding ordinary text under the same quote prefix, not raw HTML, code or another verbatim block, so `--` never becomes the rule `- --`, `- [ ] ` under a paragraph never becomes an empty `- `, and `<span x>` under a paragraph never becomes `- <span x>`; lines that get the kind are judged top to bottom against the document as already changed by the lines above, so converting a parent converts its indented children in the same press, while stripping judges every line against the document as it was. Pressing again strips what a press set, with one exception: a spanned line the press skipped can get the kind on the next press when a line below it in the same run of non-blank lines looks like a setext underline (after any spaces, tabs and `>`, a run of `=` or of `-` followed only by whitespace, such as `===`, `-` or `  - `) and the press converted that line or a line between, as with `- ` above `  ===`. When this exception fires, the next press is a set press for the whole selection: only the skipped lines get the kind, and nothing is stripped. Stripping is unconditional, so a stripped line can read as a different block and pressing again need not restore it: above `- `, `- [ ] a` becomes the setext heading `a`, and `- [ ] > a`, `- [ ] ```` and `- [ ] [x] a` become a quote, a fence and a heading. Headings, thematic breaks, tables, code, HTML, display math and link-definition lines are also no-ops; in a blockquote the toggle applies after the `>` prefix. Setting a kind leaves exactly one space after the marker. One undo step; a no-op pushes no undo entry. On a line the toggle changes, a caret in the text stays on the same character, and a caret before the text (in the kept indentation or `>` prefix, leading whitespace, or a removed marker) or on an empty line lands at the start of the text; on an unchanged line the caret does not move.
* **List continuation (`↩`, also in Vim Insert mode):** on a task line, splits the line at the caret and starts the new line as an open task (`- [ ] `) with the same indentation and marker, dropping leading whitespace from the moved text; on a bullet line, as a bullet. With the caret before a task or bullet line's text (in its indentation, marker, box or the spaces after them), inserts a line above holding only the quote prefix, if any, and keeps the line intact below. With the caret inside any line's quote prefix, inserts a line above and keeps the line intact; the new line holds the quote prefix when the caret is after at least one `>`, and is empty when the caret is before the first `>` or the line is prose holding only its prefix. On a task or bullet line holding only its marker, with the caret at its end, outdents it one list level, or at top level removes the marker, leaving an empty line. In a blockquote, `↩` continues the quote on the new line, also after a plain quoted line (with only whitespace between the quote prefix and the caret it inserts a line holding the prefix above and keeps the line intact; after quoted text it drops leading whitespace from the moved text), and `↩` after the prefix of a prose line holding only its quote prefix removes one quote level; in a quoted code or other verbatim block it splits the line and starts the new line with the quote prefix. Elsewhere `↩` inserts a plain newline.
* **Natural-language dates (`crates/anthology-vault/src/nldate.rs`):** popover-only, case-insensitive (`today`, `tomorrow`, ISO `YYYY-MM-DD`, weekday/`next tue` = 1–7d ahead, `dec 5`/`sept` = next on or after today with 1–2 digit day, `+3d`/`+2w`/`+1m`/`+1y` with month-end clamp, `every mon` → `@every(1w)` + next Mon, `every 2w` keeps existing `sched` else today, `after 1w` → `@after(1w)`). On-disk tokens stay strict ISO.
* **Identity / write-back:** no IDs on disk; each task stores `(file_id, byte_offset, line_hash)` (details under "Write-back" below).

### Agenda

* **Sections are a partition (`crates/anthology-vault/src/{agenda,agenda_index}.rs`, `lean/`):** every open task is in exactly one of **Overdue**, **Today**, **Upcoming**, or **Inbox / Unscheduled**; done and cancelled tasks are in none. Placement date is `sched` if set, else `due`.
  * **Overdue:** incomplete and past `due` (wins over placement even if `sched` is in the future).
  * **Today:** `due` is today (due wins over a later `sched`), placed today, or missed `sched` rolled forward ("Scheduled Nd ago").
  * **Upcoming:** open tasks placed after today whose `due` (if any) is also after today, grouped by date, no horizon.
  * **Inbox:** open tasks with no `sched` and no `due` (collapsible).
* **Ordering:** priority `!high` > `!med` > none > `!low`; final tie-breaker is `(vault-relative folded path, raw path, byte_offset)`. Overdue: `due` asc → priority; Today: priority → oldest placement asc; Upcoming: date asc → priority; Inbox: priority.
* **In-memory Agenda index:** served from in-memory ordered section sets (never querying SQLite on open); SQLite stays the durable copy for query blocks and search.
  * Each section tracks its flagged count (`⚠ N`: invalid token or `RepeatPastMax`).
  * **Date changes** (forward or backward) move only boundary-crossing tasks via range reads, with no rescan. File updates apply task-list deltas, then persist to SQLite in one background transaction.
  * **Optimistic write-back:** check-off, defer (`⇧D` sets `sched` to `max(sched, today) + 1d`, treating missing `sched` as today), cancel, or token removal updates the row immediately after a synchronous `AdvancePastMax` / `9999-12-31` refusal check. Writes to one file run sequentially.
    * Pending writes are kept as actions and the row shows the file's row with its pending actions replayed in order, each with the date it was taken on. An action refused on replay stays pending and shows nothing.
    * When a write succeeds, only its own action is dropped; other pending actions on that file move by the known edit of that write (an offset before the edit stays, one inside the edited span is dropped, a later one shifts by the change in length, and an action whose row is no longer in the reparsed file is dropped). A success whose action was already dropped still applies the reparse.
    * When a write fails, its action and every action stacked after it on the same row are dropped, the row reverts to what the file now says, and the error toast replaces the Undo toast. An external change to the file drops every pending action on that file.
  * **Readiness:** Agenda shows "Indexing…" until both SQLite load and startup scan of changed files finish.

### Saving & external edits

* **Autosave:** ~300 ms after the last keystroke. While either the conflict banner or deleted-on-disk banner is shown, 300 ms autosave is paused, and `:w` / `⌘S` respects the disk-hash guard (does not bypass the banner). Normal autosave resumes only after the banner is resolved (`Keep mine`, `Take theirs`, or `Save to recreate`) and the buffer's expected hash is updated.
* **Disk-hash guard:** each open buffer tracks the `disk_hash` of what it last read or wrote. Before every autosave write, re-hash the file on disk; if it differs, **abort the write** and show the conflict banner.
* **Conflict banner:** "Keep mine / Take theirs" with an inline diff preview. `Keep mine` checks `disk_hash` against `banner_hash` (the hash observed when the banner appeared); if they differ, it aborts the write, updates `banner_hash` to the newly observed disk hash, and re-warns (the accepted v1 concurrent-write race between check and atomic rename remains).
* **External deletion of an open tab (clean or dirty):** keeps the tab open with the deleted-on-disk banner (`Deleted on disk — [Save to recreate] [Close]`) and pauses autosave. `Save to recreate` uses atomic `O_CREAT | O_EXCL` (`create_new(true)`), transitioning to the conflict banner on `EEXIST`.
* **External change with a clean buffer:** reload silently, applied as an edit transaction so the undo stack survives (the reload itself can be undone).
* **Encoding & byte-offset space:** UTF-8 only; preserve each file's LF/CRLF. Non-UTF-8 files open read-only with an explicit banner. Every `byte_offset` in Anthology (buffer, parser, index, SQLite `tasks`) is relative to text after a leading UTF-8 BOM (`bom_len` added only at file I/O); `disk_hash` covers raw on-disk bytes including BOM. A buffer without a BOM rejects edits that would leave a leading U+FEFF (checked per transaction); paste strips a leading U+FEFF.

### Git snapshots

**One snapshot path for every vault.** All auto-snapshots are commits on the hidden ref `refs/anthology/snapshots`. Anthology never commits to a branch, never moves `HEAD`, and never reads or writes `.git/index` (so no `index.lock` contention and no clobbered staged hunks).

* **Repository location:**
  * *Vault is already a Git repo* → use its `.git`; snapshots go to `refs/anthology/snapshots` there.
  * *Vault has no repo* → Anthology creates a bare repo at `~/Library/Application Support/Anthology/vaults/<vault-id>/repo.git` with the vault as its work tree. Nothing is added to the vault folder, so iCloud Drive / Dropbox never sync (and corrupt) a `.git` directory.
  * Only repo *discovery* differs between the two; snapshot, history and restore code is identical.
* **Building a snapshot:** construct tree objects directly in memory from the working tree, honoring `.gitignore` and `.git/info/exclude` when present (this divergence from the Index, which honors vault-portable `.gitignore` only and ignores machine-local `.git/info/exclude`, is intentional). Untracked files are included.
  * **10 MiB cap (`10 * 1024 * 1024` bytes) for non-Markdown files:** `.md` notes are always snapshotted, whatever their size; other files with `size > 10 MiB` are skipped (and listed in a non-blocking notice) so a stray video or dataset never bloats `.git/objects`. Enforcement is TOCTOU-safe: check `metadata.len() > 10 MiB` up front and perform a bounded read (`10 MiB + 1` bytes) so a file growing mid-snapshot cannot allocate unbounded memory or bypass the cap.
  * **Oversized carry-forward:** if a previously snapshotted non-Markdown file grows > `10 MiB`, keep its last snapshotted blob in the tree (never record a false deletion) and surface a warning/log so the user knows new edits aren't being snapshotted; if later genuinely deleted on disk, remove it from the tree normally. If only oversized files changed (resulting root tree identical to the previous snapshot), skip creating a no-op snapshot.
* **Incremental hashing:**
  * During normal editing, the file watcher (FSEvents) and Anthology's own writes feed a **dirty-path set**. A snapshot is attempted only when the set is non-empty, and only dirty paths are rehashed; unchanged subtrees reuse the previous snapshot's tree OIDs.
  * If the resulting root tree OID equals the previous snapshot's, **no commit is written**.
  * A **stat cache** (`path → (mtime_ns, ctime_ns, size, inode, blob_oid)`) lives in `~/Library/Caches/Anthology/<vault-id>/`. The full-vault stat scan runs only at startup (in the background, off the launch path) and on reconciliation (crash recovery, FSEvents `MustScanSubDirs`/overflow). A cache miss just rehashes; all stat fields must match for a hit, so false *hits* can't happen.
  * **Racy-clean rule** (as in Git's index): an entry whose `mtime_ns` is ≥ the time the cache entry was written is treated as dirty and rehashed.
* **Ref update:** compare-and-swap — update `refs/anthology/snapshots` only if it still points at the parent Anthology built on (gitoxide ref transaction). On conflict, rebuild on the new tip and retry.
* **Triggers & quit timeout:** 30–60 s of idle, plus window blur, tab switch, and quit. Independent of the ~300 ms autosave. On quit, flush dirty open notes to disk before starting the quit snapshot and enforce a 2 s timeout on the quit snapshot; update the ref atomically only after tree/blobs finish, and on timeout or cancellation leave the previous snapshot intact and clean up any temporary staging or lock files so the next launch never hits a stale lock.
* **Identity:** repo/global `user.name`/`user.email`; if unset, `Anthology <anthology@localhost>` for Anthology's commits only.
* **No history rewriting** in MVP (no squashing, no gc of snapshots).
* **Remotes:** default `git push` does not send `refs/anthology/*`; `git push --mirror` would. Documented, not prevented.
* **Scope of history:** snapshot history is **machine-local**. It does not travel with the vault across Macs (fresh vaults keep `repo.git` outside the synced folder; existing repos don't push the hidden ref). Cross-machine history is v2 remote sync.
* **Snapshot filenames:** tree entry names follow the repo's `core.precomposeUnicode` (NFC when true, on-disk bytes when false), so auto-snapshots and Git commits agree on accented paths. Fresh vaults set `core.precomposeUnicode = true` explicitly in `repo.git/config`.
* **Linked worktrees:** a linked Git worktree cannot be opened as a vault in MVP. There is one canonical ref, `refs/anthology/snapshots`; post-MVP worktree support uses Git's per-worktree ref namespace, never a vault-UUID ref.

### Previous versions (MVP history UI)

* **Data source:** a SQLite table `file_versions(path, commit_oid, blob_oid, timestamp)`, written whenever a snapshot changes a file's blob. The panel is a single query, not a history walk.
  * The table is a **derived cache**: if the DB is wiped or the schema bumps, it's rebuilt on a background worker by walking `refs/anthology/snapshots`, never on the launch path. If the user opens the panel before it finishes, it shows "Indexing history…".
  * Only commits where this file's blob OID changed are listed. No rename-following in MVP.
* **Git commits fallback:** for pre-existing repos, the panel also shows a separate **"Git commits"** section (below **"Auto-snapshots"**): the last 50 `HEAD` commits that touched the file, walked lazily on first open and cached. The two sections are not merged or deduplicated.
* **Badge:** each entry shows `+N / -M` lines **relative to the previous version of that file** (what changed at that point), computed lazily for visible rows only.
* **Preview before restore:** clicking an entry opens a read-only preview of that version with a **Restore this version** button. No blind restores.
* **Safe restore:** before restoring, take a snapshot of the current state; then apply the restored text through the normal editor buffer as one edit transaction, so `Cmd-Z` reverts it.

### Math

* **Renderer:** MiTeX → Typst math layout (`crates/anthology-math/`), cached by TeX-string hash, running on a worker thread with a large stack plus pre-parse limits so no input can abort the app.
* **Errors:** errors carry byte ranges into the TeX; no error styling while the cursor is inside the math span. On cursor exit, broken math shows raw TeX in red with the error in a tooltip. Glyphs missing from the math font (e.g. CJK in `\text{}`) are a visible error, never tofu.
* **Coverage:** `\mathbb`, `\mathcal`, `\mathrm`, `\text`, `\operatorname`, `aligned`, `cases`, `matrix`, `array`, `\boxed`, `pmatrix`/`bmatrix`/`vmatrix`, and `\frac`/`\sqrt`/`\sum`/`\int`. No `\newcommand` / macro file and no `\color` in MVP.
* **Math snippets:**
  * Outside math (prose only — excluding fenced/inline code blocks and YAML frontmatter): `mk` → `$|$` (with exit stop `$0` after closing `$`) and `dm` → `$$\n|\n$$` (with exit stop `$0` after closing `$$`). Require a leading word boundary.
  * Inside math: `sr` → `^2` (allowed as a suffix, e.g. `xsr<Tab>` → `x^2`, blocked only inside `\command` names) and `//` → `\frac{|}{}`.
  * **Trigger & session lifetime:** explicit `Tab` triggers all four. While a snippet session is active, `Tab` jumps forward (`Shift-Tab` backward) ahead of indent/completion (including jumping to `$0` outside the math delimiters); leaving Insert mode (`Esc`) or moving the cursor outside the snippet span ends the session cleanly. Each expansion is one undo step.

### Performance targets

* Vault: 10k notes, 50k tasks, files up to 1 MB (benchmarks include thousands of rolled-forward tasks in Today).
* Fuzzy finder opens and returns results < 10 ms.
* Launch to editable restored note < 300 ms; SQLite load at launch < 100 ms.
* Agenda open < 1 ms; file save to updated Agenda row < 16 ms.
* Keystroke-to-photon within one frame at 120 Hz on Apple Silicon.

### App state

* Per-vault state never lives in the vault. One vault per window. It is split by whether it can be rebuilt, following macOS conventions:
  * **Non-rebuildable → `~/Library/Application Support/Anthology/`** (backed up by Time Machine): `vaults.json` registry, `vaults/<vault-id>/repo.git` (fresh vaults), `vaults/<vault-id>/session.json` (open tabs/splits — small, and annoying to lose), and the temporary record of a rename in progress (see "Renames on disk").
  * **Rebuildable → `~/Library/Caches/Anthology/<vault-id>/`** (excluded from backups; macOS may purge it): SQLite index + `file_versions`, stat cache, LaTeX texture cache. Launch must tolerate this folder being empty: open the restored note immediately from disk and rebuild the index in the background.
  * **Damaged index:** a lock, missing permissions, too little memory or disk space, or a read or write that SQLite reports as failed is not damage: Anthology reports the error and keeps the index file. Any other unexpected database error, or a stored value that makes no sense, counts as damage, and the index is rebuilt, in the background if the app is already running. At most one automatic rebuild happens per launch; after that the error is shown. An index file that cannot be read is kept, and the user is offered "Rebuild index". SQLite reports some failed reads as damage, so a sound index is occasionally rebuilt (accepted, because it loses no data).
* **Cold-cache UI:** until the first full index scan finishes, nothing may look empty because it hasn't been indexed yet:
  * **Fuzzy finder** works immediately from a direct filesystem walk of filenames (fast enough at 10k files), then switches to the index. The walk uses the same ignore rules as the indexer: skips `.git`, hidden files/directories, and `.gitignore`d paths, and does not follow symlinked directories. Frontmatter `aliases` become searchable only once the index finishes.
  * **Backlinks, Agenda, full-text search** show "Indexing… (n / total)" instead of results. No partial lists. A half-built Agenda that looks complete is worse than a spinner.
* **Vault identity:** `<vault-id>` is a random UUID, not a path hash. A registry (`Application Support/Anthology/vaults.json`) maps each UUID to a macOS **security-scoped bookmark** of the vault folder plus its last-known path. Bookmarks resolve after the folder is renamed or moved in Finder, so history and index follow the vault; on resolve, the stored path is updated.
* If a bookmark no longer resolves (folder deleted, or moved to another volume), opening that folder by path creates a new vault entry; the old entry is kept and shown under "Missing vaults".
* **Locate folder…** on a Missing vault lets the user pick its new folder (e.g. after a cross-volume copy or restore from backup). This rebinds a fresh bookmark to the **same** `<vault-id>`, reconnecting history. Rules before rebinding:
  * **Overlap check:** compare the folder's file paths against the latest snapshot tree; if under ~50% overlap, warn ("This folder doesn't look like that vault") and require confirmation. Skipped if the vault has no snapshots yet.
  * **One UUID per folder:** if the chosen folder is already registered under another vault UUID, refuse and show a dialog naming that vault:
    * Primary: **"Open [other vault] instead"** — or **"Switch to [other vault]"** (focuses its window) if it's already open.
    * **"Remove [other vault] (deletes N snapshots)"** — disabled while that vault is open in any window, with the hint "Close its window first to remove."
    * Cancel.
* **No nested vaults:** a folder can't be opened, or rebound via Locate folder…, as a vault if it is inside, or contains, another registered vault's folder (two watchers and two snapshot streams over the same files). Refuse with a message naming the other vault.
* **Folder identity** for the one-UUID and nesting checks: ask the filesystem, don't compare strings. Resolve symlinks (`realpath`), then compare `(st_dev, st_ino)` of the chosen folder against each registered vault root (equal → same folder), and walk the chosen folder's parents up to `/` checking for a vault root's `(dev, ino)` (→ nested inside); for the reverse direction, walk each registered root's parents looking for the chosen folder. Correct on case-insensitive and case-sensitive APFS, exFAT, and NFC/NFD names without guessing. Only vaults whose bookmarks currently resolve take part in this comparison. Missing vaults block nothing: their folder isn't found, was replaced, or has a file or a loop of links in its path. The one exception compares paths: a vault whose folder can't be checked right now, for example because of a permission or read error, isn't Missing and still blocks by its last-known path, because otherwise two vaults could manage the same files once the folder can be read again. A folder inside or around that path is refused as nested, and that exact path as unavailable; if the chosen folder can't be checked either, its own error is reported. When a Missing vault comes back (e.g. external drive reconnected), the nesting and one-UUID checks re-run before it opens, in case an overlapping vault was registered while it was offline.
* **Link path matching** (resolving `[x](<path>)` to files) is a separate concern: there, use Unicode normalization + case-folding matching the volume's case sensitivity.
* **Supported volumes:** any local volume (`statfs` has `MNT_LOCAL`): internal APFS/HFS+, external drives, and **cloud-provider folders** (iCloud Drive under `~/Library/Mobile Documents/`, Dropbox/OneDrive/Google Drive under `~/Library/CloudStorage/`), which are backed by local APFS.
* **Network volumes** (no `MNT_LOCAL`: SMB, AFP, NFS, WebDAV) are **blocked** in MVP: opening one shows an explanation (inodes and FSEvents aren't reliable there) and does not open the vault.
* **Online-only (evicted) files** in cloud-provider folders (`st_flags & SF_DATALESS`):
  * Never read during scans, so a startup scan can't stall or trigger mass downloads. A banner reports "N files are online-only. Set this folder to Keep Downloaded. Renames don't update links in files Anthology hasn't read."
  * **Index:** keep the file's last-known rows; mark them stale. If never indexed, list the file by name only.
  * **Snapshots:** carry forward the path's previous blob OID unchanged. A dataless file must never appear as deleted in a snapshot.
  * Opening an evicted file in the editor downloads it (user-initiated), then indexes it normally.
* **Symlinks inside a vault:** the indexer, finder walk, and editor ignore **all** symlinks, files and folders alike (no cycles, no reading outside the vault, no atomic save replacing a symlink with a regular file). Snapshots record them verbatim as Git symlink entries (mode `120000`), never following them. The watcher reports symlink changes, never following them, so the snapshot dirty set sees them.
* **Atomic saves** (write temp file + rename) copy the original file's metadata onto the temp file before the rename, using `fcopyfile(src, tmp, COPYFILE_METADATA)` (permissions, ACLs, xattrs incl. Finder tags, birthtime). Metadata copy failures (e.g. `EPERM` on a restricted xattr) are logged as warnings and **never block the save**.
* **Hard-linked files** (`st_nlink > 1`) are written in place instead, to avoid breaking the link. The disk-hash guard runs immediately before truncating, so an external edit made through the other link is caught by the conflict banner, not clobbered. (In-place writes aren't crash-atomic; accepted for this rare case.) If the write fails after truncating, the old text is written back, but only if the file still holds exactly what was written, and the file is then checked again. If that isn't possible, or the old text isn't there afterwards, the error carries the old text. An external save in that moment can be lost or damaged without notice (accepted for v1).

* Missing vaults can also be **removed**, which deletes their Application Support and Caches folders after a confirmation stating that snapshot history cannot be recovered.
* All per-vault state is **rebuildable from the vault files** except snapshot history (`repo.git` / the hidden ref) and the temporary record of a rename in progress.

### Parser, links, write-back & watcher contracts

Formal models and proofs live in `lean/`; implementations live in `crates/anthology-parse/` and `crates/anthology-vault/`.

* **Block parser & inline scanner (`crates/anthology-parse/`, `lean/`):**
  * Anthology's own CommonMark block parser + inline scanner; `reparse` always equals a full `parse` of the new text. Every block span ends at its last line of content (trailing blank lines belong to no block; unclosed fences, `$$` blocks, and HTML blocks 1–5 keep blank lines up to container end). List-item paragraph interruption follows CommonMark 0.31.2 at the line's own container level only (not lazy continuation).
  * **Display math `$$`:** exact `$$` (no adjacent `$`, not `\$$`) at block start (≤ 3 spaces indent) interrupts paragraphs; closes on a trailing `$$` with only spaces after; one-line `$$…$$` with trailing text is inline display math (first exact pair decides). `$$$$` alone is an empty block; inside open math, `$$$$` is not a closer (`$$$x$$$` is a paragraph, and `$$ x$$$` opens math that this line does not close). Blank lines and Markdown syntax stay raw inside; containers bound math (lines need the list or quote prefix or indent; a lazy line ends the container and the math with it, unclosed); `---` after a closed block is a thematic break.
  * **Syntax vs meaning:** `anthology-parse` emits raw token arguments and byte ranges; `anthology-vault` validates dates/intervals/repeats. Link labels may contain inline spans. Reference-style links (`[text][ref]`) are not recognised in MVP.
  * **Tags:** inline `#tag` allows letters, digits, combining marks, `_`, `-`, `/` with at least one letter, NFC-normalized (`#1`, `#-` are not tags). Frontmatter scalar `tags:` splits on commas and whitespace; list forms give one tag per item. Tags, priorities and `@` tokens are recognised inside emphasis (`*#tag*`, `**!high**`); a trailing `_` stays part of the tag unless it closes an open `_` emphasis, so `#__init__` is the tag `__init__` and `_see #foo_` is italic with the tag `foo`.
* **Link targets & rename rewrite (`crates/anthology-vault/src/links/`, `lean/`):**
  * First `#` starts the fragment; path is percent-decoded (invalid escapes literal; `%2F` is never a folder separator, so a target containing it never resolves and is never edited; HTML entities are not decoded). Only visible files match (exact spelling wins, then smallest path). URLs, targets starting with `www.` (in any letter case), `#heading`, empty, absolute, and trailing-`/` targets never resolve and are never edited.
  * **Canonical form:** `<shortest/relative/path>` with on-disk spelling (`./www.…` when starting with `www.`); control chars, `#`, `$`, `%`, `:`, `<`, `>`, `\`, and backtick are percent-encoded; spaces/accents stay literal; non-UTF-8 escapes stay encoded.
  * **Rename rewrite:** every previously resolving link still reaches the same file (across all visible files; backlinks cover notes only). Canonical links stay canonical; non-canonical links are edited only when they no longer reach their file, and become canonical. A dangling link in a moved note keeps naming the same location (including targets outside the vault), and that location moves with its folder if the folder is renamed; a dangling link in an unmoved note is left alone. Reverse rename restores canonical notes byte-for-byte when no dangling link already pointed at the destination. Rewritten text is reparsed before saving; if links differ, the note is skipped and reported. Notes modified externally, online-only notes needing edits, or read-only notes are skipped and reported; only notes visible both before and after the rename are rewritten or reported (gitignored notes and notes moved into or out of a hidden or ignored folder are neither).
  * **Undo:** moves files back and inverts only Anthology's edits (only the most recent rename can be undone, including external renames; undoing exposes the prior one). Refuses with no changes if a file is in the way (or case-fold collides with an ignored file). If the renamed file was deleted in the meantime, the link texts in other notes are still restored. Reports indexed notes whose working links break or redirect. Known limits: edge cases involving ignored-folder round-trips, user-replaced links with identical targets, unindexed/unread notes at rename time, and case-fold pairs (`strasse.md` / `straße.md`, impossible on APFS).
* **Renames on disk:**
  * **One at a time:** renames and their Undos run one at a time, in order. The toast with Undo appears when its own rename is finished.
  * **While indexing:** a rename started before the index is ready waits, says so, and runs when the index is ready.
  * **Unsaved typing:** a note with unsaved changes is saved before a link in it is updated, and then reloaded like any outside change. If it cannot be saved or already shows a conflict, it is skipped and reported.
  * **Read-only notes** are not changed. They are skipped and reported.
  * **Failed writes:** all new texts are prepared on disk before anything moves, so a full disk normally stops the rename with nothing changed. If a write still fails after the move, the rename stays, the other notes are updated, the failed ones are reported, and Undo is offered. The same holds when writing texts back fails during Undo.
  * **Crash and quit:** quitting waits until a running rename or Undo is finished. After a crash, the next launch finishes it and shows the usual toast, with Undo for a rename. It changes only notes that are still exactly as Anthology left them and reports the others. If nothing had moved yet, the rename is dropped. A small record in Application Support makes this possible and is deleted when the rename is complete.
  * **How long Undo lasts:** until the vault is closed. It is not kept across launches, except for a rename that a crash interrupted.
  * **Saves through a backup file:** some editors rename `a.md` to `a.md~` and write a new `a.md`. If a new file appears at the old name, links stay with the name and do not follow the old file. For a rename made outside Anthology, it waits about 1 second to see whether that happens. Known limit: if the user archives `today.md` and creates a new one at once, links go to the new one, and links inside the archived note are not updated.
  * **While Anthology was closed:** notes renamed in the meantime are treated at the next launch like a rename outside Anthology, with the toast and Undo. Known limit: if the cache was purged, the old names are unknown and links are not updated.
  * **Replacing a note's file:** on APFS, the new file and the note are swapped, and the one that comes out is checked. If another app had changed it, they are swapped back. This comes together with the crash record, and a file left over from a crash is never deleted unless its text is one Anthology recognises, because it can be another app's only copy. Other volumes check right before replacing.
  * **exFAT and FAT** cannot guarantee that a move overwrites nothing, so renames there are refused with a clear message in v1. Editing notes works.
  * **Accent form:** on a case-sensitive volume, a rename that changes only how an accent is stored is refused and changes nothing (accepted, rare).
* **Write-back:**
  * **Locate:** if the file is unchanged since it was indexed, the task is the line at the stored offset. If the file changed, it is the identical task line, but only if that line occurred exactly once in the indexed file and occurs exactly once now. Every identical line counts, including copies in code blocks. Otherwise the write aborts and the view refreshes. Headings play no part. A note with identical tasks that another app has just changed therefore needs a second click, so that an action cannot land on the wrong one of several identical tasks.
  * **Queued writes:** after each successful Agenda write or Undo, every action still queued on that note is located, by the rule above, in the file as it was just before that write, and then followed into the new file. An action that cannot be located there is cancelled. Without this, one write could make another task identical to the line that a queued action is looking for. Autosaves and link rewrites count as outside changes here. Known limit: if the user changes a task in the editor while an action on it is queued, and makes another task identical to its old line, the action can land on that other task.
  * If a write fails, later actions on the same task that were queued before its row refreshed are dropped too. An action taken on the refreshed row is kept. If an Undo fails only because its action was never written, no later action is dropped for it. Every cancelled or dropped action is reported to the Agenda as failed, so its row reverts. Known limit: if a repeating task is completed, its row refreshes before the write, and the user completes it again, both writes run and the task advances twice.
  * Before Anthology rewrites the links in a note, it writes the actions queued on that note.
  * If the note was renamed in the meantime, a queued write or an Undo follows it to its new path, and the Agenda is updated under that path. The note's rows reload under the new path, which counts as a refresh, so a task can briefly show its old state until its write finishes (accepted for v1).
  * If the note cannot be read when a write or an Undo runs, that is a failed write, with the same error toast, and later actions are dropped as for any failed write. It does not count as a refresh. The note's rows stay, marked stale.
  * If the note was deleted, every action and Undo queued on it fails, with the same error toast. An Undo still fails if the deleted note comes back, because it may be a different file. A note that moves into an ignored or hidden folder before the write runs counts as deleted here.
  * If another app saves the note by replacing its file, that is an ordinary outside edit, and queued actions are located in the new text. This includes editors that first rename the old file to a backup name. Only if the file that takes its place was itself a listed note does the old note count as deleted.
  * If the note is online-only, the write or Undo downloads it first, because the user asked for the change, as when a note is opened in the editor. If the download fails, the note counts as one that cannot be read.
  * Nothing is written if the file is no longer valid UTF-8, or if the edited text does not reparse to the intended task with every other task, link, tag, code span, math span and HTML element unchanged. Changing a date inside a link's label changes the link, so it aborts too.
  * **Undo** restores the previous line only if everything above the changed line, or everything below it, is as Anthology left it, and the number of identical lines is unchanged. Otherwise it aborts, also when a later action on the same task has been written, unless the line is again exactly what the undone action wrote. An Undo clicked while its action is still queued runs in click order, and fails if that action was not written. Each action can be undone successfully once. An Undo that failed can be tried again. The Agenda row changes back when the write finishes. Known limit: Undo can change another identical copy, if the user deletes the changed line and makes another copy identical to it, or moves an identical copy past the changed line. Known limit: Undo is refused if the text both above and below the changed line has changed since that write, even if Anthology itself changed it. Undo is offered only on the latest toast, so this is rare.
  * A new `@sched` goes at the end of the line, or right after the checkbox if the end fails the reparse check; if both fail, the write aborts. If a token is duplicated, the first valid one counts. Removing the repeat removes every valid repeat token. Removing an invalid token removes the first one on the line. Tokens on a task's wrapped lines do not count.
  * `byte_offset` is the start of the line. `line_hash` covers the whole line without its line ending. The stored task text is the title only, without checkbox, tokens or priority.
* **File watcher (`crates/anthology-vault/src/watcher/`, `lean/`):**
  * Uses `notify` with zero `unsafe`, maintaining an `lstat`-based inode table (never following symlinks; `SF_DATALESS` flags online-only) to derive Created / Removed / Changed / Renamed (including folder renames and overflow rescans). A path whose old inode still exists is a new hard link, not a rename; a file evicted or downloaded with no other change is Changed. Reports `RootLost` if the vault root renames (caller re-resolves bookmark and rescans against prior table); exFAT split-batch renames become Removed + Created. Reports everything except `.git/**`; index drops symlinks and hidden paths, snapshot dirty set takes all. Anthology's own writes update the table under the write lock.
* **Index updates:**
  * The index follows the watcher's file table, not whatever is on disk when an event is handled. A write by Anthology updates every hard-linked path of the file. An Agenda write-back through one path drops the pending actions shown under the others; their queued writes still run (accepted for v1).
  * An online-only file keeps the most recent content Anthology read for it, marked stale. It is matched by inode first, then by path. Matching by path applies only if the old file is gone from the vault and the new one was not already in the vault at another path; otherwise the file is listed by name only. Both conditions are for online-only files: a file that is not online-only but could not be read yet shows the replaced file's content, marked stale, until a retry works. If the old file is still in the vault under another name, the content shows under both names until then.
  * Last-known content is kept while the file stays in the vault, even if it leaves the index, for example because it is now ignored. It is forgotten when the file is deleted, so an online-only copy that arrives later is listed by name only.
  * A file with unchanged metadata is not re-read, except under the racy-clean rule used for snapshots. For the index, that rule is applied at launch, on a rescan and when the file is reported, not on every update. For a write by Anthology, the time it compares with is taken after the last byte and before the rename for an atomic save, and before the first byte for a write in place. A hard-linked note is therefore read once more after each save, so that another app's edit at the same moment is not missed.
  * Files and folders that cannot be read keep their rows, marked stale, and are never treated as deleted. The watcher reports everything it currently cannot read, and a path stays in that set until it can be read or is found to be gone. While the set is not empty, it is rechecked on a timer and whenever the app becomes active, because becoming readable may cause no event. When a folder that cannot be listed is renamed or moved, or a folder above it is, the watcher moves its known entries with it. macOS refuses to look up such a folder by inode, so if a known folder disappears and the watcher cannot tell where it went, it rescans the whole vault once before treating anything as deleted. Accepted for v1:
    * When Anthology itself renames a folder that cannot be listed, or a folder above it, its notes may show without the stale mark until the watcher has handled the rename.
    * A note moved out of a folder that then cannot be listed is shown twice, the old copy marked stale, until the folder can be listed.
    * A note moved into a folder that then cannot be listed is treated as deleted until the folder can be listed. If it is online-only by then, it is listed by name only.
    * If a folder and its parent are both replaced and the inner one cannot be listed, the old notes stay there, marked stale.
  * A file whose name ends in `.md`, in any letter case, is a note, so `README.MD` is indexed like `README.md`. This holds on case-sensitive volumes too.
  * A note that is not valid UTF-8 has no tasks in the Agenda until it is valid again.
  * Only `.gitignore` files inside the vault apply, not global excludes or `.git/info/exclude` (intentionally diverging from Snapshots, which honor standard git `.git/info/exclude`, so the Index stays vault-portable). Those inside folders that are already ignored are not read. An online-only `.gitignore` keeps its last-known rules. If Anthology never read it, it has no rules until it is downloaded, so the notes it would ignore are shown.
  * A write by Anthology that is not an Agenda write-back, such as an autosave, drops the pending Agenda actions on that file from the display. Their queued writes still run, so a row may briefly show its old state (accepted for v1).
* **Proptest policy:** Proptest regression persistence stays on, except for tests with a fixed seed, because the same seed repeats the failure.

---

## Vim Mode Specification

Vim mode is a core, first-class part of Anthology from M2 onward. It is toggleable at runtime (Command Palette / settings / config) and **OFF by default**, so standard macOS editing remains the default out of the box while Vim users get native, zero-latency modal editing built directly into the editor and workspace.

### Philosophy & architecture

* **Muscle-memory fidelity first:** Vim mode prioritizes compatibility with established Vim/Neovim muscle memory. Prose-friendly remaps (such as `j` → `gj`) are supported via declarative config, not forced as defaults.
* **Headless crate (`anthology-vim`):** The modal state machine, Vim keymap resolver (mode-scoped bindings and pending prefixes), motion/operator engine, text-object resolver, register store, jump list, and dot-repeat recorder live in a pure Rust crate (`crates/anthology-vim`) with **zero GPUI dependency**. It depends only on `anthology-text`, `anthology-parse`, and a small `LayoutQuery` trait it defines itself (for visual-line `gj`/`gk` and viewport scrolling); a thin adapter in `anthology-app` implements that trait over `anthology-layout`, so `anthology-layout` and `anthology-vim` never depend on each other. Named app actions are executed by the `CommandRegistry` in `anthology-app`.
* **Model-first Lean verification:** Following `CLAUDE.md`, the core modal state machine and `Esc` stack, UTF-8/grapheme-safe ranges, text-object span invariants, and semantic dot-repeat/undo soundness are modelled and proved in Lean and differential-tested against the Rust implementation, alongside property tests and golden keystroke-sequence tests.
* **Extensibility seams:** Every motion, operator, text object, and app action routes through `CommandRegistry` + a declarative keymap table and a `RegisterStore` abstraction, with a key-event recording seam so future versions can add macros (`q`/`@`), named registers (`"a`–`"z`), local/global marks (`m`/`'`), and richer Ex commands without architectural rewrites.

### Modes (v1)

* **Normal**, **Insert**, **Visual** (characterwise `v`, linewise `V`, blockwise `Ctrl-V`), **Operator-pending**, **Replace** (`r` single-char, `R` replace mode), **Search** (`/` forward, `?` backward), and **Command-line** (`:`).
* **Read-only buffers** (Previous versions preview, non-UTF-8 files): all motions, Visual selections, search, and yanks work normally; mutating operators and Insert/Replace entry no-op cleanly with a subtle status notice.

### Live Preview & variable-height canvas interaction

* **Logical vs. visual lines:** `j`/`k` always move by **logical (buffer) lines**; `gj`/`gk` move by **visual (soft-wrapped) lines** (standard editing mode handles visual-line navigation naturally; Vim users who prefer visual `j`/`k` can remap `j = "gj"` / `k = "gk"` in config).
* **Buffer-authoritative & Unicode-safe reveal-on-enter:** All horizontal motions (`h`/`l`, `w`/`b`/`e`/`W`/`B`/`E`, `f`/`F`/`t`/`T`/`;`/`,`, `0`/`^`/`$`), operators, and dot-repeat operate on the authoritative Markdown buffer (never skipping hidden syntax). Internal byte offsets are always UTF-8 character-boundary and grapheme-cluster safe: cursor movement and edit ranges never produce invalid UTF-8 or split a multi-byte code point or user-perceived character. When the cursor lands inside an inline span (link, `**bold**`, `` `code` ``, `$math$`), that span reveals its raw syntax per DESIGN.md §2.
* **Block cursor on span boundaries:** In Normal/Visual/Operator-pending mode, the block cursor sits *on* a grapheme cluster rather than between characters. Sitting on an opening or closing delimiter (`[`, `)`, `$`, `*`, `` ` ``) counts as inside the span and reveals it.
* **Multi-line collapsed blocks (`$$...$$`, YAML frontmatter):** Moving vertically with `j`/`k` enters their raw lines directly (revealing the block on entry and collapsing it again when the cursor leaves). Task lines reveal their raw tokens when the cursor is on the line and collapse to pills when the cursor leaves.
* **Visual selection reveal:** Any inline span or multi-line block (`$$...$$`, frontmatter, task pills) intersecting a Visual selection reveals its raw syntax while selected, so the user always sees the exact bytes being yanked, deleted, or changed.
* **Mouse selection:** a double-click from Normal, Visual or Operator-pending enters `v` on the word and a triple-click enters `V` on the line, cancelling any pending operator, while in Insert the selection stays native and any key that types or deletes replaces it. A single click in Visual returns to Normal with the caret at the click (Shift-click extends instead), and typing over a mouse selection in Replace (`R`) deletes it and continues in Insert, as Visual `c` does. Text deleted by typing over a mouse selection in Insert or Replace goes to no register and leaves `""` untouched, as Insert-mode Backspace does. A checkbox click in Visual toggles the task and returns to Normal with the caret left at the Visual head.

### Core editing mechanics

* **Standard motions, counts, operators:** Full core Vim set — counts (`[count]motion`, `[count]operator[count]motion`), operators (`d`, `c`, `y`, `>`, `<`, `=`, `gu`, `gU`, `g~`), line/char shorthands (`~` toggles the case of the character under the cursor and moves right, as stock Vim with `notildeop`, `dd`/`cc`/`yy`, `D`/`C`, classic Vim `Y` as `yy` — remappable to `y$` in config — `x`/`X`, `s`/`S`, `J`/`gJ`, `p`/`P`, `o`/`O`, `i`/`I`/`a`/`A`), scroll motions (`Ctrl-D`/`Ctrl-U`/`Ctrl-F`/`Ctrl-B`, `zz`/`zt`/`zb`), and `%` bracket matching.
* **Mode-specific control chords:** In **Normal** mode, `Ctrl-R` performs redo; in **Normal/Visual** mode, `Ctrl-W` starts window/panel navigation. In **Insert** mode, standard Vim bindings are preserved: `Ctrl-W` deletes the previous word, and `Ctrl-R <reg>` inserts register contents (e.g., `Ctrl-R "` or `Ctrl-R +`).
* **Registers & system clipboard:** Separate unnamed register (`""`) and macOS system clipboard (`"+` / `"*`) by default, matching stock Vim/Neovim so `d`/`x`/`c` do not clobber the system clipboard. Black-hole register (`"_`) supported. Standard `⌘C`/`⌘V`/`⌘X` always use the system clipboard. A config option (`clipboard = "unnamedplus"`) syncs `""` with the system clipboard.
* **In-buffer search (`/`, `?`, `n`, `N`, `*`, `#`):** Standard Rust regex syntax with **`ignorecase = true` and `smartcase = true`** by default (case-insensitive unless the pattern contains an uppercase letter), incremental highlight while typing, and `wrapscan` on. `*` and `#` automatically escape regex metacharacters and match whole words. `:noh` is the canonical command to clear persistent search highlights; clearing highlights on `Esc` in Normal mode is opt-in via `clear_search_on_esc` (default `false`).
* **Undo (`u` / `Ctrl-R`) & semantic dot-repeat (`.`):**
  * Each Insert session (enter Insert → type → `Esc`) commits as one undo transaction, matching `anthology-text` undo groups and `⌘Z`/`⇧⌘Z`.
  * `.` performs **semantic repeat** on **committed mutations only** (never non-mutating operations such as `y` yank, `/` search, cursor motions, or pane/tab navigation): it repeats committed buffer edits (operators, changes, Insert sessions including expanded math snippets) AND committed Anthology Normal-mode mutations (task toggle, cancel, defer, priority cycle, line ↔ task, line ↔ bullet).
  * After typing over a mouse selection in Insert or Replace, `.` replaces a span of the same extent from the caret (the same number of grapheme clusters on one line, or the same number of lines plus the same clusters on the last line), clamped at the line or buffer end, as one undo step.
  * Interactive pickers (`[[` link picker, `@` date popover, `gl`/`⌘K`) commit as single undo steps; if triggered inside an Insert session, `.` replays the resulting inserted text rather than re-opening the picker UI.
* **Jump list (`Ctrl-O` / `Ctrl-I`):** Tracks jumps both within a note and **across notes** (`gf`, `gF`, `Ctrl-W f`, `gg`, `G`, `/`, `?`, Agenda jump, Backlinks jump, Fuzzy Finder), so following a chain of links and jumping back with `Ctrl-O` works seamlessly.
* **Minimal `:` Ex-commands:** `:w` (save immediately, through the same disk-hash guard as autosave), `:q` (flush any pending < 300 ms autosave and close the current tab, and the pane when it was its last tab; refuses if an unresolved conflict banner or deleted-on-disk banner is active), `:wq` (save and close), `:q!` (close the current tab, and the pane when it was its last tab, immediately without prompting, discarding every buffer edit not yet written to disk — normally under 300 ms of edits, or everything since the last successful write while autosave is paused (such as under a conflict or deleted-on-disk banner) or failing — and dismissing an active conflict, deleted-on-disk, or read-only state without saving; never reverts data already written to disk), `:e <path>` (vault-relative, with `./`/`../` relative to the current note; enforces vault containment after lexical normalization and symlink resolution of the longest existing ancestor; refuses internal/hidden metadata paths such as `.git`; managed `.md` notes only and refuses missing parent directories rather than auto-creating them, matching stock Vim; an uncreated `:e` buffer keeps autosave inactive until the first `:w` — so `:e typo.md` then `:q` creates nothing and `:q!` drops it — and the first `:w` creates atomically via `O_CREAT | O_EXCL` / disk-hash guard before activating normal 300 ms autosave), `:sp` / `:vsp` (splits), `:s/pat/rep/[g][i][c]` and `:%s/...` (with Visual range `:'<,'>s/...`; `/c` highlights each match with a command-line `(y/n/a/q/l)` prompt where `Esc` = `q`, commits all accepted replacements in one session as one undo step, and stops on `q`/`Esc` while keeping accepted replacements), `:noh`, `:set [no]number|[no]relativenumber|[no]smartcase|[no]ignorecase`, and Anthology commands (`:Agenda`, `:Backlinks`, `:Versions`, `:Source`, `:ImportVimConfig`).
* **Escape, IME, and macOS chords:**
  * All macOS `⌘` shortcuts (DESIGN.md §9, plus `⌘C`/`⌘V`/`⌘X`/`⌘Z`/`⇧⌘Z`/`⌘A`/`⌘W`/`⌘Q`) work in every Vim mode and are never shadowed.
  * `Ctrl-[` and `Ctrl-C` act as `Esc` aliases.
  * Strict `Esc` priority stack: (1) exit an active `:s/.../c` confirm prompt (`q`, keeping accepted replacements) → (2) cancel active IME composition (staying in Insert/Search/Command-line) → (3) close open inline popover (`[[` or `@`, keeping typed literal text and staying in Insert) → (4) cancel a pending count, operator (Operator-pending) or key prefix and close the which-key strip, staying in the mode the keys were typed in → (5) exit Insert / Visual / Replace / Search / Command-line to Normal → (6) if `clear_search_on_esc = true`, clear active search highlights in Normal mode → (7) last, while previewing a previous version, leave the preview (**Back to current**, DESIGN.md §6), only when no earlier level applied.
  * Leaving Insert or Replace at level (5), with `Esc`, `Ctrl-[` or `Ctrl-C` alike, steps the caret back one grapheme cluster, onto the character before it, as in Vim: `foo|` lands on the last `o`, `fo|o` on the first `o`, and `日本|` on `本`; right after `a`, an immediate `Esc` lands back on the character it was pressed on. The caret never stops inside a cluster, never moves before column 0 and never moves onto the previous line, so `|foo` and an empty line stay put. A session started with a count first repeats its typed text: `3ix` then `Esc` gives `xxx` with the caret on the last `x`, and `Ctrl-C` and `Ctrl-[` apply the count exactly as `Esc` does. Cancelling a pending key in Insert at level (4) does not move the caret. Syntax reveal refreshes at once for the new caret position.
  * Normal, Visual, and Operator-pending modes bypass IME dead-key composition and consume raw keystrokes directly.

### Anthology text objects & structural motions

Powered directly by `anthology-parse` spans, alongside all standard Vim text objects — explicitly preserving `it`/`at` (HTML/XML tag blocks) as well as `iw`/`aw`, `iW`/`aW`, `ip`/`ap`, `is`/`as`, `i"`/`i'`/`` i` ``, `i(`/`i[`/`i{`/`i<`:

| Text object | Inner (`i…`) | Around (`a…`) |
|---|---|---|
| `i$` / `a$` | Math content inside `$…$` or `$$…$$` | Full math span including `$` / `$$` delimiters |
| `il` / `al` | Link label inside `[label](<target>)` | Full Markdown link `[label](<target>)` |
| `ic` / `ac` | Fenced code block body lines | Full fenced code block including ```` ``` ```` fences |
| `ih` / `ah` | Body lines under current Markdown heading | Heading line plus its entire section (up to next same/higher-level heading) |
| `i*` / `a*` | Emphasis content inside `*…*` or `**…**` | Full emphasis span including `*` / `**` delimiters |
| `i_` / `a_` | Emphasis content inside `_…_` or `__…__` | Full emphasis span including `_` / `__` delimiters |

* **Resolution rules (`anthology-parse` spans):** both heading boundaries and inline objects query `anthology-parse` spans, so `#` lines inside fenced code blocks and delimiters inside code spans or escapes are ignored.
  * **`ih` / `ah`:** linewise; no-op in preamble/frontmatter before the first heading; matches the nearest enclosing heading of any level through the line before the next heading with `level <= current_level` or EOF (`ah` includes heading + trailing blank lines; `ih` selects body below heading excluding trailing blank lines; if a heading has no body lines or only blank lines, `ih` is a no-op while `ah` still selects heading + trailing blanks).
  * **Inline objects (`i$`/`a$`, `il`/`al`, `i*`/`a*`, `i_`/`a_`):** if the cursor is inside a span, select it; otherwise seek forward on the current line only (first parsed span of that kind starting at or after the cursor on the current line; no-op if none). Multi-line `$$` matches when the cursor is already inside the block (`i$` = content between `$$` delimiters, `a$` = including both `$$` delimiters).

Structural jump motions (Normal & Visual, accept counts; chosen to avoid conflicting with Vim's `]m`/`[m` method motions and Neovim 0.11's `]l`/`[l` location-list and `]t`/`[t` tag-matchlist defaults):

| Keys | Motion |
|---|---|
| `]]` / `[[` | Next / previous Markdown heading in Markdown buffers (`[[` in Insert mode remains the inline link picker; Neovim 0.11's terminal-buffer prompt navigation does not apply) |
| `]$` / `[$` | Next / previous math span (inline or display) |
| `]k` / `[k` | Next / previous Markdown link in note (echoes `⌘K`) |
| `]-` / `[-` | Next / previous open task (`- [ ]`) in note |
| `]d` / `[d` | Next / previous diagnostic (broken math or invalid task token; intentional deviation from stock Vim's C-style macro-definition search, adopting Neovim 0.11's diagnostic-navigation semantics) |

### Anthology custom bindings (`g`-prefix & `<Space>` Leader)

* **Cursor-local `g`-prefix** (Normal & Visual):
  * `gf` — follow **note link** under cursor (pushes to `Ctrl-O` jump list). On a dangling note link, shows a non-blocking prompt/toast to create the note (never silently creates files on disk).
  * `gF` — preserved with standard Vim semantics (follow note link under cursor and jump to a trailing `:line` number if present).
  * `Ctrl-W f` / `Ctrl-W gf` — follow note link under cursor in a split / new tab (standard Vim).
  * `gx` — open **external URL** under cursor in the default browser.
  * `gl` — same as `⌘K` (in Visual: link selection; in Normal: edit link under cursor, or insert link at cursor).
  * `Enter` keeps standard Vim behavior (first non-blank character of next line).
* **`<Space>` Leader** (default leader `" "`, configurable; active only in the editor in Normal and Visual mode, so in the Agenda, File Tree and other panels `␣` keeps its own meaning, e.g. Done in the Agenda; all task actions live under `<Space>t` without claiming top-level keys):
  * **Tasks (`<Space>t`):** `<Space>tt` toggle done (identical semantics to `⌘↩`, see "Tasks" above), `<Space>tc` cancel (`[-]`, `⌥⌘↩`), `<Space>tl` line ↔ task (`⌘L`), `<Space>tb` line ↔ bullet (`⇧⌘L`), `<Space>td` defer +1d (`@sched`), `<Space>tD` open `@` date popover, `<Space>tp` cycle priority (`none` → `!high` → `!med` → `!low` → `none`), `<Space>tf` fix invalid token on line. All `<Space>t` mutations support Visual selections as a single atomic undoable transaction.
  * **Links (`<Space>l`):** `<Space>ll` link/edit (`⌘K`), `<Space>lu` unlink (`[label](<target>)` → `label`), `<Space>lb` toggle Backlinks panel.
  * **Math (`<Space>m`):** `<Space>mm` insert display math (`$$...$$`), `<Space>mi` insert/wrap inline math (`$...$`).
  * **Workspace & panels:** `<Space>f` fuzzy finder, `<Space>/` full-text vault search, `<Space>a` toggle Agenda (from the editor; with the Agenda focused, close it with `⌘J` or `Ctrl-W q` / `Ctrl-W c`), `<Space>e` toggle File Tree, `<Space>h` toggle Previous Versions, `<Space>u` toggle Source/Live Preview, `<Space>n` new note, `<Space>r` rename note, `<Space>p` command palette.
* **Splits & tabs (Normal/Visual):** `Ctrl-W` (`h`/`j`/`k`/`l` moves focus seamlessly across editor splits **and** open side panels — File Tree, Backlinks, Versions; `v` split right, `s` split down, `q` / `c` close the current tab, and the pane when it was its last tab, `o` close other panes, `w` cycle panes, `=` equalize, `f` open link under cursor in split, `gf` open link under cursor in new tab); `gt` / `gT` next/previous tab.

### Configuration & `.vimrc` import (v1)

* **Canonical config:** Declarative TOML at `~/Library/Application Support/Anthology/config.toml` under `[vim]`, hot-reloaded on save. Parse or binding errors surface in a non-blocking notice and keep the last valid keymap active (a broken config never bricks the editor).
* **Options:** `enabled` (bool, default `false`), `leader` (default `" "`), `clipboard` (`"separate"` | `"unnamedplus"`, default `"separate"`), `ignorecase` (default `true`), `smartcase` (default `true`), `clear_search_on_esc` (default `false`), `number` (default `false`), `relativenumber` (default `false`), `timeout_ms` (default `500`), `which_key_delay_ms` (default `300`).
* **Mode-scoped non-recursive remaps:** `[vim.maps.normal]`, `[vim.maps.insert]`, `[vim.maps.visual]`, `[vim.maps.operator_pending]` map a key sequence to either another key sequence (e.g., `j = "gj"`, `Y = "y$"`, `jj = "<Esc>"`) or a named `CommandRegistry` action (e.g., `"<leader>a" = "agenda.toggle"`).
* **Precedence & conflict handling:** User `[vim.maps.*]` entries override Anthology's built-in Vim defaults for that mode and LHS; duplicate LHS entries in the same mode emit a non-blocking warning (last definition wins, matching Vim); prefix overlaps are disambiguated by `timeout_ms`.
* **`.vimrc` / `.ideavimrc` import:** One-shot importer (Command Palette: **Import Vim config…**) that parses a supported subset (`nnoremap`, `inoremap`, `vnoremap`, `onoremap`, `mapleader`, and `set` options matching the options listed above, including `timeoutlen` → `timeout_ms`), writes them into canonical `[vim]` TOML, and reports any unsupported lines or shadowed bindings without failing the import.
