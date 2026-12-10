# Anthology — v1 Product Spec

Anthology is a personal knowledge and work environment. The vision is one place that brings together writing, journaling, research, ideas, tasks, projects, and external information sources, so that separate thoughts and works become a connected whole. This spec covers v1 only; the parts of the vision that it does not describe are not decided.

v1 is local-first and native, with zero WebViews, and works on plain Markdown files. It pairs Obsidian's atomic linking and live math rendering with Org-mode's task scheduling, live queries, and invisible Git history, and is built for sub-frame input latency and plain-text longevity.

## v1 Core Specification

### Editor & Live Preview

* **Zero-WebView GPU canvas:** Native text shaping and rendering with zero browser overhead.
* **True Live Preview:** Markdown syntax hides on inactive lines and reveals cleanly when the cursor enters the span or line.
* **Strict LaTeX + fast math input:** Inline (`$...$`) and display (`$$...$$`) LaTeX rendered natively inline, paired with built-in, math-context-aware auto-expanding snippets (e.g., `mk` for inline math, `sr` for superscripts, auto-fractions) that only trigger inside math delimiters.
* **Inline images:** Local and relative Markdown images rendered directly inside the flow without breaking line scrolling.
* **First-class Vim mode:** Core part of the editor (toggleable at runtime, OFF by default). Ships in MVP with Normal, Insert, Visual (char/line/block), Operator-pending, Replace, Search, minimal `:` command-line, counts, standard + Anthology text objects (`ciw`, `da"`, `ci$`, `cil`), structural jumps, jump list, `<Space>` Leader + `g`-prefix bindings, semantic dot-repeat across math and tasks, and declarative TOML remapping with `.vimrc` import. Details in "Vim Mode Specification" below and DESIGN.md §9a.

### Atomic Notes & Frictionless Linking

* **Pure Markdown on disk:** Standard `.md` files and standard `[label](path.md)` links so the vault stays portable outside the app.
* **Low-friction link gestures:** `⌘K` links the selection (or inserts or edits a link) by fuzzy-picking a note or pasting a URL; typing `[[` opens an inline note picker. Both write standard `[label](<path.md>)` links (never wikilinks) and leave the cursor past the closing `)`. In Vim mode, `gl` on a Visual selection does the same as `⌘K`. Details in DESIGN.md §5b.
* **Refactor-safe graph:** Background file watcher auto-updates inbound links vault-wide whenever a file is renamed or moved, alongside a live Backlinks panel.

### Org-Style Tasks, Agenda & Live Queries

* **Tasks anywhere:** Any Markdown checkbox in any note participates in scheduling via compact inline tokens on disk:

  ```markdown
  - [ ] Draft storage engine spec @sched(2026-12-03) @due(2026-12-05) @every(1w) !high
  ```

* **Pill rendering + natural-language input:** Inactive task lines collapse raw tokens into subtle interactive pills. Typing `@` on a task line opens a natural-language date popover (`next tue`, `+3d`, `every mon`) that writes canonical ISO dates to disk.
* **Vault-wide Agenda with write-back:** One keybind toggles the Agenda view (overdue, today, upcoming). Checking off, deferring, or completing a repeating task mutates that exact line in its source `.md` file.
* **Inline live query blocks:** Fenced query blocks inside any note dynamically render filtered task or note lists that update live as the vault changes:

  ````markdown
  ```query
  type:task status:open due:<=7d tag:#ml sort:due
  ```
  ````

### Invisible Git Engine

* **Google Docs-style local history:** Debounced auto-commits on idle, tab switch, or focus loss—no manual staging or commit messages required.
* **Visual time-travel:** Per-note timeline scrubber with side-by-side diffs and one-click section or file restore.
* **Optional remote sync:** If a Git remote is configured, runs background pull/push automatically. Merge conflicts route to a plain visual resolver rather than dumping conflict markers into your notes.

### Workspace & Navigation

* **Instant session restore:** Launches straight into your last open tabs and splits, with Agenda a single keybind away.
* **Sub-10 ms navigation:** Fuzzy file finder, full-text vault search, and quick command palette.
* **Optional file tree:** a sidebar file tree, hidden by default; the finder stays the primary navigation. Moves in the tree run the normal link rewrite.

UI behaviour and visual design live in `DESIGN.md`; design values in `crates/anthology-app/tokens.json`.

---

## Technical Architecture Breakdown

Separating the app into five strict layers keeps the core fast and prevents the UI from tangling with storage.

### 1. Headless Vault Core (`vault-core`)

Keep every non-rendering operation in a standalone library with zero UI dependencies: file watching, Markdown/task parsing, link refactoring, search indexing, query execution, and Git operations. This makes testing trivial and guarantees you can bolt on an MCP server or CLI later without touching editor code.

### 2. Buffer, Parser & Live Layout (The Hardest Subsystem)

* **Text buffer:** A Rope (`ropey`) for fast edits and byte-to-line indexing on large files.
* **Incremental parsing:** Fast Markdown AST pass plus a lightweight inline scanner for math spans, links, and `@token(...)` task metadata.
* **Variable-height GPU canvas:** The core engineering challenge in zero-WebView Live Preview is mapping cursor navigation and Visual selection cleanly across variable-height inline widgets (equations, images, task pills). Model every visual line as a sequence of *inline runs*—either shaped text glyphs or fixed-box inline embeds—each mapped back to exact byte ranges in the rope.
* **Native stack options:** A Rust GPU framework (`GPUI` or custom `wgpu` + `parley`/`cosmic-text`) delivers native frame pacing and tiny memory footprints.

### 3. Zero-WebView LaTeX Strategy

Embedding a JS runtime just for KaTeX defeats the zero-WebView goal. Two clean native approaches:

* **`MiTeX` + Typst math layout (recommended):** Parse strict LaTeX math syntax into a Typst math AST, lay it out natively in Rust via Typst's math engine, and rasterize/cache the resulting vector paths as GPU textures keyed by the content hash of the TeX string. You keep 100% standard LaTeX on disk with microsecond incremental re-renders.
* **`MicroTeX` (C++ FFI):** Battle-tested native TeX math renderer compiled directly into the binary, also cached to GPU textures by hash.

### 4. Index, Query Compiler & Safe Write-Back

* **Storage:** Embedded SQLite (WAL mode) storing `files`, `links`, `tags`, `tasks`, and an FTS5 virtual table for full-text search. Rebuildable from scratch from the `.md` files at any time—the filesystem remains the sole source of truth.
* **Line-safe write-back:** Every indexed task stores `(file_id, byte_offset, line_hash)`. When Agenda or a query block edits a task, the engine verifies `line_hash` before patching that line—if the file changed externally, it re-locates the task or aborts cleanly instead of corrupting text.
* **Query engine:** Compile the fenced `query` DSL directly into parameterized SQLite queries; subscribe visible query blocks to table invalidation events from the file watcher.

### 5. Background Git Worker

* Run `gitoxide` (pure Rust) or `libgit2` on a dedicated async worker thread so disk and network I/O never stall a UI frame.
* Keep auto-commits cheap on a local branch (or direct to `main` with optional periodic squashing of sub-minute micro-snapshots).
* For optional remote sync, run `fetch` then rebase/merge in an in-memory index; only touch the working tree when clean, otherwise surface the conflicting hunks in the UI.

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

## Decisions Log (2026-12-01)

Settled decisions that unblock the MVP. These override anything ambiguous above.

### Platform & scope

* **Platform:** macOS only for v1.
* **UI stack:** GPUI, pinned to a specific git revision. (Native IME via `NSTextInputClient` and Metal rendering come with it.)
* **Unit of thought:** atomic notes, one file per note. No outline refiling.
* **Org slice kept:** tasks + Agenda, live queries over tasks/notes. **Dropped:** Babel / executable blocks, inline tables, property drawers.
* **Extensibility:** zero-plugin v1; Lua via `CommandRegistry` in v2.
* **Distribution:** desktop-only; sync is Git.

### MVP slice (first usable build)

In: live preview, inline/display math, Vim mode (core modal editing, Anthology text objects/bindings, declarative TOML config + `.vimrc` import), links + backlinks + rename-safe rewrite, YAML frontmatter, tasks with pills and `@` date popover, Agenda with write-back (incl. Inbox), autosave, local auto-commit, minimal per-note "Previous versions" list with whole-file restore.

After MVP (still v1): query blocks, timeline scrubber + side-by-side diffs + section restore, remote sync + conflict resolver, inline images. Post-v1 Vim extensions: macros (`q`/`@`), named registers (`"a`–`"z`), marks (`m`/`'`), rich Ex commands.

### Notes, links & frontmatter

* **Link form:** relative, angle-bracketed: `[label](<../Projects/My Note.md>)`. Renames/moves rewrite links **into** and **out of** the moved file.
* **Frontmatter:** YAML frontmatter supported; hidden in live preview on inactive lines. `tags:` and `aliases:` are indexed.
* **New note location:** same folder as the current note; if no note is focused (e.g. Agenda), vault root.
* **Filenames:** title as typed (`My Note.md`). Illegal path characters (`/`, `:`, leading `.`, control chars) are sanitized in the filename only; the raw title is kept as the `# Title` heading. Collisions append ` 2`, ` 3`, … — never overwrite.

### Tasks

* **Syntax:** `- [ ]` open, `- [x]` done, `- [-]` cancelled. Priority `!high` / `!med` / `!low`. Tags: inline `#tag` on the task line, plus inherited frontmatter tags of the note.
* **Inherited tags** are used for filtering only; the Agenda row shows only inline tags as badges.
* **Dates:** date-only in MVP (`@sched(YYYY-MM-DD)`, `@due(YYYY-MM-DD)`). Floating local dates, system time zone; "today" rolls at local midnight. Times (`T09:00`) are post-MVP.
* **Repeats:**
  * `@every(1w)` — next occurrence computed from the scheduled date.
  * `@after(1w)` — next occurrence computed from the completion date.
  * Completing a repeating task **advances its dates in place**. No completed copy is written; Git history is the log. (Opt-in completed copies may come later.)
  * **Catch-up:** if several occurrences were missed, advance straight to the first date ≥ today. One click, never N clicks.
* **Identity / write-back:** no IDs on disk. Each task stores `(file_id, byte_offset, line_hash)`. To locate it: if the file is unchanged since it was indexed, use the line at the stored offset; if it changed, use the identical task line only if it occurred exactly once before and occurs exactly once now; otherwise abort (and refresh the view). Details in M1 decisions, "Write-back".

### Agenda

* **Placement:** a task appears on its `sched` date if set, else its `due` date.
* **Overdue:** incomplete and past `due`. Shown in the Overdue section with hard-deadline styling.
* **Missed scheduled:** incomplete, past `sched`, not past `due` (or no `due`) → rolls forward into **Today** with a muted label (`Scheduled 2d ago`). An unfinished task never drops off the Agenda by itself.
* **Due wins (2026-12-05):** a task whose `due` is today is in **Today** and one whose `due` is before today is **Overdue**, even when its `sched` is later. A task due today never waits in Upcoming.
* **Inbox:** open tasks with no `sched` and no `due` appear in a collapsible **Inbox / Unscheduled** section.

### Saving & external edits

* **Autosave:** ~300 ms after the last keystroke.
* **Disk-hash guard:** each open buffer tracks the `disk_hash` of what it last read or wrote. Before every autosave write, re-hash the file on disk; if it differs, **abort the write** and show the conflict banner.
* **Conflict banner:** "Keep mine / Take theirs" with an inline diff preview.
* **External change with a clean buffer:** reload silently, applied as an edit transaction so the undo stack survives (the reload itself can be undone).
* **Encoding:** UTF-8 only; preserve each file's LF/CRLF. Non-UTF-8 files open read-only with an explicit banner explaining why.

### Git snapshots

**One snapshot path for every vault.** All auto-snapshots are commits on the hidden ref `refs/anthology/snapshots`. Anthology never commits to a branch, never moves `HEAD`, and never reads or writes `.git/index` (so no `index.lock` contention and no clobbered staged hunks).

* **Repository location:**
  * *Vault is already a Git repo* → use its `.git`; snapshots go to `refs/anthology/snapshots` there.
  * *Vault has no repo* → Anthology creates a bare repo at `~/Library/Application Support/Anthology/vaults/<vault-id>/repo.git` with the vault as its work tree. Nothing is added to the vault folder, so iCloud Drive / Dropbox never sync (and corrupt) a `.git` directory.
  * Only repo *discovery* differs between the two; snapshot, history and restore code is identical.
* **Building a snapshot:** construct tree objects directly in memory from the working tree, honoring `.gitignore` (and `.git/info/exclude` when present). Untracked files are included. Files larger than **10 MB** are skipped (and listed in a non-blocking notice) so a stray video or dataset never bloats `.git/objects`.
* **Incremental hashing:**
  * During normal editing, the file watcher (FSEvents) and Anthology's own writes feed a **dirty-path set**. A snapshot is attempted only when the set is non-empty, and only dirty paths are rehashed; unchanged subtrees reuse the previous snapshot's tree OIDs.
  * If the resulting root tree OID equals the previous snapshot's, **no commit is written**.
  * A **stat cache** (`path → (mtime_ns, ctime_ns, size, inode, blob_oid)`) lives in `~/Library/Caches/Anthology/<vault-id>/`. The full-vault stat scan runs only at startup (in the background, off the launch path) and on reconciliation (crash recovery, FSEvents `MustScanSubDirs`/overflow). A cache miss just rehashes; all stat fields must match for a hit, so false *hits* can't happen.
  * **Racy-clean rule** (as in Git's index): an entry whose `mtime_ns` is ≥ the time the cache entry was written is treated as dirty and rehashed.
* **Ref update:** compare-and-swap — update `refs/anthology/snapshots` only if it still points at the parent Anthology built on (gitoxide ref transaction). On conflict, rebuild on the new tip and retry.
* **Triggers:** 30–60 s of idle, plus window blur, tab switch, and quit. Independent of the ~300 ms autosave.
* **Identity:** repo/global `user.name`/`user.email`; if unset, `Anthology <anthology@localhost>` for Anthology's commits only.
* **No history rewriting** in MVP (no squashing, no gc of snapshots).
* **Remotes:** default `git push` does not send `refs/anthology/*`; `git push --mirror` would. Documented, not prevented.
* **Scope of history:** snapshot history is **machine-local**. It does not travel with the vault across Macs (fresh vaults keep `repo.git` outside the synced folder; existing repos don't push the hidden ref). Cross-machine history is v2 remote sync.

### Previous versions (MVP history UI)

* **Data source:** a SQLite table `file_versions(path, commit_oid, blob_oid, timestamp)`, written whenever a snapshot changes a file's blob. The panel is a single query, not a history walk.
  * The table is a **derived cache**: if the DB is wiped or the schema bumps, it's rebuilt on a background worker by walking `refs/anthology/snapshots`, never on the launch path. If the user opens the panel before it finishes, it shows "Indexing history…".
  * Only commits where this file's blob OID changed are listed. No rename-following in MVP.
* **Git commits fallback:** for pre-existing repos, the panel also shows a separate **"Git commits"** section (below **"Auto-snapshots"**): the last 50 `HEAD` commits that touched the file, walked lazily on first open and cached. The two sections are not merged or deduplicated.
* **Badge:** each entry shows `+N / -M` lines **relative to the previous version of that file** (what changed at that point), computed lazily for visible rows only.
* **Preview before restore:** clicking an entry opens a read-only preview of that version with a **Restore this version** button. No blind restores.
* **Safe restore:** before restoring, take a snapshot of the current state; then apply the restored text through the normal editor buffer as one edit transaction, so `Cmd-Z` reverts it.

### Math

* **Renderer:** MiTeX → Typst math layout, cached by TeX-string hash.
* **Errors:** no error styling while the cursor is inside the math span. On cursor exit, broken math shows raw TeX in red with the error in a tooltip.
* **Coverage gate:** before MVP, verify `\mathbb`, `\mathcal`, `\mathrm`, `\text`, `\operatorname`, `aligned`, `cases`, `pmatrix`/`bmatrix`, and `\frac`/`\sqrt`/`\sum`/`\int` render correctly. No `\newcommand` / macro file in MVP.

### Performance targets

* Vault: 10k notes, 50k tasks, files up to 1 MB.
* Fuzzy finder opens and returns results < 10 ms.
* Launch to editable restored note < 300 ms.
* Keystroke-to-photon within one frame at 120 Hz on Apple Silicon.

### App state

* Per-vault state never lives in the vault. One vault per window. It is split by whether it can be rebuilt, following macOS conventions:
  * **Non-rebuildable → `~/Library/Application Support/Anthology/`** (backed up by Time Machine): `vaults.json` registry, `vaults/<vault-id>/repo.git` (fresh vaults), `vaults/<vault-id>/session.json` (open tabs/splits — small, and annoying to lose), and the temporary record of a rename in progress (see "Renames on disk").
  * **Rebuildable → `~/Library/Caches/Anthology/<vault-id>/`** (excluded from backups; macOS may purge it): SQLite index + `file_versions`, stat cache, LaTeX texture cache. Launch must tolerate this folder being empty: open the restored note immediately from disk and rebuild the index in the background.
  * **Damaged index (2026-12-08):** a lock, missing permissions, too little memory or disk space, or a read or write that SQLite reports as failed is not damage: Anthology reports the error and keeps the index file. Any other unexpected database error, or a stored value that makes no sense, counts as damage, and the index is rebuilt, in the background if the app is already running. At most one automatic rebuild happens per launch; after that the error is shown. An index file that cannot be read is kept, and the user is offered "Rebuild index". SQLite reports some failed reads as damage, so a sound index is occasionally rebuilt (accepted, because it loses no data).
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

> **Status (2026-12-01):** the storage, Git, vault-registry, and filesystem rules above are **frozen for MVP**. Further edge cases go into an issue list, not this spec, unless they cause data loss.
* Missing vaults can also be **removed**, which deletes their Application Support and Caches folders after a confirmation stating that snapshot history cannot be recovered.
* All per-vault state is **rebuildable from the vault files** except snapshot history (`repo.git` / the hidden ref) and the temporary record of a rename in progress.

### M0 decisions (2026-12-01)

* **Snapshot filenames:** tree entry names follow the repo's `core.precomposeUnicode` (NFC when true, on-disk bytes when false), so auto-snapshots and Git commits agree on accented paths. Fresh vaults set `core.precomposeUnicode = true` explicitly in `repo.git/config`.
* **Linked worktrees:** a linked Git worktree cannot be opened as a vault in MVP. There is one canonical ref, `refs/anthology/snapshots`; post-MVP worktree support uses Git's per-worktree ref namespace, never a vault-UUID ref.
* **MiTeX panics:** contained with `catch_unwind` and shown as an inline math error; reported upstream. Builds must use `panic = "unwind"`; a `compile_error!` rejects `panic = "abort"`.
* **Math coverage additions:** `matrix`, `array`, `\boxed`, and `pmatrix`/`bmatrix`/`vmatrix`. Glyphs missing from the math font (e.g. CJK in `\text{}`) are a visible error, never tofu. `\color` stays unsupported.
* **Latency endpoint for M0:** keystroke → frame submitted to the GPU. In M3, try Instruments (Metal System Trace) for true keystroke → present before patching GPUI.
* **Generated files:** `Cargo.lock` stays tracked and is exempt from the no-comments rule (see M1 decisions for `*.proptest-regressions`).
* **Math M0 result:** MiTeX → Typst is the renderer (cold inline render ~0.05 ms; errors carry byte ranges into the TeX). Fidelity gaps found in the M0 spike review are tracked as `anthology-math` issues. `anthology-math` runs MiTeX and Typst on a worker thread with a large stack in addition to pre-parse limits, so no input can abort the app.
* **GPUI M0 result:** GPUI (pinned rev `6803760`, `runtime_shaders`, builds without full Xcode) is the UI stack. Keystroke → on-glass on a 60 Hz built-in display matches a no-display-link AppKit window at ~155 ms key spacing (~29 ms median). At ~35 ms spacing GPUI is ~15 ms slower, because macOS delivers key events vsync-aligned while GPUI's `CADisplayLink` is running. No GPUI patch is carried; the penalty is tracked as an issue and re-measured in M3, including key auto-repeat rates and 120 Hz. IME composition still needs a manual check with a real input source.

### M1 decisions (2026-12-01)

* **Block parser (2026-12-02, #25; #36):** Anthology's own CommonMark block parser finds block structure. It runs one pure step per line over an explicit container stack, with `$$` display math as a fenced leaf block, storing blocks in a flat arena with no nesting depth cap. Incremental reparse resumes from a stored per-line state and stops once the new state matches the old. `pulldown-cmark` and `comrak` are test oracles only. Anthology's own inline scanner finds math spans, links, `@token(...)`, `!prio` and `#tags`. The `anthology-parse` public API does not change.
* **Correctness first:** `reparse` output always equals a full `parse` of the new text. When speed and exactness conflict, the parser is slower, never wrong.
* **Display math `$$`:**
  * **Opener:** `$$` at a block start (after container markers, at most 3 spaces of indent). Text after it on the same line is math content.
  * **Closer:** a `$$` that ends its line, with only spaces after it (`x = 1 $$` closes). A `$$` with text after it does not close.
  * **One line:** `$$…$$` with only spaces after is a display block; with text after, it is inline display math in a paragraph.
  * **Inside math:** blank lines do not end the math, and Markdown is raw (`- `, `+ `, `* `, `1. `, `# `, `> `, `=`, `---`, fences, link definitions, HTML).
  * **After paragraph text:** `$$` interrupts the paragraph and opens a block, like a code fence.
  * **Unclosed** at top level: the math runs to the end of the document and is marked unclosed.
  * **Containers bound math:** lines need the list or quote prefix or indent. A lazy line ends the container, and the math with it, unclosed.
  * **Escapes:** `\$$` never opens or closes.
  * **Dollar runs:** an opener or closer is exactly `$$`, with no `$` on either side. `$$$$` alone is an empty block. Inside open math, `$$$$` is not a closer. `$$$x$$$` is a paragraph, and `$$ x$$$` opens math that this line does not close.
  * **First pair decides:** on an opener line the first exact `$$` pair decides. `$$ a $$ b $$` is a paragraph with inline display math.
  * **After a closed block:** `---` is a thematic break, not a setext underline.
* **Lazy lines and list interruption (2026-12-03):** both clauses of the list-item interrupt exception in CommonMark 0.31.2 (spec.txt:4125-4129: when a list item interrupts a paragraph, it must not start with a blank line, and an ordered list must start at 1) apply only to a paragraph at the line's own container level. They do not apply to a paragraph inside a block quote or list item that the line would only continue lazily from outside ("paragraph continuation text", spec.txt:3689-3691). This follows cmark and commonmark.js, and all reference parsers agree. Examples: `> a\n- \n` is a block quote holding the paragraph `a`, then a list with one empty item; `> a\n10) b` is a block quote holding `a`, then an ordered list starting at 10.
* **Block spans (2026-12-04, #30):** every block span ends at its last line of content, at every depth. Trailing blank lines belong to no block; a line is blank for a block when nothing but its containers' markers and whitespace is on it. Internal blank lines of a loose list stay inside the list and its items. An unclosed fence, `$$` block or HTML block of types 1-5 keeps its blank lines as content up to the end of its container (spec.txt:1962). CommonMark defines no source positions, so the differential tests trim `pulldown-cmark` item and list ends over trailing blank lines at the item's quote depth before comparing (2026-12-05); nothing else in its tree changes. `comrak` ends are compared as-is with a before-start guard.
* **Link labels** may contain inline spans (emphasis, code, math); the inline scanner recognises them inside the label.
* **Syntax vs meaning:** `anthology-parse` reports tokens with their raw argument text and byte ranges. Dates, intervals and repeat rules are validated and interpreted in `anthology-vault`, so an invalid token is a vault-level diagnostic, never a parse failure.
* **Tags:** an inline `#tag` is letters, digits, combining marks, `_`, `-`, `/`, and must contain at least one letter (`#1`, `#2024`, `#-` are not tags). Tag names are NFC-normalized (NFD and NFC `#café` are the same tag); byte ranges still cover the source. Frontmatter scalar `tags:` split on commas and whitespace (`tags: a, b` and `tags: a b` → `a`, `b`); list forms give one tag per item.
* **Reference-style links** (`[text][ref]`) are not recognised in MVP; only inline links count for backlinks and rename rewrite.
* **Link targets (2026-12-07):**
  * The first `#` starts the fragment. The path before it is percent-decoded, so `My%20Note.md` reaches `My Note.md`; an invalid escape stays literal. `%2F` is never a folder separator, so a target containing it never resolves and is never edited. HTML entities are not decoded (#54).
  * If several files match after folding, the exact spelling wins, then the smallest path, never discovery order. Only visible files count, in the index as in rename rewrite: hidden and gitignored files are never matched. Known limit: a link to an ignored `straße.md` reaches a visible `strasse.md` in the same folder. The limits here and under "Rename rewrite" that name this pair cannot occur on APFS: a case-insensitive volume treats the two names as one file, and on a case-sensitive one they do not match each other.
  * URLs, targets starting with `www.` (in any letter case), `#heading`, empty and absolute targets, and targets ending in `/` never resolve to a file and are never edited. A link such as `<Projects/>` is therefore not updated when that folder or the link's own note moves (#57).
  * **Canonical form:** in angle brackets, with the shortest relative path and the on-disk spelling. A path that starts with `www.` is written with `./` in front, as in `<./www.site.md>`, so it is not read as a web address. Control characters, `#`, `$`, `%`, `:`, `<`, `>`, `\` and backtick are percent-encoded; spaces and accents stay literal. Bytes that are not valid UTF-8, as in a dead link to `caf%E9.pdf`, stay percent-encoded, so such a link never keeps its note from being updated.
* **Rename rewrite (2026-12-07):**
  * Every link that resolved before a rename still reaches the same file, unless its note is skipped (below). All visible files in the vault count, attachments included; backlinks cover notes only.
  * A canonical link stays canonical, even if its old path would still work. Any other link is edited only when it no longer reaches its file, and becomes canonical.
  * A dangling link in a moved note keeps naming the same location, and that location moves with its folder if the folder is renamed. This includes links that point outside the vault. A dangling link in a note that did not move is left alone.
  * **Reverse rename** of a single file or folder restores a note byte for byte when its links are canonical and no dangling link already points at the destination. Otherwise, and for several renames at once, every link that resolved still reaches the same file.
  * The rewritten text is reparsed before saving. If its links are not the expected ones, the note is left unedited and reported. A permanent property test compares the whole parse, not only the links, so later syntax cannot weaken this check unnoticed.
  * Only notes whose content still matches the index are rewritten. Notes changed by another app in the meantime are skipped and reported. Only notes that are visible both before and after the rename are rewritten or reported. Gitignored notes and notes moved into or out of an ignored or hidden folder are neither. Known limit: if a note is moved into an ignored folder, then becomes visible in another place or through a changed `.gitignore`, and is then moved back, a link in it can end up reaching nothing without a report.
  * Online-only notes are never downloaded for a rename. One that needs an edit, judged by the content Anthology last read, is skipped and reported. This can include a note whose links all still work, when the edit would only have made a link canonical again. Links that Anthology has not read, because it never read the note or the cloud copy has changed since, are not considered, so they can break or reach a different file without a report. The online-only banner says so.
  * **Undo** of a rename moves the files back and inverts only the edits Anthology made. All other text is left alone, including notes the rename skipped and notes edited or created since. Only the most recent rename can be undone, counting renames made outside Anthology. Undoing it makes the one before it available again.
  * Undo reports every indexed note in which a working link breaks or reaches a different file, judged by the files that are visible after Undo. A file can become visible or ignored by moving back. A dangling link that reaches a file after Undo is not reported. A note that is visible before Undo is reported even if Undo makes it ignored. Known limits:
    * If the rename made a link reach a different file, or made a dangling link work, and the user then replaced it with their own link with the same target, Undo can break or redirect the new link without a report.
    * A note can be reported although its links are back where they started, if at the rename it was not indexed or Anthology had not read its current content, and it is indexed with that content by the time of Undo.
    * If a note was edited while it was ignored and Undo makes it visible again, links that break in it are not reported.
    * If the rename made a dangling link to `strasse.md` reach `straße.md`, and the user then created their own `strasse.md`, Undo can break that link without a report.
  * If moving back would land on another file, the whole Undo is refused and nothing changes. It can also be refused when nothing would be overwritten, if an ignored file's name and another's are the same after case folding, such as `strasse.md` and `straße.md`. If the renamed file was deleted in the meantime, the link texts in other notes are still restored.
* **Renames on disk (2026-12-08):**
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
* **Write-back (2026-12-07):**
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
* **Index updates (2026-12-07):**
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
  * Only `.gitignore` files inside the vault apply, not global excludes or `.git/info/exclude`. Those inside folders that are already ignored are not read. An online-only `.gitignore` keeps its last-known rules. If Anthology never read it, it has no rules until it is downloaded, so the notes it would ignore are shown.
  * A write by Anthology that is not an Agenda write-back, such as an autosave, drops the pending Agenda actions on that file from the display. Their queued writes still run, so a row may briefly show its old state (accepted for v1).
* **Formal verification of the parser:** the block/gap partition, the incremental reparse splice and per-line state convergence (`reparse == parse`) are proved in Lean, tied to the Rust code by a differential test. Conformance to CommonMark is tested against `pulldown-cmark`, `comrak` and the CommonMark spec examples, not proved.
* **File watcher (2026-12-02):** FSEvents only says which paths were touched. Its records are unpaired, their order is unreliable, and their flags accumulate. The watcher keeps its own table of every entry's `(inode, kind, size, mtime, ctime, online-only)`, read with `lstat` and never following symlinks. Online-only is `st_flags & SF_DATALESS`. On each batch it compares the table with the disk per inode: a same inode at a new path is Renamed, only new is Created, only old is Removed, the same path with new metadata is Changed. A file that is evicted or downloaded with no other change is Changed too. A path whose old inode still exists is a new hard link, not a rename. Safe saves net out to Changed. A folder rename expands to every entry inside. An overflow (`MustScanSubDirs`, dropped events) rescans that subtree with the same comparison. A renamed vault root makes the stream blind, so the watcher reports RootLost and stops. The caller re-resolves the vault's bookmark and starts a new watcher on the new path with the old watcher's table, and its first batch is a full rescan against that table. On volumes without `/.vol` lookups (exFAT), a rename split across batches becomes Removed plus Created. The watcher reports every path except `.git/**`, all regular files included, tagged by kind and hidden flag; the index drops symlinks and hidden paths, and the snapshot dirty set takes everything. Anthology's own writes update the table with the post-rename metadata before the write lock is released, so they never come back as events. Uses `notify` with no `unsafe` in Anthology.
* **Model-first core logic (2026-12-02):** for pure core logic, the Lean model and theorem statements come first and are reviewed before the Rust is written. The Rust is differential-tested against the model from the start, and the proofs are completed before merge. Glue, I/O and UI are tested, not proved. The workflow is in `CLAUDE.md`.
* **Repeat units:** `d`, `w`, `m`, `y` with a positive integer count (`@every(2w)`, `@after(1m)`). Month and year steps clamp to the last day of the target month (Jan 31 + 1m = Feb 28/29). Each advance starts from the current date on disk, so a 31st drifts after a short month; no anchor is stored.
* **Advancing a repeat:** the completion date is always today (passed in, never read from the clock). `@every` steps from `sched` (else `due`); `@after` steps from the completion date. At least one step is always taken, then steps continue one at a time (each month/year step clamps from the previous result, so Jan 31 → Feb 28 → Mar 28) until the date that drives placement is ≥ today. When both dates exist, the new `due` is the new `sched` plus `max(0, old due − old sched)` days, so `new due ≥ new sched ≥ today`: completing a repeating task never lands it in Overdue, and a deferred task whose `sched` passed its `due` is healed. A repeating task with only `due` advances `due`. A repeating task with neither date is advanced from the completion date and written as `sched`.
* **Upcoming:** all open tasks placed after today whose `due`, if any, is also after today, grouped by date, with no horizon. A task with only `due` is placed by it.
* **Agenda sections are a partition:** every open task is in exactly one of Overdue, Today, Upcoming or Inbox; done and cancelled tasks are in none. Overdue wins over placement (a task past `due` is Overdue even if `sched` is in the future).
* **Agenda ordering:** priority ranks `!high` > `!med` > none > `!low`. The final tie-breaker is always `(file path, byte_offset)`, never discovery or insertion order. Paths are vault-relative and compared by their folded key (case and Unicode normalisation, as for vault overlap), then by raw bytes.
  * Overdue: `due` earliest first, then priority.
  * Today: priority first, then oldest placement date first.
  * Upcoming: date ascending, then priority.
  * Inbox: priority.
* **Agenda index (2026-12-03):** the Agenda is served from memory, never by querying SQLite. SQLite stays the durable copy and the source for query blocks and search.
  * Every open task is held in exactly one section set, already in display order:
    * Overdue, keyed by `(due, priority rank, path, byte_offset)`.
    * Today, one set per priority rank, each keyed by `(placement date, path, byte_offset)`, read in rank order.
    * Upcoming, keyed by `(placement date, priority rank, path, byte_offset)`.
    * Inbox, keyed by `(priority rank, path, byte_offset)`.
    * Each section keeps a running count of its flagged tasks for its `⚠ N`. A task is flagged when it has an invalid token or a `RepeatPastMax` flag.
  * Placement date is `sched` if set, else `due`, so a task with only `due` is placed by it.
  * Opening the Agenda reads only the visible rows: no filtering or sorting on open.
  * When the date changes, in either direction, only tasks that cross a boundary move. These are the tasks whose `due` or placement date lies between the old and new today. They are found by range reads: on an auxiliary index of open tasks by `due`, and on the placement keys of Today and Upcoming. Each is re-placed by the section rule.
    * Forward (midnight, or a jump of several days after sleep): Today or Upcoming to Overdue, and Upcoming to Today.
    * Backward (travel west, clock correction): Overdue back to Today or Upcoming, and Today back to Upcoming.
    * No rescan. The Lean theorem covers any `today → new today`, and a forward-only wrong model must fail it.
  * A changed file is reparsed and its old and new task lists are compared. Only the differences update the section sets, then SQLite in one background transaction, then the visible rows.
  * The section sets and their updates are core logic. The Lean model is the pure `agenda(tasks, today)` function, with theorems that the sets after any sequence of file updates and date changes equal `agenda` of the current tasks and today.
  * **Optimistic write-back:** a check-off, defer, cancel or token removal updates its row at once. The `RepeatPastMax` check runs first, synchronously, so an overflow is refused before anything moves. It refuses exactly when the actual advance of `sched` or `due` would pass 9999-12-31.
    * Defer (⇧D) sets `sched` to one day after the later of `sched` and today; a task without `sched` counts as scheduled today. A defer past 9999-12-31 is refused the same way. The file write and `line_hash` check run in the background. If they fail, the row reverts, and the error toast replaces the "Done · Undo" toast, so Undo is never offered for a write that didn't happen.
    * The file is the truth. When a write fails, the Agenda shows what the file now says, including any external edit that arrived meanwhile, not the row as it was before the action. When a write succeeds, the file is reparsed and applied as a file update, so later tasks' byte offsets stay correct.
    * The Lean theorems cover these cases: a failed write with a date change or a file update in between, and a successful write that shifts later offsets.
    * Pending writes are kept as actions and the row shows the file's row with its pending actions replayed in order, each with the date it was taken on. An action refused on replay stays pending and shows nothing.
    * When a write succeeds, only its own action is dropped. The other pending actions on that file are moved by the known edit of that write: an offset before the edit stays, one inside the edited span is dropped, a later one shifts by the change in length, and an action whose row is no longer in the reparsed file is dropped. A success whose action was already dropped still applies the reparse.
    * When a write fails, its action and every action stacked after it on the same row are dropped. An external change to the file drops every pending action on that file.
    * Writes to one file are sent and resolved one at a time, in the order they were issued.
  * **Readiness:** the Agenda shows "Indexing…" until the SQLite load and the startup pass over files changed since last run (from the watcher's saved metadata) have both finished.
  * **Budgets** (criterion, CI, gen-vault 10k notes / 50k tasks): open the Agenda < 1 ms, file save to updated row < 16 ms, SQLite load at launch < 100 ms. The benchmark vault includes thousands of rolled-forward tasks in Today.
* **Dates library:** `jiff` civil dates.
* **One byte-offset space:** every `byte_offset` in Anthology (buffer, parser, index, SQLite `tasks`) is relative to the text after a leading UTF-8 BOM, via one shared BOM-strip helper. Disk reads and write-back add `bom_len` (0 or 3) only at the file boundary. `disk_hash` hashes the raw on-disk bytes, BOM included, so adding or removing a BOM externally is a detected change.
* **Leading U+FEFF:** a buffer without a BOM may never have text starting with U+FEFF; an edit that would leave it so is rejected with no side effects (checked per transaction, not per sub-edit). The editor's paste handler strips a leading U+FEFF so pasting never fails.
* **Generated files** (`Cargo.lock`, `*.proptest-regressions`) are exempt from the no-comments rule. Proptest regression persistence stays on, except for tests with a fixed seed, because the same seed repeats the failure.
* **Offline tests:** tests never touch the network. Any CI runs `cargo fetch` before `cargo test`.
* **Natural-language dates** (case-insensitive; full names like `monday`, `december` accepted):
  * `today`, `tomorrow`, ISO `YYYY-MM-DD`.
  * A weekday (`tue`) is the first such day after today (1–7 days ahead). `next tue` means the same.
  * `dec 5` is the next Dec 5 on or after today.
  * Day of month is 1–2 digits (`dec 5`, `dec 05`); `00` and 3+ digits are errors. `sept` is accepted alongside `sep`. These looser forms exist only in the popover parser; on-disk tokens stay strict ISO.
  * `+3d` / `+2w` / `+1m` / `+1y` count from today, with the month-end clamp above.
  * `every mon` writes `@every(1w)` and schedules the next Monday; `every 2w` writes `@every(2w)` and keeps an existing `sched`, else schedules today; `after 1w` writes `@after(1w)`.

---

## Vim Mode Specification (2026-12-09)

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

### Core editing mechanics

* **Standard motions, counts, operators:** Full core Vim set — counts (`[count]motion`, `[count]operator[count]motion`), operators (`d`, `c`, `y`, `>`, `<`, `=`, `gu`, `gU`, `g~`), line/char shorthands (`~` toggles the case of the character under the cursor and moves right, as stock Vim with `notildeop`, `dd`/`cc`/`yy`, `D`/`C`, classic Vim `Y` as `yy` — remappable to `y$` in config — `x`/`X`, `s`/`S`, `J`/`gJ`, `p`/`P`, `o`/`O`, `i`/`I`/`a`/`A`), scroll motions (`Ctrl-D`/`Ctrl-U`/`Ctrl-F`/`Ctrl-B`, `zz`/`zt`/`zb`), and `%` bracket matching.
* **Mode-specific control chords:** In **Normal** mode, `Ctrl-R` performs redo; in **Normal/Visual** mode, `Ctrl-W` starts window/panel navigation. In **Insert** mode, standard Vim bindings are preserved: `Ctrl-W` deletes the previous word, and `Ctrl-R <reg>` inserts register contents (e.g., `Ctrl-R "` or `Ctrl-R +`).
* **Registers & system clipboard:** Separate unnamed register (`""`) and macOS system clipboard (`"+` / `"*`) by default, matching stock Vim/Neovim so `d`/`x`/`c` do not clobber the system clipboard. Black-hole register (`"_`) supported. Standard `⌘C`/`⌘V`/`⌘X` always use the system clipboard. A config option (`clipboard = "unnamedplus"`) syncs `""` with the system clipboard.
* **In-buffer search (`/`, `?`, `n`, `N`, `*`, `#`):** Standard Rust regex syntax with **`ignorecase = true` and `smartcase = true`** by default (case-insensitive unless the pattern contains an uppercase letter), incremental highlight while typing, and `wrapscan` on. `*` and `#` automatically escape regex metacharacters and match whole words. `:noh` is the canonical command to clear persistent search highlights; clearing highlights on `Esc` in Normal mode is opt-in via `clear_search_on_esc` (default `false`).
* **Undo (`u` / `Ctrl-R`) & semantic dot-repeat (`.`):**
  * Each Insert session (enter Insert → type → `Esc`) commits as one undo transaction, matching `anthology-text` undo groups and `⌘Z`/`⇧⌘Z`.
  * `.` performs **semantic repeat** on **committed mutations only** (never non-mutating operations such as `y` yank, `/` search, cursor motions, or pane/tab navigation): it repeats committed buffer edits (operators, changes, Insert sessions including expanded math snippets) AND committed Anthology Normal-mode mutations (task toggle, cancel, defer, priority cycle).
  * Interactive pickers (`[[` link picker, `@` date popover, `gl`/`⌘K`) commit as single undo steps; if triggered inside an Insert session, `.` replays the resulting inserted text rather than re-opening the picker UI.
* **Jump list (`Ctrl-O` / `Ctrl-I`):** Tracks jumps both within a note and **across notes** (`gf`, `gF`, `Ctrl-W f`, `gg`, `G`, `/`, `?`, Agenda jump, Backlinks jump, Fuzzy Finder), so following a chain of links and jumping back with `Ctrl-O` works seamlessly.
* **Minimal `:` Ex-commands:** `:w` (save immediately, through the same disk-hash guard as autosave), `:q` (flush any pending < 300 ms autosave and close the current tab, and the pane when it was its last tab; refuses if an unresolved conflict banner is active), `:wq` (save and close), `:q!` (close the current tab, and the pane when it was its last tab, immediately without prompting, discarding every buffer edit not yet written to disk — normally under 300 ms of edits, or everything since the last successful write while autosave is paused (such as under a conflict banner) or failing — and dismissing an active conflict or read-only state; never reverts data already written to disk), `:e <path>`, `:sp` / `:vsp` (splits), `:s/pat/rep/[g][i][c]` and `:%s/...` (with Visual range `:'<,'>s/...`), `:noh`, `:set [no]number|[no]relativenumber|[no]smartcase|[no]ignorecase`, and Anthology commands (`:Agenda`, `:Backlinks`, `:Versions`, `:Source`, `:ImportVimConfig`).
* **Escape, IME, and macOS chords:**
  * All macOS `⌘` shortcuts (DESIGN.md §9, plus `⌘C`/`⌘V`/`⌘X`/`⌘Z`/`⇧⌘Z`/`⌘A`/`⌘W`/`⌘Q`) work in every Vim mode and are never shadowed.
  * `Ctrl-[` and `Ctrl-C` act as `Esc` aliases.
  * Strict `Esc` priority stack: (1) cancel active IME composition (staying in Insert/Search/Command-line) → (2) close open inline popover (`[[` or `@`, keeping typed literal text and staying in Insert) → (3) cancel a pending count, operator (Operator-pending) or key prefix and close the which-key strip, staying in the mode the keys were typed in → (4) exit Insert / Visual / Replace / Search / Command-line to Normal → (5) if `clear_search_on_esc = true`, clear active search highlights in Normal mode → (6) last, while previewing a previous version, leave the preview (**Back to current**, DESIGN.md §6), only when no earlier level applied.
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
  * **Tasks (`<Space>t`):** `<Space>tt` toggle done (advances repeating tasks in place matching Agenda; converts a plain list item to `- [ ]`), `<Space>tc` cancel (`[-]`), `<Space>td` defer +1d (`@sched`), `<Space>tD` open `@` date popover, `<Space>tp` cycle priority (`none` → `!high` → `!med` → `!low` → `none`), `<Space>tf` fix invalid token on line. All `<Space>t` mutations support Visual line selections as a single undoable transaction.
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

> **Status (2026-12-09):** the Vim mode specification above is **frozen for implementation**. Prioritize implementation and regression testing (especially golden keystroke-sequence tests across Vim motions, Live Preview, math, tasks, link pickers, semantic dot-repeat, and undo/redo) over further spec expansion.
