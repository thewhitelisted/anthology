# Anthology — MVP Build Plan

Scope is the **MVP slice** in `SPEC.md` → Decisions Log. Order is chosen to kill the two biggest risks (GPUI editor canvas, native math) first, then build the headless core that everything else sits on, then layer UI.

Sizes are relative: **S** ≈ days, **M** ≈ 1–2 weeks, **L** ≈ 3+ weeks (solo).

---

## Workspace layout

```
anthology/
  Cargo.toml                 # workspace; pins GPUI git rev
  crates/
    anthology-text/          # rope buffer, edit transactions, undo/redo, line endings, UTF-8 guard
    anthology-parse/         # block AST + inline scanner: math spans, links, @tokens, !prio, #tags, frontmatter
    anthology-vault/         # "vault-core": registry, FSEvents watcher, SQLite index (+FTS5), links/backlinks,
                             #   rename rewrite, tasks, agenda computation, NL dates, write-back, autosave guard
    anthology-git/           # snapshots (gix), stat cache, dirty set, refs/anthology/snapshots, file_versions, restore
    anthology-math/          # MiTeX → Typst math layout → vector paths; hash-keyed cache
    anthology-layout/        # inline runs, visual lines, hit-testing, byte↔visual mapping (shaper behind a trait)
    anthology-vim/           # headless Vim state machine, motions, text objects, dot-repeat, registers, TOML/vimrc config (zero GPUI dep)
    anthology-app/           # GPUI: editor element, panes, Agenda, finder, panels, CommandRegistry + keymap
    anthology-cli/           # dev tool: index / agenda / links / snapshot dumps against a vault path
  tools/
    gen-vault/               # synthetic vault generator (10k notes, 50k tasks, links, math, frontmatter)
  tests/fixtures/            # golden vaults and edge-case .md files
```

**Dependency rule:** only `anthology-app` depends on GPUI. `anthology-layout` takes a `Shaper` trait so it is testable with a fake monospace shaper. `anthology-vault` and `anthology-git` have no UI deps (keeps v2 MCP/CLI a thin wrapper).

**Key crates:** `ropey`, `gpui` (pinned rev), `gix`, `rusqlite` (bundled, FTS5), `notify` (FSEvents backend) or `fsevent-sys` directly, `mitex` + `typst` math, `nucleo` (fuzzy), `proptest`, `criterion`.

---

## M0 — Risk spikes (M)

Throwaway code in `spikes/`; nothing here ships as-is.

| Spike | Prove | Exit criteria |
| --- | --- | --- |
| **GPUI editor canvas** | Custom element drawing shaped text runs + one fixed-size inline box on the same line; caret moves across it; IME composition (Japanese/Chinese input) works; selection highlight spans the box. | Typing latency measured < 8 ms keystroke→present on Apple Silicon; IME commit/marked text correct; pinned GPUI rev chosen. |
| **Native math** | MiTeX → Typst math layout → paths drawn in GPUI for the full coverage list (`\mathbb`, `\mathcal`, `\mathrm`, `\text`, `\operatorname`, `aligned`, `cases`, `pmatrix`/`bmatrix`, `\frac`/`\sqrt`/`\sum`/`\int`). | All render correctly; cold render < 2 ms per typical inline formula; error spans reported with byte ranges. If coverage fails → decide MicroTeX fallback here, not later. |
| **gix snapshot** | Build a tree in memory from a dir (honoring `.gitignore`), commit to `refs/anthology/snapshots` with CAS, in both a bare external repo (work tree = vault) and an existing `.git`. | `.git/index` and `HEAD` untouched (verified by hash before/after); 10k-file incremental snapshot of 5 dirty files < 20 ms. |

**Go/no-go:** if GPUI fails latency or IME, switch to wgpu + parley + winit before M2 (M1 is unaffected).

---

## M1 — Headless core (L)

`anthology-text`, `anthology-parse`, `anthology-vault`, `anthology-cli`, `gen-vault`.

**Order of the remaining M1 work (Track A):**
1. Merge #89 (nightly long run).
2. #90 watcher change (stage 2 Rust + stage 3 Lean proofs).
3. Renames on disk (links slice C).
4. Index Rust + proofs (`m1/index-model`), then write-back (`m1/writeback-model`).
5. Parser remaining bugs (slow lists, empty CRLF lines, #27, #33).
6. `anthology-cli` and the `criterion` M1 exit benchmarks.
*(Deferred to M6 hardening: #91 test-helper follow-ups, unwritten rules, delete code, non-blocking speed passes.)*

* **Text:** rope + transactions (each edit = one undoable unit), undo groups, external-reload-as-transaction, LF/CRLF preservation, non-UTF-8 detection.
* **Parse:** block structure (headings, lists, code fences, display math, frontmatter) + inline scanner. Every node carries a byte range. Incremental: re-parse only the affected block(s) on edit.
* **Index:** SQLite in `~/Library/Caches/Anthology/<vault-id>/`: `files`, `links`, `tags`, `tasks`, FTS5. Full rebuild + incremental update from watcher events. Watcher overflow → reconciliation scan.
* **Links:** resolve `[x](<rel path>)`; backlinks query; rename/move rewrites links **into** and **out of** the moved file; external renames detected by the watcher comparing inodes (FSEvents doesn't pair renames; see SPEC "File watcher").
* **Tasks:** parse states/tokens/priority/tags (+ inherited frontmatter tags); `@every` / `@after` advance with catch-up to first date ≥ today.
* **Agenda computation:** Overdue / Today (incl. "Scheduled Nd ago" roll-forward) / Upcoming / Inbox. The spec is a pure function of `(tasks, today)`; the app serves it from in-memory section sets updated by deltas (SPEC "Agenda index").
* **NL dates:** small hand-written grammar: `today`, `tomorrow`, `mon…sun`, `next tue`, `+3d`/`+2w`, `dec 5`, ISO; `every mon`, `every 2w`, `after 1w`. Output canonical tokens.
* **Write-back:** locate by stored offset if the file is unchanged since it was indexed, else by a task line that is unique before and now → abort (SPEC "Write-back"). Disk-hash guard on every write.
* **Vault registry:** UUID per vault, `vaults.json`, security-scoped bookmarks, Missing vaults, Locate folder (with overlap check).
* **CLI:** `anthology index`, `anthology agenda`, `anthology backlinks <file>`, `anthology mv <a> <b>`, `anthology done <task>`.

**Tests:**
* Golden-file parser tests for every syntax in SPEC (incl. nasty cases: `$` in code, `$5 and $6`, escaped `\$`, tokens inside math, links with `>` in path).
* `proptest`: parse never panics; byte ranges cover input exactly; write-back changes **only** the target line; rename rewrite then reverse rename restores the bytes or the link targets as defined in SPEC "Rename rewrite".
* Agenda table tests with fixed `today` (incl. DST and month/year rollovers for repeats).

**Exit:** on a `gen-vault` 10k-note / 50k-task vault: cold full index < 10 s (background), incremental update of one file < 5 ms, Agenda open < 1 ms and file save to updated Agenda row < 16 ms (SPEC "Agenda index"), rename touching 200 inbound links < 100 ms. Benchmarks in CI via `criterion`. Already met: the watcher reports the eviction and download of a real iCloud file (#55, checked 2026-12-08).

---

## M2 — Plain editor shell (M)

`anthology-app` on `anthology-text` + `anthology-vault`, **raw Markdown, no live preview yet.**

* Window, tabs, splits; session restore from `session.json`; launch → editable note < 300 ms with empty Caches.
* Caret, selection, mouse, standard macOS keybindings, undo/redo, IME.
* `CommandRegistry` + declarative keymap table from day one (every action is a named command).
* `anthology-vim` core (model-first Lean, scope as in Track B under "Execution Strategy", + Rust): Normal/Insert/Visual (char/line/block)/Operator-pending/Replace/Search/`:` command-line, core motions/operators/counts, separate `""` vs `"+` registers (`unnamedplus` option), jump list (`Ctrl-O`/`Ctrl-I`), semantic dot-repeat, declarative `[vim]` TOML config (toggleable, OFF by default), cursor shapes, status bar mode/command bar, and which-key hint strip.
* Autosave (~300 ms idle) with disk-hash guard; conflict banner with inline diff; silent reload of clean buffers as an undoable transaction; non-UTF-8 read-only banner.
* Fuzzy file finder (< 10 ms), full-text search panel (FTS5), command palette.

**Exit:** usable as a plain Markdown editor for a week of dogfooding; zero data-loss bugs in a scripted "external editor fights autosave" test.

---

## M3 — Live preview + math (L) — hardest milestone

`anthology-layout`, `anthology-math`, editor element rewrite.

* Visual lines = sequences of inline runs (shaped text | hidden span | inline box), each mapped to byte ranges.
* Syntax hiding on inactive lines; reveal on cursor entering line (block constructs) or span (inline).
* Headings, emphasis, inline code, code fences, links, frontmatter (collapsed), lists/checkboxes.
* Inline `$…$` and display `$$…$$` math as boxes from `anthology-math`; texture/path cache keyed by TeX hash; error styling only after cursor exits.
* Caret motion, selection, and click hit-testing across hidden spans and boxes; vertical motion preserves goal-x across variable-height lines.
* Scrolling with variable line heights: height cache per block, invalidated by edits/resizes.
* Math snippets inside math delimiters (`mk`, `dm`, `sr`, `//` → `\frac{}{}`), driven by a static table.
* Vim + Live Preview integration: Unicode-safe buffer-authoritative reveal-on-enter (incl. block cursor on span delimiters and Visual selection reveal), `j`/`k` logical vs `gj`/`gk` visual lines via layout trait, `i$`/`a$`/`ic`/`ac`/`ih`/`ah`/`i*`/`a*`/`i_`/`a_` (preserving `it`/`at`) text objects, `]]`/`[[`/`]$`/`[$`/`]d`/`[d` jumps, and dot-repeat across expanded math snippets.

**Tests:** `anthology-layout` unit tests with the fake shaper for every caret/selection transition across hidden spans and boxes. Screenshot-diff tests for a fixture note.

**Exit:** a math-heavy fixture note edits with no caret jumps, keystroke latency still < 8 ms, scroll at 120 Hz.

---

## M4 — Links & tasks UI (M)

* `Cmd-K` on selection: fuzzy pick or create note (naming rules: sanitize, collisions ` 2`, fallback folder); cursor lands past the closing delimiter.
* Backlinks panel (live).
* Rename/move in app (and external) → link rewrite with a toast summarizing "Updated N links in M files".
* Task pills on inactive task lines; click pill → edit; `@` popover with NL date input writing canonical tokens.
* Agenda view (one keybind): Overdue, Today (with "Scheduled Nd ago"), Upcoming, Inbox; check off / defer / complete-repeating via write-back; inline tags only as badges.
* Vim domain bindings & app-wide navigation: `gf`/`gF`/`Ctrl-W f`/`Ctrl-W gf`/`gx`/`gl`, `il`/`al`, `]k`/`[k`/`]-`/`[-`, `<Space>t` task namespace (incl. Visual line selections and semantic dot-repeat), `<Space>l`/`<Space>m`/workspace leader binds, `Ctrl-W` across splits & side panels (Normal/Visual only; Insert `Ctrl-W`/`Ctrl-R` preserved), Agenda/Tree/Backlinks/Versions/popover Vim keys, two-step `Esc` on `[[`/`@`, and one-shot `.vimrc`/`.ideavimrc` importer.

**Exit:** a full day's task workflow done entirely from Agenda with source files verified correct afterward.

---

## M5 — Snapshots & Previous versions (M)

Queued until one of the three active tracks frees up (see "Execution Strategy"); no UI deps until the panel.

* `anthology-git`: repo discovery (existing `.git` vs external `repo.git`), stat cache with racy-clean rule, dirty set from watcher, 10 MB cap + notice, CAS ref update, triggers (idle 30–60 s, blur, tab switch, quit), identity fallback.
* `file_versions` table populated per snapshot; background rebuild from the ref.
* Previous versions panel: Auto-snapshots + Git commits (last 50, lazy), `+N/−M` vs previous version, read-only preview, Restore (pre-snapshot + buffer transaction).

**Exit:** kill-9 during edits loses ≤ 300 ms of typing and zero snapshots corrupt; an existing repo's `HEAD`, index, and `git status` are byte-identical before/after a day of use.

---

## M6 — MVP hardening (M)

* Perf pass against every SPEC target on the 10k vault; Instruments traces for launch and typing.
* Fuzz parser + write-back (`cargo fuzz`), 24 h run clean.
* Crash/restart matrix: watcher overflow, vault moved while open, Caches purged, DB schema bump, disk full.
* Signed + notarized `.app`; crash reporting to local log only.
* Two weeks of daily dogfooding on a real vault.
* Work deferred here from M1: the #91 test-helper follow-ups, the remaining #89 long-run follow-ups, finding unwritten rules (prove them or find counterexamples), deleting code, and non-blocking speed passes; none may remove a test, check or proof.

**MVP done** when every M-exit holds and nothing in the dogfood log is a data-loss or corruption bug.

**Release rule:** no release while a known bug is open that the owner hasn't accepted, and only after a clean long random run (`.github/workflows/nightly.yml`) on the exact commit being released.

---

## After MVP (rest of v1, in order)

1. Query blocks (DSL grammar → parameterized SQL; live invalidation).
2. Inline images.
3. Timeline scrubber, side-by-side diffs, section restore.
4. Remote sync + visual conflict resolver.
5. v1.1: heading folding; Vim extensions (macros `q`/`@`, named registers `"a`–`"z`, marks `m`/`'`, rich Ex commands).

## Execution Strategy (2026-12-09)

Operate with **three parallel tracks** (no fourth active track until one frees up) and optimize for **working, integrated product increments** rather than PR count or LOC.

### Track allocation

* **Track A (M1 Core → Native App Shell):** Finish M1's critical functional core (#89 merge, #90 watcher, links slice C, index + write-back), then the rest of M1's exit work (parser bugs, `anthology-cli`, `criterion` M1 exit benchmarks), then transition to `anthology-app` (M2 shell + GPUI wiring).
* **Track B (`anthology-vim`):** Begin immediately on `anthology-text` + `anthology-parse`. Tightly scoped Lean proofs (modal state machine + `Esc` stack, UTF-8/grapheme-safe ranges, text-object span invariants, semantic dot-repeat/undo soundness), Rust implementation, declarative TOML/vimrc config, and comprehensive golden keystroke-sequence tests.
* **Track C (`anthology-layout` → Early GPUI Prototype):** Begin immediately on `anthology-text` + `anthology-parse` + `anthology-math` (inline runs, visual lines, reveal-on-enter, hit-testing), then partner with Track A to stand up the early native GPUI prototype.

### Prerequisite: upfront interface contracts

Before independent implementation diverges across tracks, lock down explicit interface contracts for:
1. **Text positions & UTF-8/grapheme safety** (BOM-stripped byte-offset space in `anthology-text`, valid char/grapheme boundaries).
2. **Selections** (collapsed caret, anchor/head ranges, Vim charwise/linewise/blockwise selections).
3. **Transactions & undo groups** (`anthology-text::TextBuffer`, `Edit`, `Group`, `AppliedEdit`, atomic picker/task commits).
4. **Syntax spans & incremental reparse** (`anthology-parse::Document`, `Block`, `Inline`, `Span`, `Reparsed`).
5. **Layout query trait** (`LayoutQuery`, defined in `anthology-vim` and implemented by a thin adapter in `anthology-app` over `anthology-layout`, which never depend on each other: visual lines for `gj`/`gk`, soft wraps, goal-x, viewport scroll, reveal state).
6. **`CommandRegistry` & key dispatch** (`anthology-vim` ↔ `anthology-app`: named commands, mode-scoped bindings, pending prefix / which-key queries).

The contracts below are fixed (Gate 0). Each names the code that holds it; that code and its tests are the executable form, and a track that needs a change asks the owner first. Choices still open for the owner are marked **Owner choice**.

#### C1. Text positions and grapheme safety (`anthology-text`)

* **Offset space.** Every position is a byte offset into the text a `TextBuffer` holds after its byte-order mark is stripped. Offset 0 is the first byte after the mark; `len_bytes()` is one past the last byte. The mark itself is never addressable; add `bom_len()` to get a file offset.
* **Grapheme clusters** are the extended grapheme clusters of UAX #29 in Unicode 18.0.0, computed by `unicode-segmentation` pinned to exactly 1.14.0 (`UNICODE_VERSION` re-exports its version). Other crates reach them only through `Content::is_grapheme_boundary`, `next_grapheme_boundary`, `prev_grapheme_boundary`, `grapheme_after`, `grapheme_column` and `offset_at_grapheme_column`; check-layering refuses any other crate that depends on `unicode-segmentation` directly.
* Every grapheme boundary is a char boundary. 0 and `len_bytes()` always are boundaries. The offset between the CR and LF of a CRLF never is (CRLF is one cluster). A line break always ends a cluster, so every line start is a boundary.
* `next_grapheme_boundary(o)` is the smallest boundary greater than `o` (`None` at the end); `prev_grapheme_boundary(o)` is the largest boundary less than `o` (`None` at 0). Both accept any char boundary up to `len_bytes()`, so they also snap an offset that sits inside a cluster; anything else is `OffsetOutOfBounds` or `NotCharBoundary`. For a boundary `b`, `prev(next(b)) = b` and `next(prev(b)) = b`.
* **What must be a grapheme boundary:** every stored cursor, selection end, jump target and visual-line edge. `Edit` ranges only need char boundaries (an explicit range may delete one combining mark), but every range made from a `Selection` is grapheme aligned.
* **Lines** end at LF only; a CR not followed by LF is ordinary text. `line_content_range` excludes the LF or CRLF.
* **Column** = `grapheme_column(o)`: the number of clusters between the start of `o`'s line and `o`. `offset_at_grapheme_column(line, c)` is the offset `c` clusters into the line, clamped to the end of the line's content.
* Evidence: `crates/anthology-text/tests/data/GraphemeBreakTest-18.0.0.txt` (Unicode's own file) is checked line by line at every offset, also across rope chunk edges; a test ties `UNICODE_VERSION` to the file's version, so upgrading the crate fails until the file is replaced.

#### C2. Selections (`anthology_text::Selection`)

* `Selection { anchor, head, kind }`. `anchor` is where the selection started, `head` is where the cursor is. Both must be grapheme boundaries in `0..=len_bytes()`; `Selection::ranges(&content)` refuses anything else (`NotGraphemeBoundary`, `NotCharBoundary`, `OffsetOutOfBounds`).
* `ranges` gives the byte ranges an operator edits. With `low = min(anchor, head)` and `high = max(anchor, head)`:
  * `Exclusive` (standard macOS editing, Insert-mode caret): `low..high`, between clusters. `Selection::caret(o)` is the empty range at `o`.
  * `Visual(Char)` (`v`): both end clusters are inside: `low` up to the end of the cluster that starts at `high`. If `high` is at a line break, the whole LF or CRLF is included. At `len_bytes()` there is no cluster, so nothing past the end.
  * `Visual(Line)` (`V`): whole lines, from the start of `low`'s line to the end of `high`'s line including its line break (or to the end of the text). Operator-specific adjustments, such as Vim's `dd` on the last line also taking the preceding line break, belong to the operator.
  * `Visual(Block { to_line_end })` (`Ctrl-V`; `$` sets `to_line_end`): every line from `low`'s line to `high`'s line; columns (C1) from the smaller to the larger of the two ends' columns, both included; on each line, the clusters of its content (never its line break) in those columns, or, with `to_line_end`, every cluster from the left column to the end of the content. A line with no such cluster contributes nothing.
  * `Exclusive`, `Char` and `Line` always give exactly one range, possibly empty. `Block` gives zero or more non-empty ranges. All ranges are grapheme aligned, sorted and non-overlapping, so they go straight to `TextBuffer::replace_ranges`.
* **Block cursor.** In Normal, Visual and Operator-pending mode the cursor is a caret offset `c` (a grapheme boundary) and the block covers `grapheme_after(c)` = `c..next(c)`, empty at the end of the text. On an empty line `c` is the line start and the block covers the line break. Keeping `c` off the line break of a non-empty line is Vim behaviour (Track B), not part of this contract.
* **Empty buffer.** The only position is 0; every kind gives `0..0`, except `Block`, which gives no range.
* **Owner choice: blockwise column measure.** Vim counts display columns (a wide CJK character is 2, a tab runs to the next tab stop). We count grapheme clusters: they need no layout, give the same answer whatever the font or reveal state, and do not move when syntax reveals or collapses. The cost: in Anthology's proportional font a block is not a visual rectangle, and CJK characters and tabs count 1. The alternative is x positions from `LayoutQuery`, which change when syntax reveals. The same measure is the sticky column of `j`/`k` (C5).

#### C3. Transactions and undo (`anthology_text::TextBuffer`)

* **Edits.** `apply(&[Edit])` applies its edits in order, each in the coordinates the previous one left, all or nothing. `replace_ranges(&[Edit])` takes sorted, non-overlapping ranges in the coordinates before the call, all or nothing. `insert_newline` inserts the file's line ending. Outside an undo session each of these calls is one undo step, and `group(|g| …)` makes several calls one step (but only within one closure, so it cannot span key events).
* **`AppliedEdit` lists.** Every editing call, `undo`, `redo` and `reload` returns the changes it made as an ordered list. Entry `i` gives `replaced` in the coordinates of the text after entries `0..i`, and `inserted`, the range the new text occupies afterwards (same start). A holder of a position keeps it valid by mapping it through the entries in order: `AppliedEdit::map(offset, bias)` or `map_offset(list, offset, bias)`. An offset before `replaced.start` stays; one after `replaced.end` shifts by the change in length; one inside `replaced.start..=replaced.end` moves to `inserted.start` (`Bias::Before`) or `inserted.end` (`Bias::After`). The result is a char boundary but can fall inside a new cluster (a combining mark inserted just after it), so a holder of a cursor snaps it back with `prev_grapheme_boundary` when it is not a grapheme boundary.
* **Undo sessions** make an Insert session (enter Insert, type, `Esc`) one undo step across many key events. `open_session()` starts one; `close_session()` ends it; `is_session_open()` tells. Opening an open session is `AlreadyOpen` and closing a closed one is `NotOpen`; neither changes anything.
  * While a session is open, every change made by `apply`, `replace_ranges`, `insert_newline` or a `group` (including `Group::reload`) joins the session instead of becoming its own step. Each call still returns its `AppliedEdit`s at once; `close_session` returns nothing.
  * Closing commits everything since the session opened as **one** step and clears redo; if the bytes are the same as when it opened, it leaves no step and keeps redo. Undoing a session step returns the inverse of all its edits, last first.
  * `undo`, `redo` and `TextBuffer::reload` interrupt an open session: the changes so far are committed as one step, the operation runs as it would with no session, and a new session is open again afterwards. So `⌘Z` while typing undoes the typing so far and later typing is a new step; a file reload in the middle of an Insert session becomes its own step between the two parts. A reload of bytes that are not UTF-8 changes nothing and does not interrupt.
  * `mark_saved` (autosave, `:w`) does not split a session. Every change inside a session gets a new revision, so `is_dirty` is exact while typing; returning to the bytes the session opened with returns to the revision it opened with.
  * `can_undo` and `can_redo` say what `undo` and `redo` would do now: undo is possible when there is a committed step or the open session has changed the bytes; redo only when there is a redo step and the open session has not changed the bytes.
* **Atomic commands.** A picker or task command (`⌘K`, `<Space>t…`, the `@` popover) makes its whole change with one `replace_ranges` or `group` call, so it is one step. Inside an Insert session (a `[[` or `@` picker opened while typing) it joins the Insert session's step, and dot-repeat replays the inserted text (SPEC).
* **Owner choice.** The spec leaves open: whether a picker used inside an Insert session joins that session's step (chosen: it joins) or is its own; what `⌘Z` does during an Insert session (chosen: commit the typing so far, undo it, keep the session going); and what a reload during an Insert session does (chosen: commit the typing so far, the reload is its own step, keep the session going).

#### C4. Syntax spans and text objects (`anthology-parse`)

* `Document::object_at(kind, offset)`, `next_object(kind, offset)` and `prev_object(kind, offset)` return a `TextObject { kind, outer, inner }`. `a…` text objects use `outer`, `i…` text objects use `inner`, and structural jumps move to `outer.start`.
* Kinds:
  * `Math` (`i$`/`a$`, `]$`/`[$`): inline `$…$` or `$$…$$` inside a paragraph, outer with its delimiters, inner between them; a display math block, outer the block's span (`BlockNode::span`: from the opening `$$`, which is the line start for a top-level block, through the line break after the closing `$$`), inner from after the opening `$$` to the closing `$$` (it can contain line breaks). An unclosed block runs to its end.
  * `Link` (`il`/`al`, `]k`/`[k`): a Markdown link, outer the whole `[label](target)`, inner the label. Images and autolinks are not links here (**Owner choice**).
  * `FencedCode` (`ic`/`ac`): outer the block's span, from the opening fence through the line break after the closing fence; inner the body lines, whole lines with their line breaks and any container prefix such as `> `. An empty body is an empty range at the closing fence; an unclosed fence runs to the end of its block.
  * `Section` (`ih`/`ah`, `]]`/`[[`): only headings that are top-level blocks, not headings inside block quotes or lists (**Owner choice**). Outer runs from the heading line(s) to the next top-level heading of the same or a higher level, or to the end of the text; inner is outer without the heading line(s).
  * `OpenTask` (`]-`/`[-`): a `- [ ]` item at any depth; outer from its list marker to the end of the item, nested items included; inner its `[ ]`.
* **Containment.** `object_at` is the innermost object (shortest `outer`) with `outer.start <= offset < outer.end`. A block cursor at `c` covers `c..next(c)`, so a cursor on a delimiter is inside. Where no object of the kind covers the offset there is none; for every kind but `Section` that includes the blank lines between blocks.
* **Next and previous.** `next_object` is the first object with `outer.start > offset`; `prev_object` is the last with `outer.start < offset`. When several start at the same offset, the outermost wins.
* **`]d`/`[d`.** Diagnostics come from several layers (parse diagnostics, TeX errors from `anthology-math`, unreadable task tokens), so the app gathers them as spans sorted by start and passes them in `Context::diagnostics`; Vim jumps to the next or previous start.
* **After `reparse`.** The queries are pure functions of a `Document`, and `reparse` returns a `Document` equal to `parse` of the new text; tests check every query at every offset on reparsed documents against a full parse and against a brute-force reference. A position held across an edit is mapped first (C3), then queried again.
* **Reveal** (layout, Track C) uses the `Inline` spans and block spans of the same `Document`. A span reveals when it meets what the cursor covers: a block cursor at `c` covers `c..next(c)`, so the span reveals when `start <= c < end`; a bar caret at `c` (Insert, standard editing) reveals spans with `start <= c <= end`, so a caret touching a delimiter reveals it (**Owner choice**); a Visual selection reveals every span that meets one of its ranges. Block syntax reveals on every line the cursor or selection is on.
* **Emphasis is not available yet.** SPEC's `i*`/`a*` and `i_`/`a_` and the reveal of `**bold**` need emphasis spans, and `anthology-parse` produces none, so there is no `ObjectKind` for them. Adding them changes the parser, which is model-first (Lean statements reviewed before Rust). When they exist they join this contract under the same containment and next/previous rules: outer the span with its `*`/`**` or `_`/`__` delimiters, inner the content between them.

#### C5. Layout queries (`anthology_vim::LayoutQuery`)

`anthology-vim` defines the trait itself; a thin adapter in `anthology-app` implements it over `anthology-layout`. `anthology-vim` and `anthology-layout` never depend on each other, in any kind of dependency, and `anthology-vim` has no GPUI dependency; check-layering enforces all three. Every answer describes the layout as displayed when the key arrives, with the reveal state of the cursor at that moment.

* **Visual lines** are byte ranges `VisualLine { start, end }` that split the whole text in order: the first starts at 0, each starts where the one above ends, the last ends at `len_bytes()`. Every line is non-empty except the last, which is empty exactly when the text is empty or ends with a line break. Line edges are grapheme boundaries. A line holds a line break only as its last cluster, unless the whole line lies in one collapsed multi-line block (display math, frontmatter), which is a single visual line.
* `visual_line_at(o)` is the line with `start <= o < end`; the end of the text belongs to the last line; a soft-wrap point belongs to the line below it. `visual_line_above` and `visual_line_below` are each other's inverse and `None` past the ends.
* `x_of(o)` is finite and at least 0, in layout points from the left edge of the text column, and does not decrease along a line (left-to-right text; bidirectional text is out of this contract, **Owner choice**).
* `offset_at_x(line, x)` is a caret stop of that line (a grapheme boundary `o` with `visual_line_at(o) == line`) whose `x_of` is nearest to `x`. Hidden syntax is zero-width, so several stops can share an x; any of them may be returned.
* **Goal x.** `gj`/`gk` keep a sticky goal x taken from `x_of` when a run of vertical moves starts, and land on `offset_at_x(next line, goal)`. `j`/`k` keep a sticky grapheme column (C1) instead. A horizontal move or an edit drops both (**Owner choice**, with C2).
* `viewport()` gives the first and last visible lines, both lines of the layout, the first not below the last. `Ctrl-D`/`Ctrl-U` move by half the visual lines between them; `zz`/`zt`/`zb` and `H`/`M`/`L` work from them; Vim asks to scroll with `Effect::Scroll { first }`.
* `revealed()` lists the byte ranges whose raw syntax is on screen: non-empty, grapheme aligned, sorted and non-overlapping.
* `check_layout(layout, text, document)` checks every law above and names the first that fails; the adapter's tests run it on real layouts.

#### C6. Key dispatch and `CommandRegistry` (`anthology-vim` ↔ `anthology-app`)

* **The step.** Vim is a pure step `Engine::step(self, Input, &Context) -> (Self, Vec<Effect>)`, plus `edited(&[AppliedEdit])`, `mode()`, `pending()` and `continuations(&Context)`. `anthology-vim` defines the trait and its types; Track B implements it after the owner has reviewed its Lean statements.
* **Context** gives the step the text, the `Document`, the current `Selection`, the layout, the command catalogue, the diagnostics (C4), the `NoteId` and whether the buffer is read-only. The app owns the selection: Vim reads it every step and changes it only with `Effect::Select`, so a mouse click between keys is seen at the next key.
* **Input** is a `Key`, committed `Text` (typing and IME commits in Insert, Replace, Search and Command-line), or `Timeout`, which the app sends after `timeout_ms` without a key while `pending()` is non-empty.
* **Keys.** A `Key` is a code with ctrl, alt and shift. There is no ⌘ modifier, so Vim cannot bind or consume a ⌘ chord: the app handles every ⌘ chord itself in every mode and never passes it on. The constructor refuses keys that do not say what was typed: shift is folded into the character (`A`, not shift+`a`), control characters arrive as named keys (`Enter`, `Tab`, `Esc`, `Backspace`), and ctrl goes with a lowercase letter. Space is `Char(' ')`; `<Space>` leader sequences are plain keys, and Track B resolves `<leader>` from the config before matching. `Display` writes Vim notation (`a`, `<Space>`, `<C-d>`, `<S-Tab>`, `<lt>`) and different keys never print the same, so the config parser (Track B) can read it back.
* **IME and the `Esc` stack.** While the app has an IME composition open, keys go to the IME, not to Vim. Of SPEC's `Esc` priority stack, steps 1 (cancel IME composition) and 2 (close an inline popover) are the app's, and an `Esc` they use never reaches Vim; steps 3 to 5 (cancel pending keys, leave the mode, clear search highlights when configured) are Vim's; step 6 (leave a previous-version preview) is the app's again. How Vim tells the app that an `Esc` reached step 6, and how search highlights reach the screen, are not fixed here (**Owner choice**, for Track B). In Normal, Visual and Operator-pending mode the app sends raw keys without dead-key composition.
* **Effects** are applied by the app in order; each sees the result of the ones before.
  * `Buffer(Replace(edits))` → `TextBuffer::replace_ranges`. `Buffer(OpenUndoSession | CloseUndoSession | Undo | Redo)` → the C3 calls. A read-only context gets no `Buffer` effects from Vim.
  * `Select(selection)` sets the selection, in the coordinates after the effects before it.
  * `Scroll { first }` makes that visual line the first one visible.
  * `Jump(Location { note, offset })` opens the note (a `NoteId` is the app's) and puts the caret at `offset`, clamped to the text and snapped back to a grapheme boundary.
  * `Run(Invocation { name, count })` asks the `CommandRegistry` to run a named command. Vim emits it only for names the catalogue knows.
* **After every change to the buffer**, from Vim's effects or from anything else (mouse, ⌘ commands, reload, another pane), the app passes the `AppliedEdit` list to `edited`, so the positions Vim keeps stay valid. After `Undo` or `Redo` the app puts the caret at the start of the earliest changed range in the new text, snapped to a grapheme boundary.
* **Command names** are dotted lowercase identifiers such as `agenda.toggle` (`CommandName::new` refuses others). `CommandCatalogue::label(name)` is `Some(label)` exactly when the command exists; the config loader uses it to reject unknown commands and which-key uses the label. `CommandRegistry` lives in `anthology-app`, implements `CommandCatalogue` and runs the commands.
* **Mode-scoped bindings.** `Mode::map_mode` gives the `[vim.maps.*]` table a mode uses: Normal, Insert (also Replace), Visual (all three kinds) and Operator-pending; Search and Command-line use none.
* **Pending prefix and which-key.** `pending()` lists the keys of the unfinished sequence (count, operator, prefix keys) for the status bar, so `2d` or `<Space>t`. `continuations(&Context)` lists the keys that can come next, with labels, for the which-key bar after `which_key_delay_ms`; it is empty when nothing is pending.

### Early native GPUI editor prototype (mandatory de-risking gate)

Do **not** rely exclusively on fake-shaper tests to validate M3's rendering architecture. Stand up a minimal real GPUI application prototype as early as possible demonstrating:
* Real Markdown file loading and saving (`anthology-text` + disk-hash guard)
* Real GPUI text shaping and soft wrapping
* Cursor positioning and mouse hit-testing
* Live Preview reveal-on-enter (inline spans + block lines)
* Live editing with undo/redo

### Tiered review & testing policy

* **Tier 1 — Data integrity & core editing correctness** (`anthology-vault`, `anthology-parse`, `anthology-text`, `anthology-git`, `anthology-vim` core, `anthology-layout` core): never defer data-integrity or core-editing tests; keep Lean proofs tightly scoped to high-value invariants and cover full behavior with proptest, golden keystroke-sequence tests, and regression tests.
* **Tier 2 — Dev tools, test-infra polish, UI chrome, low-priority cleanup:** 1 focused review pass + green CI; avoid multi-round review cycles on low-severity nits. Defer optional test-infrastructure improvements (#91 follow-up), non-blocking performance micro-tuning, and cleanup ("unwritten rules", "delete code", "speed") to M6.

### `anthology-git` (M5) dependency audit & scheduling

* **Audit result:** ~90% of `anthology-git` (repo discovery, bare `repo.git`, stat cache with racy-clean rule, in-memory tree construction, CAS update on `refs/anthology/snapshots`, 10 MB skip, `HEAD` commit fallback) has **zero** dependency on `anthology-vault`. Its only two touchpoints — dirty-path feeds (including symlinks and `SF_DATALESS` flags) and writing `file_versions` rows — decouple cleanly behind narrow `DirtyEntry` and `VersionSink` traits.
* **Scheduling:** Queued until one of the three active tracks frees up (no fourth active track).

### Planning target

* **8–10 weeks** is an **aggressive planning target**, not a commitment. Reassess the remaining timeline once the early native GPUI editor prototype is running and initial 3-track integration results are measured.

---

## Critical path

`Interface Contracts → [Track A: M1 functional core + M1 exit work | Track B: anthology-vim | Track C: anthology-layout] → Early Native GPUI Prototype (reassess timeline) → M2/M3 Integration → M4 + M5 (when a track frees up) → M6 Hardening`.
