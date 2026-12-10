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
5. **Layout query trait** (`anthology-layout` ↔ `anthology-vim`: visual lines for `gj`/`gk`, soft wraps, goal-x, viewport scroll, reveal state).
6. **`CommandRegistry` & key dispatch** (`anthology-vim` ↔ `anthology-app`: named commands, mode-scoped bindings, pending prefix / which-key queries).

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
