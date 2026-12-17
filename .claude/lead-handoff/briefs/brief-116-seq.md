You are a fresh writer on PR #116 (thewhitelisted/anthology, branch m2/task-line-editing, head 769e132, CI green). Worktree: /private/tmp/claude-501/s/421203994506/scratchpad/wB-worktree. CARGO_TARGET_DIR=/private/tmp/claude-501/s/421203994506/scratchpad/wB4-target, scratch prefix /private/tmp/claude-501/s/421203994506/scratchpad/wB4-*. Heavy builds via /Users/christopherlee/Documents/projects/anthology/.claude/lead-handoff/heavy.sh. Read CLAUDE.md, SPEC.md:75 (toggle rules), then `git show 8e34b67 769e132` (previous stage-1 commits: `parsedItem`, `convertsToItem`, `unparsedMarker`, `ContinueUnparsedMarker`, `ContinueQuotedUnparsedMarker`, `ConvertedLinesAreItems`, `SecondPressStrips`, wrong models in lean/AnthologyTaskLine/Wrong.lean).

Owner decisions (2026-12-15), signed off as behaviour; the statements need an independent re-check:

1. Parse-validity guard applies to both ⌘L (task) and ⇧⌘L (bullet; the earlier report's "⌘B" was a mistake, ⌘B stays Bold). A line whose converted form would not parse as an item of that kind is skipped: `--` must not become `- --` (a thematic break), and `- [ ] ` under a paragraph must not become an empty `- ` that turns the paragraph into a setext H2. Keep this as built in 769e132; make sure statements, witnesses and names say ⇧⌘L/bullet, not ⌘B.

2. Multi-line toggle that adds the kind is evaluated SEQUENTIALLY, top to bottom, against the working document: each selected line's eligibility and parser verdict are computed on the document as already changed by the lines above it in this press. So converting a parent immediately makes its indented children eligible in the same press. Required results:
   - `Groceries` / `\tMilk` / `\tEggs`, select all, ⌘L → all three become tasks on the first press.
   - A tab-indented (or 2-space depth-3) nested task list toggled off and back on restores every child, not just the top line.
   - `foo` / `    - bar` (and `foo` / `- bar`) convert together on press 1.
   - Truly invalid lines still skip: `# Heading` / `bar` (heading stays), 8-space orphans that stay code or lazy text even after the lines above convert.
   - No hidden toggle memory (no state carried between presses).
   - The round-trip exception from 769e132 now applies ONLY where a line's stripped form changes block type (e.g. `- [ ] # foo` strips to a heading, `- [ ] ---` strips to a thematic break). State the round trip (convert then strip returns the original) as an equality for every other case, including the outline and nested-list cases above.
   Stripping (when no eligible spanned line lacks the kind) keeps its current rule unless the sequential change forces a matching change; if it does, stop and report.
   Modelling: do not write a parser in Lean. Replace the static per-line `parsedItem`/`convertsToItem` flags, where needed, with a parser verdict taken as model input over documents (an abstract oracle the statements quantify over, with the hypotheses it needs stated explicitly, e.g. the real parser's monotonic facts you rely on), so the Rust differential test can drive it with anthology_parse. Each new hypothesis gets a satisfiability witness, and each case gets its own wrong model: at least (i) pre-edit per-line checking (fails the outline and nested cases), (ii) bottom-up order, (iii) sequential but converting truly invalid lines, (iv) carrying state between presses if expressible.

3. Enter at `> |    - bar` (caret inside a quote with only whitespace between the `> ` prefix and the caret): do not strip the spaces. Insert a `> ` line above and keep `>     - bar` byte-for-byte intact, matching the existing ContinueQuoteBeforeText rule (#16). Strip leading spaces from the moved text only when splitting after non-whitespace text (`> hello| world` → `> hello` / `> world`). Update `ContinueQuotedUnparsedMarker` and any quoted-text continue statement so they are exact equalities for both cases, with wrong models that strip in the before-text case and that keep spaces in the after-text case, plus witnesses.

STAGE 1 ONLY: Lean statements, wrong models, witnesses, bounded #eval checks (scratch, not committed), audit. No Rust (protocol shim may stay). Push, stop, report. The lead runs an independent re-check next, then the owner signs off.

Report: head sha; each statement added/changed with plain meaning; each wrong model and the statement it fails; witnesses; lake build + tools/lean-audit.sh + `cargo run -p check-house-rules` output (read the exit code, not tail's); bounded checks incl. the named examples; CI; not verified; open decisions.

Checklist (mandatory):
1. Stage 1 strictly before stage 2.
2. Equalities, not bounds; every case has a wrong model.
3. Reuse the parser/validators; never write a second one.
4. Each test shown able to fail; `cargo test --workspace` locally before any push touching Rust.
5. Owner-visible choices not settled above: stop and report.
6. No `pgrep -f`, no while/until polling loops; long jobs in background, wait for exit; one `gh run watch` per push; one `gh run rerun <id> --failed` on "not acquired by Runner"; stop background jobs before reporting.
7. Zero code comments, no new .md files, commit `<type>(<scope>): <lowercase>` ≤72 chars, author email 53957527+thewhitelisted@users.noreply.github.com, no attribution, never `--no-verify`, PR body ~20 lines prose if touched.
8. tests/fixtures/showcase.md only gains cases (add the Groceries outline and the `> |    - bar` case if not present).
9. Report shape above.
