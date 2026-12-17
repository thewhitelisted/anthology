**Done**
Stage 1 for the owner's 2026-12-15 decisions at `9a7589a`. The toggle now takes the parser as an oracle over documents (`Parser`, `lineAt`). Adding a kind runs top to bottom, and each line is judged against the document as already changed above it (`setLines`, `SelectionAlignment`). Stripping still judges the pre-edit document. The guard applies to both ⌘L and ⇧⌘L. Named examples run on readings recorded from `anthology_parse` (`Recorded.lean`, `SequentialExamples`, proved). New statements: `SecondPressStrips` (redone), `StripThenSetRestores`, `ConvertedLinesAreItems`, with hypotheses `ItemVerdictLooksUp` and `AcceptedConversionKeepsAbove`. Enter at `> |    - bar` keeps the line intact (`ContinueQuoteText` and `ContinueQuotedUnparsedMarker` as exact equalities). There are wrong models for pre-edit judging, bottom-up order, converting unparseable lines, stripping before text and keeping moved spaces. lake build, lean-audit (3582) and check-house-rules pass locally.

**Not done**
Rust (stage 2). The protocol shim pins `RETURN` to `quoteSpacesAbove := false` until stage 2. `toggle_caret`, `ineligible_untouched` and `quote_prefix_kept` are stated only until stage 3. Independent re-check of the statements.

**Next**
Lead re-check, then owner sign-off, then stage 2.

**Open decisions**
A converted form can change block type: `foo` / `<span x>` with ⇧⌘L gives `- <span x>`, which the parser reads as an HTML block inside the item, so the second press leaves it. The round trip therefore needs a second exception (`KeepsReading`), unless the guard also requires the converted line to read as prose.
