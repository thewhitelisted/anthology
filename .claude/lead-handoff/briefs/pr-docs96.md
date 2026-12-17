## What & Why

Records four owner rulings from 2026-12-16 in SPEC.md's Vim section, so the command line and importer have a stated rule before they are touched. `:q` refuses, keeps the tab open and shows the error when the pending autosave flush fails (#93). `:wq` refuses as a whole when its save is refused, for example under a conflict banner: nothing is written and the tab stays (#94). The Replace-mode underline cursor reveals a span when it sits on a delimiter, as the block cursor does, because it overwrites that cluster (#95). The importer maps `set clipboard=unnamed`, `unnamedplus`, or any comma-separated list containing either to `clipboard = "unnamedplus"` (#96).

## Decisions & Risks

Docs only. #94 matches what the code already does. #93, #95 and #96 need code changes, which follow in their own PRs; #96's importer change is small and #95 touches the reveal rule.

## Verified

Three sentences in SPEC.md change; no code, Lean or test changes.

Closes #94
