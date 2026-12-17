## What & Why

Stage 1 for #131: double-clicking inside `_italic_` should select `italic`, as it already does inside `*italic*`. This PR adds Lean statements only, under `lean/AnthologyVim/EmphasisWord*.lean`. There is no Rust yet. The model takes the parser's `Emphasis` and `Strong` spans as input. A cluster is a delimiter when its start lies in `[span.start, content.start)` or `[content.end, span.end)`. A delimiter is reclassed as Other, the class `*` already has, and #119's classifier and run rule then run unchanged on the result. Underscores the parser did not pair, as in `snake_case`, `foo_bar_baz`, `_foo` or `` `_x_` ``, keep their Word class. `EmphasisWordIsClickRun` pins the selection to the maximal run of the click's class in the reclassed line. `EmphasisWordWithoutSpansIsWordAt` says that with no spans the result is the #119 word.

## Decisions & Risks

Open for the owner: the mouse path is shared, so the new rule covers both Insert and Vim double-click entering `v`. Vim `iw`, `w` and `e` use a separate model and stay unchanged. Pinned results you may want to look at: clicking a delimiter next to punctuation joins it, so `(_x_)` gives `(_` and `_italic_.` gives `_.`, the same as `*` today. `__init__` is strong emphasis under CommonMark, so it gives `init`. Not done: Stage 2 (Rust and its differential tests) and Stage 3 (the two `sorry`s).

## Verified

`lake build` passes. 21 pinned-equality theorems over 20 scenarios hold by `decide`. Seven wrong models are each refuted in Lean: keeps delimiters, splits every underscore, pairs underscores itself without the parser, masks only outer spans, treats the first content character as a delimiter, masks delimiters as space, and uses line-relative offsets. `#guard` checks that every scenario's spans equal the Lean parser model's output, and that the model matches an executable form of the spec at every offset of every scenario. `tools/lean-audit.sh` fails only on the two Stage-1 `sorry`s.
