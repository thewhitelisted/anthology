## What & Why

Track C, Live Preview UX in `anthology-layout` and `anthology-app`, plus the brand assets:

- **Tasks:** clickable 15×15 checkboxes; click/`⌘↩` toggle and ⌥-click/`⌥⌘↩` cancel all run #112's `task.toggle`/`task.cancel` (new `execute_task_at` for clicks); cancelling a done task removes `@done`; repeat completion shows a brief done look, accent pill flash and status message; done and cancelled lines get one strike per visual line.
- **Pills:** task tokens, priorities and `#tag`s (on every line) use uniform padding; revealed tokens are set in the pill font so reveal never shifts text.
- **Editing:** zero-displacement headings, quotes, lists and rules; click-inside-math caret placement; 5 px drag threshold; initial caret skips frontmatter; blinking caret.
- **Assets:** brand kit under `crates/anthology-app/assets/brand/`; `check-house-rules` allows image formats there.

## Decisions & Risks

- No open owner decisions.
- The status-bar message stands in for a toast until the app has one.
- Follow-ups: ordered-list checkbox width, lazy blockquote line x, SVG comment rule, token drift, incremental layout caching, repeat completion UX (#115).

## Verified

- `cargo fmt --all --check`, `cargo clippy --workspace --all-targets --locked -- -D warnings`: pass
- `cargo test -p anthology-layout -p anthology-app -p anthology-vim -p check-house-rules --locked`: pass, including C5 `check_layout`
- Not yet viewed in the running app at this head
