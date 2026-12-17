## What & Why
- Inactive task tokens now render as formatted pills so the owner can judge the look in the running app; revealed tokens stay raw text per token, as before.
- `@sched` shows a calendar icon and `@due` a flag icon, both followed by `Today`, `Tomorrow` or `Dec 5`, with the year only when it isn't the current one. `@every`/`@after` show `↻ every 2w`; priorities and tags keep their text.
- Colours come from `tokens.json`. At rest a pill has a hairline `pill-border`, `pill-text` and no fill. An overdue due date is `danger` on `danger-soft`, a sched or due date of today is `accent`, `!high` is `warning`, `!low` has a dashed border and `#tag` has a `tag-bg` fill.
- Today is the real local date, read in a new `clock` module, and it refreshes at local midnight. Labels reuse the vault's `parse_date`/`parse_interval` and its month names.

## Decisions & Risks
- Owner sign-off needed: `crates/anthology-app/src/clock.rs` is added to `LINT_EXCEPTIONS` for `disallowed_methods`, because it is the only place that calls `Timestamp::now`.
- Revealing a dated pill now shifts later text on that line by the raw token's overflow over the pill. With the shipped pill font that is roughly 15–50 px. Pills are not padded to the raw width.
- Overdue, today and `!high` pills use the matching `-line` token (`danger-line`, `accent-line`, `warning-line`) for their border.
- A tag pill uses `tag-bg` for both fill and border, so it shows no hairline.
- On done and cancelled lines, pills drop their state colours but keep the tag fill and the `!low` dashes.
- Invalid tokens, unknown token names and `@done(...)` keep today's raw-text pill. The invalid-token styling from DESIGN §3 is not built.
- The theme's `warning` was `#A8650F`. It is now `#8F560A`, the value in `tokens.json`.
- Layout now clamps a pill's strike ink to its slot, so the strike on a done line no longer runs past a narrow pill.
- `CommandRegistry` still uses its fixed default today for repeat completion. Wiring it to the clock is left as a follow-up.

## Verified
- `cargo fmt --all --check`, `cargo clippy --workspace --all-targets --locked -- -D warnings` and `cargo test -p anthology-layout -p anthology-app -p anthology-vault -p check-house-rules --locked` all pass.
- The app was built and launched on a fixture note, but its window could not be captured, so rendering has not been checked by eye.
