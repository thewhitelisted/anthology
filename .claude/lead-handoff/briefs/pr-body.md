## What & Why

Specifies the editor's task-line editing in `SPEC.md` ("Tasks", Vim `<Space>t`, dot-repeat) and `DESIGN.md` (§3 checkbox click, §9 keybinds):

- **Task cancel:** `⌥⌘↩` / `<Space>tc`, `[ ]`/`[x]` ↔ `[-]`; ⌥-click on an editor checkbox.
- **Line ↔ task:** `⌘L` / `<Space>tl`; pressing again strips the line to plain text (checkbox and bullet both dropped).
- **Line ↔ bullet:** `⇧⌘L` / `<Space>tb`, same toggle and selection rules.
- **List continuation:** `↩` on a task or bullet line continues it; `↩` on a marker-only line exits the list.

## Decisions & Risks

- Mixed selections align every eligible line to the target kind first, then later presses toggle.
- Numbered list items are no-ops for both toggles.
- `⌘↩` in PR #111 does not yet advance repeating tasks or clear `@done` as `SPEC.md` requires; PR #112's `task.toggle` does. The two PRs conflict in `editor_view.rs` and `lib.rs`.
- Line ↔ task, line ↔ bullet and list continuation are pure text rewrites, so they follow the model-first Lean process before Rust.

## Verified

- Docs only; no code changed.
