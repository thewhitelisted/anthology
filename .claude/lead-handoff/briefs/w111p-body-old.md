## What & Why

Obsidian-style Live Preview UX in `anthology-layout` and `anthology-app`, plus the Anthology brand logo kit. Builds on #112 (Vim integration and `CommandRegistry`), merged in from `main`.

- **Task checkboxes go through #112's task commands.** `BoxKind::Checkbox` draws as a rounded square (empty `[ ]`, accent-filled checkmark `[x]`, dash `[-]` with the line struck through in `text-3`). Click runs `task.toggle` and ⌥-click runs `task.cancel` on the clicked task's line; `⌘↩` runs `task.toggle` and `⌥⌘↩` runs `task.cancel` on the current line or selection. All four use the same `execute_task_command` as `<Space>tt` / `<Space>tc`, then `VimHost::notify_edited`, so repeating tasks advance, `@done` is cleared on reopen, an `AdvancePastMax` aborts the whole batch with a status message and no undo entry, and cancel never advances repeat dates. A click edits only the clicked line and keeps the caret and selection where they were (mapped through the edit).
- **Registry API addition:** `TaskCommand { Toggle, Cancel }` and `CommandRegistry::execute_task_at(command, offset, state)`, which runs the same task command on the line containing `offset` and keeps the selection. `task.toggle` / `task.cancel` invocations still act on the selection. 111's own task-mutation code in `editor_state.rs` is removed; `checkbox_range_at_point` (the hit-test) stays.
- **Cancel re-opens:** `task.cancel` on `[-]` now re-opens to `[ ]` (clearing `@done` like the toggle's re-open), per SPEC "Editor task cancel". This also changes `<Space>tc`, which was a no-op on `[-]`.
- **Pills:** task tokens and `#tag`s collapse to pills on inactive lines, including `#tag`s outside task lines; a click on a pill lands inside the token's raw text.
- **Typography and measure:** body text in Iowan Old Style 17/28, UI chrome in the system UI font, fixed heading sizes, and a centred 680 px measure.
- **Zero-displacement layout:** `LineBlockStyle` and `RunStyle::ListMarker` keep blockquotes (accent bar), checkboxes, list markers and hanging `#` headings in place when a line is revealed, while keeping the Gate 0 C5 `LayoutQuery` laws (`check_layout`).
- **Click inside math:** `Layout::click_offset_at_point` maps a click inside inactive inline or display math onto a grapheme boundary inside the TeX.
- **Mouse drag threshold (5 px):** `MouseDragTracker` stops pointer jitter from starting a selection.
- **Initial caret skips frontmatter:** a note that starts with YAML frontmatter opens at the first body byte; other notes open at 0.
- **Rules and code:** inactive thematic breaks and setext underlines draw a divider; fenced code gets a continuous `code_bg` block.
- **Brand logo kit (`crates/anthology-app/assets/brand/`):** the brand assets, with `tools/check-house-rules` allowing `.svg`/`.png`/`.icns`/`.ico` under `crates/anthology-app/assets/`.

```mermaid
flowchart TD
  K1["⌘↩ ToggleTask<br/>editor_view.rs on_toggle_task"] --> RC["run_command<br/>editor_view.rs"]
  K2["⌥⌘↩ CancelTask<br/>editor_view.rs on_cancel_task"] --> RC
  RC --> EX["CommandRegistry::execute<br/>task.toggle / task.cancel"]
  EX --> SEL["TaskTarget::Selection<br/>spanned_lines"]
  C1["click / ⌥-click on checkbox<br/>editor_view.rs on_mouse_down"] --> HIT{"checkbox_range_at_point<br/>hit?"}
  HIT -- "no, or shift held" --> CARET["set caret / extend selection<br/>(unchanged path)"]
  HIT -- yes --> AT["run_task_command_at<br/>execute_task_at(cmd, checkbox start)"]
  AT --> LINE["TaskTarget::LineOf<br/>line of offset"]
  SEL --> ETC["execute_task_command<br/>command_registry.rs"]
  LINE --> ETC
  ETC --> RO{"read-only?"}
  RO -- yes --> MSG1["status: Buffer is read-only<br/>noop"]
  RO -- no --> SCAN["task list items on target lines<br/>(code fences, frontmatter skipped by parser)"]
  SCAN --> ADV{"Toggle on open repeating task:<br/>advance()"}
  ADV -- "AdvancePastMax" --> MSG2["status: Repeat goes past 9999-12-31<br/>noop, no undo entry"]
  ADV -- ok / not repeating --> EDITS{"edits empty?"}
  EDITS -- yes --> NOOP["noop, no undo entry"]
  EDITS -- "no, Selection" --> R1["replace_ranges_with_edits<br/>one undo step, caret mapped"]
  EDITS -- "no, LineOf" --> R2["replace_ranges_preserving_selection<br/>one undo step, selection mapped"]
  R1 --> NE["VimHost::notify_edited<br/>engine.edited(applied)"]
  R2 --> NE
```

Per-task edit, by command and state (`execute_task_command`):

| state | `task.toggle` | `task.cancel` |
|---|---|---|
| `[ ]`, not repeating | `[x]` | `[-]` |
| `[ ]`, repeating | dates advance, stays `[ ]`; `AdvancePastMax` aborts batch | `[-]`, dates unchanged |
| `[x]` | `[ ]`, `@done` removed | `[-]`, `@done` kept |
| `[-]` | `[ ]`, `@done` removed | `[ ]`, `@done` removed |
| non-task line, fenced code, frontmatter | no-op | no-op |

## Decisions & Risks

- **No open owner decisions.**
- `task.cancel` on `[-]` re-opens and clears `@done`, reusing the toggle's re-open path; on `[x]` it keeps `@done`. SPEC says `[-]` re-opens to `[ ]` and does not say what happens to `@done` when cancelling.
- #112's `task_toggle_via_space_tt_and_shared_command_ignores_code_and_frontmatter` reached the frontmatter line with `j` from offset 0; this branch opens notes at the first body byte, so the test now puts the caret on the frontmatter line directly. The behaviour it checks is unchanged.
- Known non-blocking follow-ups from the previous review are left for later: ordered-list checkbox width, lazy blockquote x, real-font pill width, SVG comment exemption, token drift, `too_many_arguments`.
- Real LaTeX rendering (`crates/anthology-math`) and incremental per-line layout with `ShapedLine` caching are separate follow-up PRs.

## Verified

All run on head `878d25e`, after the last edit:

- `cargo fmt --all --check`: pass
- `cargo clippy --workspace --all-targets --locked -- -D warnings`: pass
- `cargo test -p anthology-app -p anthology-layout -p anthology-vim -p check-house-rules -p check-layering --locked`: pass. `anthology-app`: `editor_prototype` 24/24, `layout_query` 4/4, `vim_integration` 15/15. `anthology-layout`: `layout_properties` 6/6, `reveal` 23/23. `anthology-vim`: `contract` 11/11, `engine` 18/18, `layout` 5/5, `lean_diff` 1 ignored (as on `main`). `check-house-rules`: lib 47/47, `house_rules` 11/11, `violations` 25/25, `pr_check_cli` 6/6, `commit_msg_cli` 5/5, `comparisons` 2/2. `check-layering`: lib 13/13, `layering` 11/11.
- `cargo run --locked -p check-house-rules`: pass (10 Lean comparisons passed)
- Task command tests: `clicking_checkbox_runs_task_toggle_on_its_line_without_moving_caret_or_selection`, `clicking_repeating_task_checkbox_advances_dates_and_stays_open`, `clicking_repeating_task_past_max_aborts_with_toast_and_no_undo_entry`, `clicking_non_task_line_through_task_command_is_a_no_op`, `cmd_enter_task_toggle_handles_selection_and_ignores_code_and_frontmatter`, `cmd_enter_batch_with_task_past_max_aborts_whole_batch_without_undo_entry`, `cmd_alt_enter_task_cancel_handles_selection_and_ignores_code_and_frontmatter`, `cmd_alt_enter_task_cancel_never_advances_repeats_and_reopen_clears_done`, `alt_clicking_checkbox_runs_task_cancel_on_its_line_and_never_advances_repeats` (`editor_prototype.rs`), and `checkbox_click_through_vim_host_matches_space_tt_and_space_tc_and_undoes_with_u` (`vim_integration.rs`).
- Hand mutations in `command_registry.rs`, each caught by at least one failing test: a click that collapses the selection, `task.cancel` doing nothing on `[-]`, a click that also acts on the next line, and `task.cancel` advancing an open repeating task like toggle.
- Not checked: the GPUI mouse and key handlers in `editor_view.rs` (`on_mouse_down`, `on_toggle_task`, `on_cancel_task`) were not driven in a running app. The tests call the same registry entry points those handlers call.
- Independent review of this head: not yet done.

