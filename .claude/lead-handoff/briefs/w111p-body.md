## What & Why

Obsidian-style Live Preview UX in `anthology-layout` and `anthology-app`, plus the Anthology brand logo kit. Builds on #112 (Vim integration and `CommandRegistry`), merged in from `main`.

- **Task checkboxes go through #112's task commands.** `BoxKind::Checkbox` draws as a rounded square (empty `[ ]`, accent-filled checkmark `[x]`, dash `[-]` with the line struck through in `text-3`). Click runs `task.toggle` and ⌥-click runs `task.cancel` on the clicked task's line; `⌘↩` runs `task.toggle` and `⌥⌘↩` runs `task.cancel` on the current line or selection. All four use the same `execute_task_command` as `<Space>tt` / `<Space>tc`, then `VimHost::notify_edited`, so repeating tasks advance, `@done` is cleared on reopen, an `AdvancePastMax` aborts the whole batch with a status message and no undo entry, and cancel never advances repeat dates. A click edits only the clicked line and keeps the caret and selection where they were (mapped through the edit).
- **Registry API addition:** `TaskCommand { Toggle, Cancel }` and `CommandRegistry::execute_task_at(command, offset, state)`, which runs the same task command on the line containing `offset` and keeps the selection. `task.toggle` / `task.cancel` invocations still act on the selection. 111's own task-mutation code in `editor_state.rs` is removed; `checkbox_range_at_point` (the hit-test) stays.
- **Cancel re-opens:** `task.cancel` on `[-]` now re-opens to `[ ]` (clearing `@done` like the toggle's re-open), per SPEC "Editor task cancel". This also changes `<Space>tc`, which was a no-op on `[-]`.
- **Pills:** task tokens and `#tag`s collapse to pills on inactive lines, including `#tag`s outside task lines; a click on a pill lands inside the token's raw text (proportionally across the pill).
- **Typography and measure:** body text in Iowan Old Style 17/28, UI chrome in the system UI font, fixed heading sizes, and a centred 680 px measure.
- **Zero-displacement layout:** `LineBlockStyle` and `RunStyle::ListMarker` keep blockquotes (accent bar), checkboxes, list markers and hanging `#` headings in place when a line is revealed, while keeping the Gate 0 C5 `LayoutQuery` laws (`check_layout`).
- **Click inside math:** `Layout::click_offset_at_point` maps a click inside inactive inline or display math onto a grapheme boundary inside the TeX.
- **Mouse drag threshold (5 px):** `MouseDragTracker` stops pointer jitter from starting a selection.
- **Initial caret skips frontmatter:** a note that starts with YAML frontmatter opens at the first body byte; other notes open at 0.
- **Rules and code:** inactive thematic breaks and setext underlines draw a divider; fenced code gets a continuous `code_bg` block.
- **Brand logo kit (`crates/anthology-app/assets/brand/`):** the brand assets, with `tools/check-house-rules` allowing `.svg`/`.png`/`.icns`/`.ico` under `crates/anthology-app/assets/`.
- **Pill sizing and zero displacement (fix for the pill bugs seen in the app).** `!med` drew with tighter side padding than other pills, and revealing a long token such as `@due(2026-12-05)` pushed the text after it right. Cause: `measure_box` sized a pill as `min(label + padding + margin, raw width)` while the revealed raw token was set in mono, a different width from the pill label. Now revealed task tokens, priorities and `#tag`s use `RunStyle::PillToken`, the pill label's own font, size and weight (`theme.rs` `font_for_style`), coloured by part (`shaper.rs` `pill_token_parts`: `@key(` and `)` in `syntax`, the value in `text-2`, `!high` in the new `warning` amber, `#tag` in `text-2`). So label width equals raw width, and every pill token gets one slot, `raw_w + 2 × (PILL_PADDING_X + PILL_MARGIN_X)` (`pill_footprint_width`), in both states. Inactive: the pill box spans the slot minus `PILL_MARGIN_X` each side, the label sits `PILL_PADDING_X` inside it (`pill_geometry`), so every pill has the same padding and neighbours are always `2 × PILL_MARGIN_X` apart plus the text between. Active: the raw text starts at `slot_x + PILL_MARGIN_X + PILL_PADDING_X`, where the label was (a leading inset on the token's first grapheme, `WrapUnit::lead`), with the matching trailing inset on its last grapheme. Caret stops and hits inside the raw token use the pill-font glyph positions, no stop is added and no byte offset moves; revealed pill tokens are never merged with neighbouring runs. DESIGN.md §3 Pills updated (the `@key(value)` wording).
- **Cancel removes `@done`.** `task.cancel` (⌥⌘↩, ⌥-click, `<Space>tc`) on `[x]` now also removes `@done(...)`, reusing the re-open removal (`push_done_removals`). SPEC "Editor task cancel" updated to say so.
- **Repeat-completion feedback.** Completing a repeating task (click, ⌘↩, `<Space>tt`) now returns `RepeatCompletion { checkbox, advanced, next }` with post-edit ranges. The view draws that checkbox as done for 600 ms, draws the advanced date pills in `accent` for the same 600 ms, and shows the toast `Done · next {date}` (`Done · N tasks advanced` for a batch) in the status bar for 2.5 s, after which the earlier status returns if nothing replaced it. Visual only: the buffer never holds `[x]`, there is no extra undo entry, and any later edit ends the animation (`CompletionFeedback` is keyed to an `EditStamp` of buffer generation and revision). DESIGN.md §3 has the new line.
- **Caret blink.** `CaretBlink` (`caret_blink.rs`): solid for 500 ms after any input, then 530 ms off / 530 ms on; hidden while the window or editor is unfocused; solid during IME composition; selections never blink. A GPUI timer task, rescheduled on every render for the next visibility change, only calls `notify`; it is dropped when nothing needs a timer (unfocused, composing). The layout is reused while buffer stamp, cursor and size are unchanged, so a blink repaint does not run layout. DESIGN.md §1 has the new line.
- **Done tasks are struck through, one line per visual line.** `LineBlockStyle` gains `is_done_task` and `task_text_start` (the checkbox end). For a done or cancelled task line, the layout computes `VisualLineLayout::strike = (x0, x1)` per visual line in `emit_visual_line`: from the first inked character after the checkbox to the end of the last inked character, crossing any pills (a pill's ink is its label span), never over the checkbox or the revealed `- [x]` prefix, never over trailing spaces; each wrapped line gets its own span. The view draws it once per visual line at the body text's strike height, done in `text-2`, cancelled in `text-3`, in both the rendered and the revealed state; per-run strikes are gone. Pill labels on those lines drop the `!high` colour and the repeat flash. Layout and widths do not change. DESIGN.md §3 has the two edits.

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
| `[x]` | `[ ]`, `@done` removed | `[-]`, `@done` removed |
| `[-]` | `[ ]`, `@done` removed | `[ ]`, `@done` removed |
| non-task line, fenced code, frontmatter | no-op | no-op |

```mermaid
flowchart TD
  T["Inline TaskToken / Priority in a task item, or Tag<br/>runs.rs collect_inline_decorations"] --> PS["push_pill_slot<br/>LogicalRun pill_slot = true"]
  PS --> REV{"reveal.is_inline_revealed(span)?"}
  REV -- no --> BOX["RunKind::InlineBox(TaskPill)"]
  REV -- yes --> RAW["RunKind::Text(PillToken)"]
  BOX --> W1["build_wrap_units: width = measure_box (slot),<br/>ink = centre raw-width span<br/>layout.rs"]
  RAW --> W2["build_wrap_units: pill-font glyph widths,<br/>first unit lead = (slot - raw)/2, last unit + trailing inset<br/>layout.rs"]
  W1 --> EMIT["emit_visual_line: x += lead; stops at glyph starts;<br/>strike span from inks after task_text_start"]
  W2 --> EMIT
  EMIT --> P1["inactive paint: pill_geometry(slot_x, slot_w)<br/>box = slot minus margins, label at padding<br/>editor_view.rs"]
  EMIT --> P2["active paint: shape_pill_token at run.x<br/>(= label x)"]
  EMIT --> P3["struck line: one strike quad (x0, x1)<br/>after text runs"]
  CO["coalesce_runs / emit merge"] -. "never merges a pill token" .-> RAW
```

```mermaid
stateDiagram-v2
  [*] --> SolidHold: CaretBlink::new
  SolidHold --> Off: 500 ms since last input
  Off --> On: 530 ms
  On --> Off: 530 ms
  SolidHold --> SolidHold: input / caret move / click / edit
  Off --> SolidHold: input
  On --> SolidHold: input
  SolidHold --> Hidden: set_focused(false)
  Off --> Hidden: set_focused(false)
  On --> Hidden: set_focused(false)
  Hidden --> SolidHold: set_focused(true)
  SolidHold --> Composing: set_composing(true)
  Off --> Composing: set_composing(true)
  On --> Composing: set_composing(true)
  Composing --> SolidHold: set_composing(false)
  Composing --> Hidden: set_focused(false)
```

`CaretBlink` (`caret_blink.rs`), state by event. Visibility: SolidHold, On and Composing show the caret; Off and Hidden do not.

| state | input | hold or phase elapses | unfocus | focus | composing on | composing off |
|---|---|---|---|---|---|---|
| SolidHold | SolidHold (restart) | Off | Hidden | ignored | Composing | ignored |
| Off | SolidHold | On | Hidden | ignored | Composing | ignored |
| On | SolidHold | Off | Hidden | ignored | Composing | ignored |
| Hidden | ignored (timestamp kept, still hidden) | ignored, no timer | ignored | SolidHold | flag set, still hidden | flag cleared |
| Composing | ignored | ignored, no timer | Hidden | ignored | ignored | SolidHold |

```mermaid
flowchart TD
  IN["click checkbox / ⌘↩ / Space tt<br/>run_task_command_at, run_command, on_key_down"] --> ETC["execute_task_command<br/>command_registry.rs"]
  ETC --> ADV{"open repeating task:<br/>advance()"}
  ADV -- "error" --> AB["status message, noop,<br/>no completions"]
  ADV -- ok --> PC["PendingCompletion<br/>checkbox, advanced edit starts, next placement"]
  ETC --> APPLY{"edits applied?"}
  APPLY -- no --> NOOP["noop"]
  APPLY -- yes --> RES["PendingCompletion::resolve<br/>shift ranges through sorted edits"]
  RES --> TOAST["repeat_completion_toast<br/>set_status_message"]
  RES --> FB["start_completion_feedback<br/>CompletionFeedback + Toast, editor_view.rs"]
  FB --> PAINT["prepaint: shows_done → checkbox Done look,<br/>flashes → accent pill"]
  FB --> TIMER["sync_animation_state<br/>timer to next deadline"]
  TIMER --> END{"now ≥ start + 600 ms<br/>or EditStamp changed?"}
  END -- yes --> CLR["feedback dropped, normal paint"]
  TIMER --> TEXP{"toast expired?"}
  TEXP -- "yes, status unchanged" --> RESTORE["restore previous status"]
```

## Decisions & Risks

- **No open owner decisions.**
- #112's `task_toggle_via_space_tt_and_shared_command_ignores_code_and_frontmatter` reached the frontmatter line with `j` from offset 0; this branch opens notes at the first body byte, so the test now puts the caret on the frontmatter line directly. The behaviour it checks is unchanged.
- The app has no toast surface yet, so the repeat-completion toast is the status-bar message, restored to the previous message after 2.5 s if nothing replaced it.
- The app does not colour overdue or today pills at all today, so on struck lines only the `!high` colour is dropped; `!high` pills still use `danger`, while the revealed `!high` text uses the new `warning` amber as DESIGN.md asks.
- Reveal on a task line is per token (the caret inside a token, or a selection over it), as before this change; DESIGN.md §3 describes revealing every token when the caret enters the line. The zero-displacement tests cover both a single token and all tokens at once (a line selection).
- The strike height is placed from the body font's baseline and ascent (`baseline - 0.3 × ascent`), not from a font strike metric GPUI exposes.
- The blink repaint reuses the layout (keyed on buffer generation and revision, cursor and size), but still re-prepaints the visible lines' shaped text; GPUI caches shaped lines, but this is not a caret-only layer.
- The last commit carries both the pill-font change and the per-line strike, because both rewrite the same wrap-unit code in `layout.rs`.
- Known non-blocking follow-ups from the previous review are left for later: ordered-list checkbox width, lazy blockquote x, SVG comment exemption, token drift, `too_many_arguments`.
- Real LaTeX rendering (`crates/anthology-math`) and incremental per-line layout with `ShapedLine` caching are separate follow-up PRs.

## Verified

All run on head `74678833`, after the last edit:

- `cargo fmt --all --check`: pass
- `cargo clippy --workspace --all-targets --locked -- -D warnings`: pass
- `cargo test -p anthology-layout -p anthology-app -p check-house-rules -p anthology-vim --locked`: pass. `anthology-app`: lib 8/8, `editor_prototype` 37/37, `layout_query` 4/4, `vim_integration` 16/16. `anthology-layout`: `layout_properties` 6/6, `reveal` 29/29. `anthology-vim`: `contract` 11/11, `engine` 18/18, `layout` 5/5, `lean_diff` 1 ignored (as on `main`). `check-house-rules`: lib 47/47, `commit_msg_cli` 5/5, `comparisons` 2/2, `house_rules` 11/11, `pr_check_cli` 6/6, `violations` 25/25.
- Gate 0 C5 `LayoutQuery` laws: `layout_query` (`check_layout` over rich Markdown at every caret stop and wrap width) and `layout_properties` pass with the new pill and strike layout.

| # | Criterion | Evidence |
|---|---|---|
| 1 | Every pill has the same padding and gap | `every_pill_box_spans_its_slot_minus_margins_with_the_label_at_uniform_padding` (shaper.rs); `adjacent_short_and_long_pills_have_uniform_padding_and_equal_gaps_in_both_states` (`!med`, `#a`, `@due(2026-12-05)`, `@every(2w)`, test shaper with pill font 7 px vs body 10 px) |
| 2 | Revealing never moves later text | `revealed_token_sits_where_the_label_was_with_equal_insets_and_never_moves_later_text`, `revealing_every_pill_on_a_task_line_at_once_never_moves_later_text`, `inactive_pill_slot_is_its_raw_pill_font_width_plus_two_insets` (reveal.rs, 6 task tokens on one line and 2 `#tag`s in a paragraph) |
| 3 | Caret and hits inside a revealed token map to its bytes, no extra stop | `caret_and_clicks_inside_a_revealed_raw_token_map_to_its_bytes`; `click_inside_task_pill_maps_proportionally_into_token_and_reveals_only_that_pill` still passes |
| 4 | Cancel removes `@done` | `cmd_alt_enter_cancelling_a_done_task_removes_its_done_token_in_one_undo_step`, `alt_clicking_a_done_task_cancels_it_and_removes_its_done_token_in_one_undo_step`, `cancelling_a_selection_of_open_and_done_tasks_leaves_no_done_token_in_one_undo_step` |
| 5 | Repeat completion feedback, buffer never `[x]`, one undo step | `completing_a_repeating_task_reports_its_checkbox_and_advanced_pills_and_toasts_next_date` (click and ⌘↩), `space_tt_on_a_repeating_task_reports_completion_feedback_without_writing_done`, `batch_completing_several_repeating_tasks_reports_each_with_shifted_ranges_and_one_toast`, `plain_completion_and_aborted_repeat_report_no_repeat_feedback`, `completion_feedback_holds_done_and_flash_for_600_ms_and_ends_on_any_later_edit`, `toast_restores_the_previous_status_only_after_it_expires_and_only_if_still_shown`, `repeat_completion_toast_names_the_next_date_for_one_task_and_a_count_for_many` |
| 6 | Caret blink state machine | `caret_blink.rs`: `caret_is_solid_for_the_hold_after_input_then_toggles_off_and_on`, `next_change_lands_exactly_on_each_visibility_flip`, `any_input_shows_the_caret_solid_and_restarts_the_cycle`, `unfocused_caret_is_hidden_and_needs_no_timer_until_focus_returns_solid`, `caret_stays_solid_during_composition_and_holds_after_it_ends`, `composition_does_not_override_an_unfocused_window` (injected `Instant`s, no wall clock) |
| 7 | Done and cancelled strike, colours, unchanged widths | `strike_is_one_span_per_visual_line_from_the_first_character_after_the_checkbox_to_the_last` (both states, pill last on the line, trailing spaces), `a_wrapped_struck_task_gets_one_strike_span_on_each_visual_line`, `done_and_cancelled_task_lines_are_marked_and_lay_out_exactly_like_open_ones`, `done_and_cancelled_lines_are_struck_with_their_own_text_colours_and_plain_pills`, `repeat_completion_keeps_the_task_line_unstruck` |
| 8 | Revealed token colours | `pill_token_parts_colour_key_syntax_value_priority_and_tag` |

- New layout tests fail on `878d25e`: with the earlier slot tests run against the `878d25e` layout source, 4 of them failed (text after a revealed token moved; slot widths wrong). The pill-font and strike tests need `RunStyle::PillToken`, `is_done_task` and `strike`, which do not exist on `878d25e`.
- Hand mutations, each caught by at least one failing test: cancel keeping `@done` (5 tests); completion ranges not shifted through earlier edits (batch test); caret blink starting on instead of off after the hold (5 blink tests); no leading inset before a revealed token (4 reveal tests); strike not limited to text after the checkbox (strike test); on the intermediate slot-filling geometry, a left-aligned label where it should have been centred (geometry test).
- Not checked: the app was not launched for this head, so the GPUI paint paths (pill boxes, multi-colour raw tokens, strike quads, checkbox and pill flash, caret blink timer, focus and activation subscriptions) were not seen on screen. The tests drive the layout, registry, feedback and blink logic those paths read.
- Independent review of this head: not yet done.
