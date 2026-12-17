- **Pill sizing and zero displacement (fix for the pill bugs seen in the app).** `!med` drew with tighter side padding than other pills, and revealing a long token such as `@due(2026-12-05)` pushed the text after it right. Cause: `measure_box` sized a pill as `min(label + padding + margin, raw width)` while the revealed raw token was set in mono, a different width from the pill label. Now revealed task tokens, priorities and `#tag`s use `RunStyle::PillToken`, the pill label's own font, size and weight (`theme.rs` `font_for_style`), coloured by part (`shaper.rs` `pill_token_parts`: `@key(` and `)` in `syntax`, the value in `text-2`, `!high` in the new `warning` amber, `#tag` in `text-2`). So label width equals raw width, and every pill token gets one slot, `raw_w + 2 × (PILL_PADDING_X + PILL_MARGIN_X)` (`pill_footprint_width`), in both states. Inactive: the pill box spans the slot minus `PILL_MARGIN_X` each side, the label sits `PILL_PADDING_X` inside it (`pill_geometry`), so every pill has the same padding and neighbours are always `2 × PILL_MARGIN_X` apart plus the text between. Active: the raw text starts at `slot_x + PILL_MARGIN_X + PILL_PADDING_X`, where the label was (a leading inset on the token's first grapheme, `WrapUnit::lead`), with the matching trailing inset on its last grapheme. Caret stops and hits inside the raw token use the pill-font glyph positions, no stop is added and no byte offset moves; revealed pill tokens are never merged with neighbouring runs. DESIGN.md §3 Pills updated (the `@key(value)` wording).
- **Cancel removes `@done`.** `task.cancel` (⌥⌘↩, ⌥-click, `<Space>tc`) on `[x]` now also removes `@done(...)`, reusing the re-open removal (`push_done_removals`). SPEC "Editor task cancel" updated to say so.
- **Repeat-completion feedback.** Completing a repeating task (click, ⌘↩, `<Space>tt`) now returns `RepeatCompletion { checkbox, advanced, next }` with post-edit ranges. The view draws that checkbox as done for 600 ms, draws the advanced date pills in `accent` for the same 600 ms, and shows the toast `Done · next {date}` (`Done · N tasks advanced` for a batch) in the status bar for 2.5 s, after which the earlier status returns if nothing replaced it. Visual only: the buffer never holds `[x]`, there is no extra undo entry, and any later edit ends the animation (`CompletionFeedback` is keyed to an `EditStamp` of buffer generation and revision). DESIGN.md §3 has the new line.
- **Caret blink.** `CaretBlink` (`caret_blink.rs`): solid for 500 ms after any input, then 530 ms off / 530 ms on; hidden while the window or editor is unfocused; solid during IME composition; selections never blink. A GPUI timer task, rescheduled on every render for the next visibility change, only calls `notify`; it is dropped when nothing needs a timer (unfocused, composing). The layout is reused while buffer stamp, cursor and size are unchanged, so a blink repaint does not run layout. DESIGN.md §1 has the new line.
- **Done tasks are struck through, one line per visual line.** `LineBlockStyle` gains `is_done_task` and `task_text_start` (the checkbox end). For a done or cancelled task line, the layout computes `VisualLineLayout::strike = (x0, x1)` per visual line in `emit_visual_line`: from the first inked character after the checkbox to the end of the last inked character, crossing any pills (a pill's ink is its label span), never over the checkbox or the revealed `- [x]` prefix, never over trailing spaces; each wrapped line gets its own span. The view draws it once per visual line at the body text's strike height, done in `text-2`, cancelled in `text-3`, in both the rendered and the revealed state; per-run strikes are gone. Pill labels on those lines drop the `!high` colour and the repeat flash. Layout and widths do not change. DESIGN.md §3 has the two edits.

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
