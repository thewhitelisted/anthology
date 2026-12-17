Completing a repeating task in the editor (checkbox click, `⌘↩`, `<Space>tt`) advances its dates in place and the line stays open, so the user gets little sense that the task was completed. The current feedback (PR #111, DESIGN.md §3) is not yet satisfying:

- the checkbox shows done for about 600 ms, then returns to open
- the advanced date pills flash `accent` once
- a toast says `Done · next {date}` (`Done · N tasks advanced` for a batch)

Decide on a completion experience that reads clearly as "done, next occurrence scheduled", then update DESIGN.md §3 and the implementation. Constraints: the buffer never holds `[x]` for a repeating task, completion stays one undo step, and the line's layout does not shift.
