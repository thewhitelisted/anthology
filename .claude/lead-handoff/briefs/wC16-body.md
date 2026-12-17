## What & Why

First of three stacked Track C PRs: the app skeleton on a vault read from disk. `cargo run -p anthology-app -- <folder>` opens that folder as the vault, `-- <file>` opens its parent with the file in a tab, and no argument keeps the scratch note. The scan sits behind `VaultSource` and lists through `is_listed`, the watcher's `is_hidden` plus "not a symlink", so `.gitignore` is never read.
Each pane has its own tab strip in a transparent title bar, ⌘\ splits right, and dirty tabs show a dot in place of ×. Two views of one note share one buffer and undo history through `NoteView`; caret, selection, goal column and scroll stay per view. Every editor path that edits catches up with the other views first, and a source guard in `tests/note_views.rs` fails any path that edits through the note's state, by method or by passing it mutably, before catching up.
⌘W and `:q` close the active tab through `Workspace::closing_tab`; the close button and ⌘Q go through `Workspace::closing_window`, which asks that guard of every tab. The status bar shows vault · "No snapshots yet" · `Ln, Col` · "Live preview", plus the Vim mode when Vim is on.

## Decisions & Risks

Owner rulings of 2026-12-15 and 2026-12-16 are built as ruled. Closing an unsaved tab is allowed while another tab holds that note and refused on its last one, with "Unsaved changes. Save with ⌘S" with Vim off and the `:w` / `:q!` wording with Vim on; a conflicted tab always refuses. The close button refuses while any tab in the window is unsaved or conflicted, and ⌘Q while any tab in any window is, focusing the first such tab with the usual notice; the prompt is #144. Closing the last window quits.
A launch file passes `vault::is_text_file` (valid UTF-8, no NUL in the first 8000 bytes) or opens its folder with "Can't open <name> because it isn't a text file". The column counts grapheme clusters from 1. Notices stay in the status bar (#140) and word count stays out (#141).
The catch-up guard treats `set_enabled` and `drag` as caret-only callees; their bodies change only caret, selection, shape and status. Risks: quitting from the Dock, logout, restart and shutdown do not pass through `Quit` and are unguarded (#149). Title-bar dragging uses AppKit's native band (#143). Other views' IME marked ranges are not carried through edits. Enter in Vim's command line still inserts a newline (#142).

## Verified

`cargo test --workspace`, clippy with `-D warnings` and `cargo fmt --check` pass. New tests cover the fixture listing, launch resolution, the text-file check at bytes 0, 7999 and 8000, every workspace transition and close-guard case, carrying caret, goal column and scroll through other views' edits, the grapheme column, shared undo and Vim edit delivery; each was shown to fail on a hand mutation.
`tests/window_close.rs` drives a gpui `TestAppContext`: the close button and ⌘Q refuse unsaved, split, Vim and conflict cases and focus the tab. Moving the catch-up after `enter` in `on_enter`, or after `.execute(` in `run_command`, now fails the guard; the old guard passed the first. Each guard rule fails its own synthetic case when disabled.
Ran the app on the fixture vault with Vim off and on: split, typing, ⌘W refusals and wording, the column on accented and CJK text, a PNG launch. The close button and ⌘Q refusals are tested in `TestAppContext` only, not run in the app.
