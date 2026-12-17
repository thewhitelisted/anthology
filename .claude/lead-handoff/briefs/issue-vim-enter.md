With Vim on, pressing Enter after `:` (for example `:w`) inserts a new line in the note instead of running the command.

Cause: gpui dispatches key bindings before key-down listeners. `editor_view.rs` binds `enter`, `tab` and `backspace` to editor actions (`on_enter` and friends), and those handlers edit the buffer directly, so `on_key_down`, which routes these keys to the Vim engine in CommandLine, Search, Insert and Replace modes (`VimHost::should_route_to_vim_key_down`), never sees them. The same likely breaks Backspace and Tab on the command line and in search, and keeps Insert-mode Enter, Tab and Backspace out of Vim's dot-repeat record.

Pre-existing on main, not introduced by #138. Engine tests pass because they drive the engine directly; no test covers the app's key path. Fix: the action handlers hand the key to Vim whenever Vim would take it, with a test that goes through the binding path.
