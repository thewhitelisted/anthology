# #138 light re-review (2a2c5f9): APPROVE, two items to fold into the next round

N-a (fix): the N3 guard test splits editor_view.rs on "\n    fn ", so a `pub fn` or `pub(crate) fn` edit path is glued onto the previous fn and escapes the check (a probe `pub fn` calling backspace_with_edits + notify_edited with no catch-up passed, count stayed 14). Make the split match any visibility prefix, and also flag any fn that calls an `*_with_edits` method without catching up first. Show the probe now fails.
N-b (fix): ⌘W skips the conflict-banner check that `:q` does. Route the conflict check through the same close guard so ⌘W and `:q` refuse identically on a conflict, with the conflict message.
N-c: covered by the owner's NUL-byte ruling.
