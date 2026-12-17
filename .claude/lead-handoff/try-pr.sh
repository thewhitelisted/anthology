#!/bin/bash
set -euo pipefail
usage() { echo "usage: try-pr.sh <pr-number|branch|main> [file-or-folder] [--vim]"; exit 2; }
[ $# -ge 1 ] || usage
REF="$1"; shift
OPEN=""; VIM=0
for a in "$@"; do
  case "$a" in
    --vim) VIM=1 ;;
    *) OPEN="$a" ;;
  esac
done
REPO=/Users/christopherlee/Documents/projects/anthology
S=/private/tmp/claude-501/s/421203994506/scratchpad
WT="$S/owner-test"
TARGET="$S/owner-test-target"
if [ ! -d "$WT" ]; then git -C "$REPO" worktree add --detach "$WT" origin/main; fi
git -C "$WT" fetch -q origin
if [[ "$REF" =~ ^[0-9]+$ ]]; then
  SHA=$(gh pr view "$REF" --repo thewhitelisted/anthology --json headRefOid -q .headRefOid)
  git -C "$WT" fetch -q origin "pull/$REF/head"
elif [ "$REF" = main ]; then
  SHA=$(git -C "$WT" rev-parse origin/main)
else
  git -C "$WT" fetch -q origin "$REF"
  SHA=$(git -C "$WT" rev-parse FETCH_HEAD)
fi
git -C "$WT" reset -q --hard
git -C "$WT" clean -qfd tests/fixtures
git -C "$WT" checkout -q --detach "$SHA"
echo "checked out $(git -C "$WT" log --oneline -1)"
if [ -z "$OPEN" ]; then
  if [ -f "$WT/tests/fixtures/vault/Welcome.md" ]; then OPEN=tests/fixtures/vault/Welcome.md; else OPEN=tests/fixtures/showcase.md; fi
fi
echo "building (release)..."
( cd "$WT" && CARGO_TARGET_DIR="$TARGET" "$REPO/.claude/lead-handoff/heavy.sh" cargo build --release -q -p anthology-app )
PIDF="$S/owner-test.pid"
if [ -f "$PIDF" ] && kill -0 "$(cat "$PIDF")" 2>/dev/null; then kill "$(cat "$PIDF")"; fi
LOG="$S/owner-test-run.log"
if [ "$VIM" = 1 ]; then
  H="$S/owner-test-home"
  mkdir -p "$H/Library/Application Support/Anthology"
  printf '[vim]\nenabled = true\n' > "$H/Library/Application Support/Anthology/config.toml"
  cd "$WT"; HOME="$H" nohup "$TARGET/release/anthology-app" "$OPEN" > "$LOG" 2>&1 &
  echo $! > "$PIDF"
else
  cd "$WT"; nohup "$TARGET/release/anthology-app" "$OPEN" > "$LOG" 2>&1 &
  echo $! > "$PIDF"
fi
echo "opened $OPEN$([ "$VIM" = 1 ] && echo ' with Vim on')"
