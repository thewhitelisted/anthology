#!/bin/bash
DIR="$(dirname "$0")"
MIN_FREE="${HEAVY_MIN_FREE:-30}"
MIN_FREE3="${HEAVY_MIN_FREE3:-50}"
free_pct() { memory_pressure 2>/dev/null | awk -F': ' '/free percentage/ {sub("%","",$2); print $2}'; }
claim() {
  local lock="$1" owner
  if mkdir "$lock" 2>/dev/null; then echo $$ > "$lock/pid"; return 0; fi
  owner=$(cat "$lock/pid" 2>/dev/null)
  if [ -n "$owner" ] && ! kill -0 "$owner" 2>/dev/null; then rm -rf "$lock"; fi
  return 1
}
while :; do
  if claim "$DIR/heavy.lock"; then LOCK="$DIR/heavy.lock"; break; fi
  f=$(free_pct)
  if [ -n "$f" ] && [ "$f" -ge "$MIN_FREE" ] && claim "$DIR/heavy.lock2"; then LOCK="$DIR/heavy.lock2"; break; fi
  if [ -n "$f" ] && [ "$f" -ge "$MIN_FREE3" ] && claim "$DIR/heavy.lock3"; then LOCK="$DIR/heavy.lock3"; break; fi
  sleep 5
done
trap 'rm -rf "$LOCK"' EXIT
"$@"
