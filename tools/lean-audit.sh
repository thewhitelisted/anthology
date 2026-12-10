#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/lean"
audit="$lean/Audit.lean"
allowed_axioms="propext Classical.choice Quot.sound"

declared() {
  awk '
    FNR == 1 { depth = 0; prefix = "" }
    /^namespace / {
      depth++; kind[depth] = "ns"; name[depth] = $2
      prefix = (prefix == "" ? $2 : prefix "." $2)
      next
    }
    /^(noncomputable )?section/ { depth++; kind[depth] = "sec"; next }
    /^mutual$/ { depth++; kind[depth] = "sec"; next }
    /^end( |$)/ {
      if (depth > 0) {
        if (kind[depth] == "ns") {
          n = split(name[depth], parts, ".")
          m = split(prefix, all, ".")
          prefix = ""
          for (i = 1; i <= m - n; i++) prefix = (prefix == "" ? all[i] : prefix "." all[i])
        }
        depth--
      }
      next
    }
    /^(@\[[^]]*\] )?(protected )?theorem / {
      line = $0
      sub(/^@\[[^]]*\] /, "", line)
      sub(/^protected /, "", line)
      split(line, words, " ")
      print (prefix == "" ? words[2] : prefix "." words[2])
    }
  ' "$@" | LC_ALL=C sort
}

join_messages() {
  awk '
    /^'"'"'/ { if (msg != "") print msg; msg = $0; next }
    { msg = msg " " $0 }
    END { if (msg != "") print msg }
  '
}

theorem_of() {
  printf '%s' "$1" | sed -n "s/^'\\([^']*\\)'.*/\\1/p"
}

extra_axioms() {
  local a
  for a in $(printf '%s' "$1" | sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p' | tr -d ' ' | tr ',' ' '); do
    case " $allowed_axioms " in
      *" $a "*) ;;
      *) printf ' %s' "$a" ;;
    esac
  done
}

check_report() {
  local report="$1" msg theorem bad status=0
  while IFS= read -r msg; do
    [ -z "$msg" ] && continue
    theorem="$(theorem_of "$msg")"
    bad="$(extra_axioms "$msg")"
    [ -z "$bad" ] && continue
    echo "FAIL: $theorem uses$bad"
    status=1
  done <<< "$report"
  return "$status"
}

self_test() {
  local dir out verdicts status=0
  dir="$(mktemp -d)"
  cat > "$dir/AuditSelfTest.lean" <<'EOF'
import AnthologyModel

namespace AuditSelfTest

theorem extra_native : 2 + 2 = 4 := by native_decide

axiom extra_axiom : 1 = 2

theorem uses_extra_axiom : 1 = 2 := extra_axiom

theorem uses_sorry : 1 = 2 := by sorry

theorem depends_on_calendar : Anthology.ofDays (Anthology.toDays Anthology.minDate) = Anthology.minDate :=
  Anthology.ofDays_toDays Anthology.minDate (by decide +kernel)

theorem plain : 1 + 1 = 2 := rfl

end AuditSelfTest

EOF
  printf '#print axioms %s\n' \
    Anthology.ofDays_toDays Anthology.toDays_strict_mono Anthology.ofDays_succ \
    AuditSelfTest.extra_native AuditSelfTest.uses_extra_axiom AuditSelfTest.uses_sorry \
    AuditSelfTest.depends_on_calendar AuditSelfTest.plain >> "$dir/AuditSelfTest.lean"
  printf 'theorem a : True := trivial\n' > "$dir/Declared.lean"
  out="$(cd "$lean" && lake env lean "$dir/AuditSelfTest.lean" 2>&1 | join_messages)"
  verdicts="$(check_report "$out" || true)"
  expect() {
    if ! printf '%s\n' "$verdicts" | grep -qx "$1"; then
      echo "self-test: expected '$1'" >&2
      status=1
    fi
  }
  expect "FAIL: AuditSelfTest.extra_native uses AuditSelfTest.extra_native._native.native_decide.ax_1_1"
  expect "FAIL: AuditSelfTest.uses_extra_axiom uses AuditSelfTest.extra_axiom"
  expect "FAIL: AuditSelfTest.uses_sorry uses sorryAx"
  if printf '%s\n' "$verdicts" | grep -q "AuditSelfTest.depends_on_calendar"; then
    echo "self-test: calendar dependent theorem was flagged" >&2
    status=1
  fi
  if printf '%s\n' "$verdicts" | grep -q "AuditSelfTest.plain"; then
    echo "self-test: plain theorem was flagged" >&2
    status=1
  fi
  if check_report "$out" > /dev/null; then
    echo "self-test: a report with an extra axiom passed" >&2
    status=1
  fi
  if [ "$(declared "$dir/Declared.lean")" = "" ]; then
    echo "self-test: the declared-theorem scan found nothing" >&2
    status=1
  fi
  rm -rf "$dir"
  if [ "$status" -ne 0 ]; then
    printf '%s\n' "$verdicts" >&2
    return 1
  fi
  echo "self-test: native_decide fails, extra axiom fails, sorry fails, calendar dependent is clean"
}

skipped=" Audit $(sed -n 's/^root = "\(.*\)"$/\1/p' "$lean/lakefile.toml" | tr '\n' ' ') "
suites=()
for path in "$lean"/*/ "$lean"/*.lean; do
  suite="$(basename "$path" .lean)"
  case "$skipped" in *" $suite "*) continue ;; esac
  skipped="$skipped$suite "
  suites+=("$suite")
done
sources=()
while IFS= read -r file; do
  sources+=("$file")
done < <(for suite in "${suites[@]}"; do
  find "$lean" -name .lake -prune -o \( -path "$lean/$suite.lean" -o -path "$lean/$suite/*.lean" \) -print
done | LC_ALL=C sort)

if [ "${1:-}" = "--write" ]; then
  {
    printf 'import %s\n' "${suites[@]}"
    echo
    declared "${sources[@]}" | sed 's/^/#print axioms /'
  } > "$audit"
  echo "wrote $audit"
  exit 0
fi

listed="$(sed -n 's/^#print axioms //p' "$audit" | LC_ALL=C sort)"
if [ "$(declared "${sources[@]}")" != "$listed" ]; then
  echo "lean/Audit.lean does not list exactly the declared theorems; run tools/lean-audit.sh --write" >&2
  diff <(declared "${sources[@]}") <(echo "$listed") >&2 || true
  exit 1
fi

cd "$lean"
lake build >/dev/null
output="$(lake env lean Audit.lean 2>&1)"
report="$(printf '%s\n' "$output" | join_messages)"

count="$(printf '%s\n' "$report" | grep -c "^'" || true)"
expected="$(echo "$listed" | grep -c . || true)"
if [ "$count" != "$expected" ]; then
  echo "expected $expected axiom reports, got $count" >&2
  printf '%s\n' "$output" >&2
  exit 1
fi

status=0
verdicts="$(check_report "$report")" || status=1
printf '%s\n' "$verdicts" | grep -v '^$' || true
self_test || status=1

if [ "$status" -eq 0 ]; then
  echo "$count theorems audited; 0 allowlisted exceptions; none uses any axiom beyond $allowed_axioms"
fi
exit "$status"
