#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/lean"
audit="$lean/Audit.lean"
allowed_axioms="propext Classical.choice Quot.sound"
allowlist="Strata.bounded_calendar_walk Strata.bounded_every_date_round_trips"
allowlist_reason="bounded native_decide checks of the calendar, tracked in #34"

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
  local report="$1" msg theorem bad outside a bounded_axioms="" status=0
  while IFS= read -r msg; do
    case " $allowlist " in
      *" $(theorem_of "$msg") "*) bounded_axioms="$bounded_axioms$(extra_axioms "$msg")" ;;
    esac
  done <<< "$report"
  while IFS= read -r msg; do
    [ -z "$msg" ] && continue
    theorem="$(theorem_of "$msg")"
    bad="$(extra_axioms "$msg")"
    [ -z "$bad" ] && continue
    case " $allowlist " in
      *" $theorem "*) echo "allowed: $theorem uses$bad ($allowlist_reason)"; continue ;;
    esac
    outside=""
    for a in $bad; do
      case " $bounded_axioms " in
        *" $a "*) ;;
        *) outside="$outside $a" ;;
      esac
    done
    if [ -z "$outside" ]; then
      echo "bounded: $theorem depends on the allowlisted checks"
    else
      echo "FAIL: $theorem uses$outside"
      status=1
    fi
  done <<< "$report"
  return "$status"
}

self_test() {
  local dir out verdicts status=0
  dir="$(mktemp -d)"
  cat > "$dir/AuditSelfTest.lean" <<'EOF'
import StrataModel

namespace AuditSelfTest

theorem extra_native : 2 + 2 = 4 := by native_decide

axiom extra_axiom : 1 = 2

theorem uses_extra_axiom : 1 = 2 := extra_axiom

theorem depends_on_calendar : Strata.ofDays (Strata.toDays Strata.minDate) = Strata.minDate :=
  Strata.bounded_calendar_walk.1

theorem plain : 1 + 1 = 2 := rfl

end AuditSelfTest

#print axioms Strata.bounded_calendar_walk
#print axioms Strata.bounded_every_date_round_trips
#print axioms AuditSelfTest.extra_native
#print axioms AuditSelfTest.uses_extra_axiom
#print axioms AuditSelfTest.depends_on_calendar
#print axioms AuditSelfTest.plain
EOF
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
  expect "bounded: AuditSelfTest.depends_on_calendar depends on the allowlisted checks"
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
  echo "self-test: extra native_decide fails, extra axiom fails, calendar dependent is bounded"
}

sources=("$lean"/StrataModel/*.lean "$lean"/StrataParse/*.lean "$lean"/StrataWatch/*.lean "$lean"/StrataAgenda/*.lean)

if [ "${1:-}" = "--write" ]; then
  {
    echo "import StrataModel"
    echo "import StrataParse"
    echo "import StrataWatch"
    echo "import StrataAgenda"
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
  bounded="$(printf '%s\n' "$verdicts" | grep -c '^bounded:' || true)"
  echo "$count theorems audited; $bounded depend only on the allowlisted bounded checks; none uses any other axiom beyond $allowed_axioms"
fi
exit "$status"
