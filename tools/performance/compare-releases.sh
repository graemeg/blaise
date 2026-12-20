#!/usr/bin/env bash
#
# Compare the generated code of two Blaise compilers on the same benchmarks,
# to catch a performance regression before a release is tagged.
#
# The OLD compiler is a release archived under releases/vX.Y.Z/ (the newest
# one by default).  It builds the benchmarks against the stdlib of its own
# release, taken from the git tag of the same name, because a newer stdlib may
# use what the older compiler cannot compile.  The NEW compiler is
# compiler/target/blaise with the stdlib of the working tree.
#
# Both build the same benchmark sources (tools/performance/bench_*.pas), and
# every binary must print its expected output.  Each runtime figure is the
# best of 5 runs of the whole process; bench_bytes also reports its phases.
# A runtime figure is a REGRESSION when the new time is more than THRESHOLD
# percent slower and at least 3 ms slower than the old one; a figure that
# moved less than that is noise and gets no verdict.  Compile time and
# binary size are reported, but do not fail the comparison.
#
# Usage (from anywhere in the repository):
#   tools/performance/compare-releases.sh [--old DIR] [--new BLAISE]
#                                         [--threshold PERCENT]
#
#   --old DIR        an archived release, e.g. releases/v0.16.2 (default: the
#                    newest releases/vX.Y.Z without a suffix)
#   --new BLAISE     the compiler to measure (default: compiler/target/blaise)
#   --threshold PCT  slow-down allowed before a figure is a regression
#                    (default: 10)
#
# Exit status: 0 when no figure regressed, 1 when one did, 2 on a usage or
# build error.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
HERE="tools/performance"
# shellcheck source=bench-lib.sh
. "$HERE/bench-lib.sh"

OLD_DIR=""
NEW_BLAISE="compiler/target/blaise"
THRESHOLD=10
RUNS=5
MIN_DELTA_MS=3

while [ $# -gt 0 ]; do
  case "$1" in
    --old) OLD_DIR="${2:?--old needs a directory}"; shift 2 ;;
    --new) NEW_BLAISE="${2:?--new needs a compiler}"; shift 2 ;;
    --threshold) THRESHOLD="${2:?--threshold needs a percentage}"; shift 2 ;;
    *) echo "error: unknown option '$1'" >&2; exit 2 ;;
  esac
done

if [ -z "$OLD_DIR" ]; then
  OLD_DIR="$(ls -d releases/v*/ 2>/dev/null | sed 's#/$##' \
    | grep -E '/v[0-9]+\.[0-9]+\.[0-9]+$' | sort -V | tail -1 || true)"
  [ -n "$OLD_DIR" ] || { echo "error: no releases/vX.Y.Z directory found" >&2; exit 2; }
fi
OLD_DIR="${OLD_DIR%/}"
OLD_BLAISE="$OLD_DIR/blaise"
OLD_TAG="$(basename "$OLD_DIR")"
[ -x "$OLD_BLAISE" ] || { echo "error: $OLD_BLAISE not found" >&2; exit 2; }
[ -x "$NEW_BLAISE" ] || { echo "error: $NEW_BLAISE not found — build it first" >&2; exit 2; }
git rev-parse -q --verify "refs/tags/$OLD_TAG" >/dev/null \
  || { echo "error: no git tag $OLD_TAG for the stdlib of $OLD_DIR" >&2; exit 2; }

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/old-src" "$WORK/old" "$WORK/new"
git archive "$OLD_TAG" stdlib/src/main/pascal | tar -x -C "$WORK/old-src"
OLD_UP=(--unit-path "$WORK/old-src/stdlib/src/main/pascal")
NEW_UP=(--unit-path compiler/src/main/pascal --unit-path stdlib/src/main/pascal)

PROGS="bench_fib bench_loop bench_calls bench_bytes"

# build <old|new> <benchmark> — compile into $WORK/<side>/; false on failure.
build() {
  local side="$1" prog="$2"
  if [ "$side" = old ]; then
    "$OLD_BLAISE" --source "$HERE/$prog.pas" --output "$WORK/old/$prog" \
      "${OLD_UP[@]}" --unit-cache "$WORK/old/cache" >"$WORK/old/$prog.log" 2>&1
  else
    "$NEW_BLAISE" --source "$HERE/$prog.pas" --output "$WORK/new/$prog" \
      "${NEW_UP[@]}" --unit-cache "$WORK/new/cache" >"$WORK/new/$prog.log" 2>&1
  fi
}

# file_size <path> — size in bytes (BSD and GNU stat differ).
file_size() {
  stat -f %z "$1" 2>/dev/null || stat -c %s "$1"
}

REGRESSIONS=0

# row <label> <old> <new> <fail-on-regression: 1|0> [worse-word better-word]
# — one line of the table.  A size row passes "larger smaller".
row() {
  local label="$1" old="$2" new="$3" gate="$4" worse="${5:-slower}" better="${6:-faster}"
  local change verdict=""
  if [ "$old" = "-" ] || [ "$new" = "-" ]; then
    printf '  %-26s %9s %9s %9s\n' "$label" "$old" "$new" "-"
    return
  fi
  change="$(awk "BEGIN{ if ($old == 0) print \"-\"; else printf \"%+.1f%%\", ($new - $old) * 100 / $old }")"
  if awk "BEGIN{exit !($new > $old * (1 + $THRESHOLD / 100) && $new - $old >= $MIN_DELTA_MS)}"; then
    if [ "$gate" -eq 1 ]; then
      verdict="REGRESSION"
      REGRESSIONS=$((REGRESSIONS + 1))
    else
      verdict="($worse)"
    fi
  elif awk "BEGIN{exit !($new * (1 + $THRESHOLD / 100) < $old && $old - $new >= $MIN_DELTA_MS)}"; then
    verdict="$better"
  fi
  printf '  %-26s %9s %9s %9s  %s\n' "$label" "$old" "$new" "$change" "$verdict"
}

echo "=== Blaise release comparison ==="
echo "  host:      $(sysctl -n machdep.cpu.brand_string 2>/dev/null \
  || grep -m1 'model name' /proc/cpuinfo 2>/dev/null | cut -d: -f2 | xargs \
  || uname -m), $(uname -sr)"
echo "  old:       $OLD_BLAISE  ($("$OLD_BLAISE" --help 2>/dev/null | head -1))"
echo "  new:       $NEW_BLAISE  ($("$NEW_BLAISE" --help 2>/dev/null | head -1)), commit $(git rev-parse --short HEAD)"
echo "  rule:      REGRESSION = more than ${THRESHOLD}% and ${MIN_DELTA_MS} ms slower; best of $RUNS runs"
echo

# Build everything once (this also fills each compiler's RTL and unit caches),
# and check every binary's output.
OLD_OK=""
for prog in $PROGS; do
  build new "$prog" || { cat "$WORK/new/$prog.log" >&2; echo "error: new compiler failed on $prog" >&2; exit 2; }
  check_output "$prog (new)" "$(run_output "$WORK/new/$prog")" "$(want_of "$prog")"
  if build old "$prog"; then
    check_output "$prog (old)" "$(run_output "$WORK/old/$prog")" "$(want_of "$prog")"
    OLD_OK="$OLD_OK $prog "
  else
    echo "  note: $OLD_TAG cannot build $prog ($(tail -1 "$WORK/old/$prog.log")); reported as '-'"
  fi
done

old_built() { case "$OLD_OK" in *" $1 "*) return 0 ;; esac; return 1; }

printf '  %-26s %9s %9s %9s\n' "Runtime (ms)" "$OLD_TAG" "new" "change"
for prog in $PROGS; do
  t_new="$(best_ms "$RUNS" "$WORK/new/$prog")"
  t_old="-"
  old_built "$prog" && t_old="$(best_ms "$RUNS" "$WORK/old/$prog")"
  row "$prog" "$t_old" "$t_new" 1
done

# bench_bytes phases: "sum 8 ms, crc32 2 ms, inflate 114 ms" on stderr.
phase_ms() {
  sed -E "s/.*$2 ([0-9]+) ms.*/\\1/" <<<"$1"
}
P_NEW="$("$WORK/new/bench_bytes" --times 2>&1 >/dev/null)"
P_OLD=""
old_built bench_bytes && P_OLD="$("$WORK/old/bench_bytes" --times 2>&1 >/dev/null)"
for phase in sum crc32 inflate; do
  o="-"
  [ -n "$P_OLD" ] && o="$(phase_ms "$P_OLD" "$phase")"
  row "bench_bytes $phase" "$o" "$(phase_ms "$P_NEW" "$phase")" 1
done
echo

# Compile time: all four benchmarks, warm caches, best of 3.  Informational:
# the two compilers build different stdlib sources.
compile_all() {
  local side="$1" prog
  for prog in $PROGS; do
    [ "$side" = old ] && ! old_built "$prog" && continue
    build "$side" "$prog"
  done
}
printf '  %-26s %9s %9s %9s\n' "Compile time (ms)" "$OLD_TAG" "new" "change"
row "all benchmarks (warm)" "$(best_ms 3 compile_all old)" "$(best_ms 3 compile_all new)" 0
echo

printf '  %-26s %9s %9s %9s\n' "Binary size (bytes)" "$OLD_TAG" "new" "change"
for prog in $PROGS; do
  s_old="-"
  old_built "$prog" && s_old="$(file_size "$WORK/old/$prog")"
  row "$prog" "$s_old" "$(file_size "$WORK/new/$prog")" 0 larger smaller
done
echo

if [ "$REGRESSIONS" -gt 0 ]; then
  echo "RESULT: $REGRESSIONS runtime regression(s) against $OLD_TAG"
  exit 1
fi
echo "RESULT: no runtime regression against $OLD_TAG"
