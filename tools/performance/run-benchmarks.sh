#!/usr/bin/env bash
#
# Reproducible codegen benchmark for the native backend.
#
# Two things are measured:
#   A. COMPILE TIME  — how fast the compiler self-compiles Blaise.pas
#                      (--emit-asm), plus valgrind instruction counts
#                      (deterministic).
#   B. RUNTIME       — how fast the GENERATED CODE runs (bench_fib, bench_loop,
#                      bench_calls, bench_bytes compiled, then executed), and
#                      bench_bytes's phases beside the same work in Java
#                      (reference/BenchBytes.java), when java is installed.
#
# Runtime (B) is the number that reflects codegen QUALITY / optimisation.
# Compile time (A) is dominated by the shared front end (parse+semantic+ARC).
#
# Usage (from the project root):
#   tools/performance/run-benchmarks.sh            # runtime only (fast)
#   tools/performance/run-benchmarks.sh --full     # + compile-time + callgrind
#
# Requires: a current native-built compiler at compiler/target/blaise, and for
# --full: valgrind.  Append the printed numbers to tools/performance/results.txt.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"

BLAISE="compiler/target/blaise"
HERE="tools/performance"
UP=(--unit-path compiler/src/main/pascal
    --unit-path stdlib/src/main/pascal)
FULL=0
# shellcheck source=bench-lib.sh
. "$HERE/bench-lib.sh"
[ "${1:-}" = "--full" ] && FULL=1

[ -x "$BLAISE" ] || { echo "error: $BLAISE not found — build it first" >&2; exit 1; }

echo "=== host ==="
if [ -r /proc/cpuinfo ]; then
  echo "CPU:    $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs)"
else
  echo "CPU:    $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m)"
fi
echo "Kernel: $(uname -sr)"
echo "Commit: $(git rev-parse --short HEAD 2>/dev/null || echo '?')"
echo "Binary: $("$BLAISE" --help 2>/dev/null | head -1)"
echo

# best_of_3 <label> <command...>  — prints the min wall time of 3 runs.
# Bash's own time keyword, so GNU time (-f) is not needed (macOS lacks it).
best_of_3() {
  local label="$1"; shift
  local best="" t TIMEFORMAT=%R
  for _ in 1 2 3; do
    t=$( { time "$@" >/dev/null 2>&1; } 2>&1 )
    if [ -z "$best" ] || awk "BEGIN{exit !($t < $best)}"; then best="$t"; fi
  done
  printf '  %-34s %ss\n' "$label" "$best"
}

# ---- B. RUNTIME OF GENERATED CODE ------------------------------------------
echo "=== B. RUNTIME of generated code (best of 3) ==="
for prog in bench_fib bench_loop bench_calls bench_bytes; do
  "$BLAISE" --source "$HERE/$prog.pas" --output "/tmp/${prog}_native" "${UP[@]}" >/dev/null
  echo "  $prog output: $(/tmp/${prog}_native | tr '\n' ' ')"
  best_of_3 "$prog  native" "/tmp/${prog}_native"
done
echo

# bench_bytes: the output must match the values in its header comment, then
# each phase's best time, beside the JVM doing the same work.
BYTES_WANT="sum 3574314541 crc32 3366715940 inflate 33554432 "
BYTES_GOT="$(/tmp/bench_bytes_native | tr '\n' ' ')"
if [ "$BYTES_GOT" != "$BYTES_WANT" ]; then
  echo "error: bench_bytes printed '$BYTES_GOT', expected '$BYTES_WANT'" >&2
  exit 1
fi
echo "=== bench_bytes phases, 32 MB (best of 3, ms) ==="
printf '  %-8s %s\n' "blaise" "$(/tmp/bench_bytes_native --times 2>&1 >/dev/null)"
if command -v java >/dev/null 2>&1; then
  JAVA_GOT="$(java "$HERE/reference/BenchBytes.java" --times 2>/tmp/bench_bytes_java.err | tr '\n' ' ')"
  [ "$JAVA_GOT" = "$BYTES_WANT" ] || { echo "error: BenchBytes.java printed '$JAVA_GOT'" >&2; exit 1; }
  printf '  %-8s %s\n' "java" "$(cat /tmp/bench_bytes_java.err)"
else
  echo "  (java not installed: no reference timings)"
fi
echo

# ---- REFERENCE COMPARISON: the same work in Free Pascal and Java -----------
# The reference targets of docs/codegen-optimisation-design.adoc: each
# benchmark beside FPC at -O1 and -O2 (ahead-of-time, like Blaise) and the JVM
# with C1 only and with C1 followed by C2.  Blaise and FPC are timed as the
# whole process, best of 3; Java prints its best of 3 runs inside one process,
# after start-up, so JVM start-up and JIT warm-up are not counted.

REF_DIR="$(mktemp -d)"
trap 'rm -rf "$REF_DIR"' EXIT
HAVE_FPC=0; command -v fpc >/dev/null 2>&1 && HAVE_FPC=1
HAVE_JAVA=0; command -v java >/dev/null 2>&1 && HAVE_JAVA=1

echo "=== Reference comparison (ms; Blaise / reference: lower is better) ==="
[ "$HAVE_FPC" -eq 1 ] && echo "  FPC:  $(fpc -iV) ($(fpc -iTP))" || echo "  FPC:  not installed"
[ "$HAVE_JAVA" -eq 1 ] && echo "  Java: $(java -version 2>&1 | head -1)" || echo "  Java: not installed"
printf '  %-12s %7s %7s %7s %7s %7s %9s %9s %9s\n' benchmark blaise fpc-O1 fpc-O2 \
  java-C1 C1+C2 "vs fpc-O2" "vs C1" "vs C1+C2"
for prog in bench_fib bench_loop bench_calls; do
  want="$(want_of "$prog")"
  check_output "$prog (blaise)" "$(run_output /tmp/${prog}_native)" "$want"
  t_blaise="$(best_ms 3 "/tmp/${prog}_native")"

  t_fpc1="-"; t_fpc2="-"
  if [ "$HAVE_FPC" -eq 1 ]; then
    for o in 1 2; do
      exe="$REF_DIR/${prog}_fpc_O$o"
      fpc -O$o -FU"$REF_DIR" -o"$exe" "$HERE/reference/fpc/$prog.pp" >"$REF_DIR/fpc.log" 2>&1 \
        || { cat "$REF_DIR/fpc.log" >&2; exit 1; }
      check_output "$prog (fpc -O$o)" "$("$exe")" "$want"
      t="$(best_ms 3 "$exe")"
      [ "$o" -eq 1 ] && t_fpc1="$t" || t_fpc2="$t"
    done
  fi

  t_c1="-"; t_c2="-"
  if [ "$HAVE_JAVA" -eq 1 ]; then
    src="$HERE/reference/$(java_class_of "$prog").java"
    check_output "$prog (java C1)" \
      "$(java -XX:TieredStopAtLevel=1 "$src" --times 2>"$REF_DIR/c1.err")" "$want"
    t_c1="$(cat "$REF_DIR/c1.err")"
    check_output "$prog (java C1+C2)" "$(java "$src" --times 2>"$REF_DIR/c2.err")" "$want"
    t_c2="$(cat "$REF_DIR/c2.err")"
  fi

  printf '  %-12s %7s %7s %7s %7s %7s %9s %9s %9s\n' "$prog" "$t_blaise" "$t_fpc1" \
    "$t_fpc2" "$t_c1" "$t_c2" "$(ratio "$t_blaise" "$t_fpc2")" \
    "$(ratio "$t_blaise" "$t_c1")" "$(ratio "$t_blaise" "$t_c2")"
done
echo

[ "$FULL" -eq 1 ] || { echo "(run with --full for compile-time + instruction counts)"; exit 0; }

# ---- A. COMPILE TIME -------------------------------------------------------
echo "=== A. COMPILE TIME — self-compile of Blaise.pas (best of 3) ==="
SRC=(--source compiler/src/main/pascal/Blaise.pas)
best_of_3 "parse+semantic (--dump-ast)" "$BLAISE" "${SRC[@]}" "${UP[@]}" --dump-ast
best_of_3 "native codegen (--emit-asm)" "$BLAISE" "${SRC[@]}" "${UP[@]}" --emit-asm
echo

if command -v valgrind >/dev/null 2>&1; then
  echo "=== instruction counts (valgrind callgrind — ~3-4 min each) ==="
  for pair in "native:--emit-asm"; do
    name="${pair%%:*}"; flag="${pair##*:}"
    valgrind --tool=callgrind --callgrind-out-file="/tmp/cg_${name}.out" \
      "$BLAISE" "${SRC[@]}" "${UP[@]}" "$flag" >/dev/null 2>"/tmp/vg_${name}.log"
    ir=$(grep -oE 'I   refs:[ ,0-9]+' "/tmp/vg_${name}.log" | grep -oE '[0-9,]+' | tr -d ,)
    printf '  %-12s Ir = %s\n' "$name" "$ir"
  done
fi
