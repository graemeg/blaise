# Shared helpers for run-benchmarks.sh and compare-releases.sh.  Sourced, not
# run; needs bash (both scripts are bash scripts, also on macOS's bash 3.2).

# want_of <benchmark> — the output every build of it must print.  bench_bytes
# prints three lines; they are joined with single spaces here.
want_of() {
  case "$1" in
    bench_fib)   echo "114057740" ;;
    bench_loop)  echo "349999994" ;;
    bench_calls) echo "99950000000" ;;
    bench_bytes) echo "sum 3574314541 crc32 3366715940 inflate 33554432" ;;
  esac
}

# java_class_of <benchmark> — the Java reference's class (and file) name.
java_class_of() {
  case "$1" in
    bench_fib)   echo BenchFib ;;
    bench_loop)  echo BenchLoop ;;
    bench_calls) echo BenchCalls ;;
    bench_bytes) echo BenchBytes ;;
  esac
}

# run_output <command...> — the command's stdout, lines joined by spaces.
run_output() {
  "$@" | tr '\n' ' ' | sed 's/ *$//'
}

# best_ms <runs> <command...> — the min wall time of <runs> runs of the whole
# process, in whole milliseconds.
best_ms() {
  local runs="$1"; shift
  local best="" t TIMEFORMAT=%3R
  for _ in $(seq "$runs"); do
    t=$( { time "$@" >/dev/null 2>&1; } 2>&1 )
    if [ -z "$best" ] || awk "BEGIN{exit !($t < $best)}"; then best="$t"; fi
  done
  awk "BEGIN{printf \"%d\", $best * 1000 + 0.5}"
}

# ratio <ms> <reference ms> — the first time as a multiple of the second, or
# '-' when there is no reference figure.
ratio() {
  case "$2" in
    ''|-|0) echo "-" ;;
    *) awk "BEGIN{printf \"%.2fx\", $1 / $2}" ;;
  esac
}

# check_output <label> <got> <want> — stop on a wrong result, so a codegen bug
# cannot pass for a speed difference.
check_output() {
  if [ "$2" != "$3" ]; then
    echo "error: $1 printed '$2', expected '$3'" >&2
    exit 1
  fi
}
