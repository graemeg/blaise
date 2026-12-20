// Reference point for bench_calls.pas: 50 million calls of two tiny leaf
// functions (a clamp and a mix), the shape inlining targets, on the JVM.
// Blaise's Int is 64-bit, so every integer here is a long.
//
//   java [-XX:TieredStopAtLevel=1] tools/performance/reference/BenchCalls.java [--times]
//
// Prints 99950000000, as bench_calls.pas does.  With --times, the best of
// three runs of the whole workload inside this process follows on stderr, in
// milliseconds: the JIT-compiled steady state, without JVM start-up.

public class BenchCalls {
    static final int ROUNDS = 3;

    static long clamp(long v, long lo, long hi) {
        if (v < lo) {
            return lo;
        }
        if (v > hi) {
            return hi;
        }
        return v;
    }

    static long mix(long a, long b) {
        return clamp(a + b, 0, 4000) + clamp(a - b, -50, 50);
    }

    static long run(long n) {
        long result = 0;
        for (long i = 0; i <= n - 1; i++) {
            result = result + mix(i % 2000, (n - i) % 2000);
        }
        return result;
    }

    public static void main(String[] args) {
        boolean showTimes = args.length >= 1 && args[0].equals("--times");
        long best = Long.MAX_VALUE, result = 0;
        for (int r = 0; r < ROUNDS; r++) {
            long t0 = System.nanoTime();
            result = run(50_000_000L);
            best = Math.min(best, System.nanoTime() - t0);
        }
        System.out.println(result);
        if (showTimes) {
            System.err.println(best / 1_000_000);
        }
    }
}
