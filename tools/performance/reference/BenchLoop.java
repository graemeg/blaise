// Reference point for bench_loop.pas: a tight integer loop of 50 million
// iterations with two modulo operations by constants and no calls, on the
// JVM.  Blaise's Int is 64-bit, so every integer here is a long.
//
//   java [-XX:TieredStopAtLevel=1] tools/performance/reference/BenchLoop.java [--times]
//
// Prints 349999994, as bench_loop.pas does.  With --times, the best of three
// runs of the whole workload inside this process follows on stderr, in
// milliseconds: the JIT-compiled steady state, without JVM start-up.

public class BenchLoop {
    static final int ROUNDS = 3;

    static long run() {
        long acc = 0;
        for (long i = 1; i <= 50_000_000L; i++) {
            long j = i % 7;
            acc = acc + j * 3 - (i % 5);
        }
        return acc;
    }

    public static void main(String[] args) {
        boolean showTimes = args.length >= 1 && args[0].equals("--times");
        long best = Long.MAX_VALUE, result = 0;
        for (int r = 0; r < ROUNDS; r++) {
            long t0 = System.nanoTime();
            result = run();
            best = Math.min(best, System.nanoTime() - t0);
        }
        System.out.println(result);
        if (showTimes) {
            System.err.println(best / 1_000_000);
        }
    }
}
