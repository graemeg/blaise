// Reference point for bench_fib.pas: naive recursive Fib(34), twenty times,
// on the JVM.  Blaise's Int is 64-bit, so every integer here is a long.
//
//   java [-XX:TieredStopAtLevel=1] tools/performance/reference/BenchFib.java [--times]
//
// Prints 114057740, as bench_fib.pas does.  With --times, the best of three
// runs of the whole workload inside this process follows on stderr, in
// milliseconds: the JIT-compiled steady state, without JVM start-up.

public class BenchFib {
    static final int ROUNDS = 3;

    static long fib(long n) {
        if (n < 2) {
            return n;
        }
        return fib(n - 1) + fib(n - 2);
    }

    static long run() {
        long sum = 0;
        for (int i = 1; i <= 20; i++) {
            sum += fib(34);
        }
        return sum;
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
