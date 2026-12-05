// Reference point for bench_bytes.pas: the same buffer and the same three
// phases on the JVM, whose JIT compiles the plain loop (sum) with a register
// allocator, and whose CRC32 and Inflater are intrinsics or native zlib.
//
//   java tools/performance/reference/BenchBytes.java [--times]
//
// Prints the same lines as bench_bytes.pas (sum, crc32, inflate); with
// --times, each phase's best of three runs follows on stderr, in
// milliseconds.  The deflated input comes from java.util.zip.Deflater, so
// its size differs from Blaise's Deflate; the inflated output is the same.

import java.util.zip.CRC32;
import java.util.zip.Deflater;
import java.util.zip.Inflater;

public class BenchBytes {
    static final int BUF_SIZE = 32 * 1024 * 1024;
    static final int ROUNDS = 3;

    static byte[] makeBuffer() {
        byte[] b = new byte[BUF_SIZE];
        int seed = 2024;
        for (int i = 0; i < BUF_SIZE; i++) {
            if ((i & 1023) == 0) seed = seed * 1103515245 + 12345;
            b[i] = (byte) ('a' + Integer.remainderUnsigned((i >>> 3) ^ (seed >>> 16), 23));
        }
        return b;
    }

    static int sumBytes(byte[] p) {
        int a = 1, b = 0;
        for (int i = 0; i < p.length; i++) {
            a += p[i] & 0xff;
            b += a;
        }
        return a ^ b;
    }

    public static void main(String[] args) throws Exception {
        boolean showTimes = args.length >= 1 && args[0].equals("--times");
        byte[] data = makeBuffer();
        Deflater def = new Deflater();
        def.setInput(data);
        def.finish();
        byte[] packed = new byte[BUF_SIZE + 1024];
        int packedLen = 0;
        while (!def.finished()) packedLen += def.deflate(packed, packedLen, packed.length - packedLen);
        def.end();

        long bestSum = Long.MAX_VALUE, bestCrc = Long.MAX_VALUE, bestInflate = Long.MAX_VALUE;
        int sum = 0;
        long crc = 0;
        byte[] out = new byte[BUF_SIZE];
        int outLen = 0;
        for (int r = 0; r < ROUNDS; r++) {
            long t0 = System.nanoTime();
            sum = sumBytes(data);
            bestSum = Math.min(bestSum, System.nanoTime() - t0);

            t0 = System.nanoTime();
            CRC32 c = new CRC32();
            c.update(data);
            crc = c.getValue();
            bestCrc = Math.min(bestCrc, System.nanoTime() - t0);

            t0 = System.nanoTime();
            Inflater inf = new Inflater();
            inf.setInput(packed, 0, packedLen);
            outLen = 0;
            while (!inf.finished()) outLen += inf.inflate(out, outLen, out.length - outLen);
            inf.end();
            bestInflate = Math.min(bestInflate, System.nanoTime() - t0);
        }
        if (!java.util.Arrays.equals(out, data)) {
            System.out.println("inflate: output differs from the input");
            System.exit(1);
        }
        System.out.println("sum " + Integer.toUnsignedString(sum));
        System.out.println("crc32 " + crc);
        System.out.println("inflate " + outLen);
        if (showTimes)
            System.err.printf("sum %d ms, crc32 %d ms, inflate %d ms%n",
                bestSum / 1_000_000, bestCrc / 1_000_000, bestInflate / 1_000_000);
    }
}
