"""Exact cutoff words. Optional gmpy2 for speed with --fast."""
from math import isqrt
import sys
from pi_grid_projection import cutoffs, machin
from salikhov_mod5_support_20260906 import linear_2adic as recurrence


def counts(values, N):
    bits = [int(x % 10 >= 5) for x in values]
    out = []
    for seq, M in ((bits, 2), (values, 100)):
        k = 1
        while M**k < N:
            k += 1
        assert len(seq) >= 2*N+k-1
        out.append(len({tuple(seq[n:n+k]) for n in range(N, 2*N)}))
    return out


def cutoff_samples(end, digits=2, min_precision=6100):
    """Last digits at each rational cutoff, with the rounded square-marker control."""
    modulus = 10**digits
    a, b = recurrence.seq(end)
    m = list(cutoffs(end))
    precision = max(min_precision, m[-1]+20)
    Q = 10**precision
    lo, hi = machin(Q)
    z = 3*Q+sum(10**(precision-i*i) for i in range(2, isqrt(precision)+1))
    sample, control = [], []
    for x, y, d in zip(a, b, m):
        v = -x/y
        sample.append(int(v.numerator*10**d//v.denominator % modulus))
        den = 10**(precision-d)
        base = v.numerator*Q//v.denominator + z
        val = (base-lo)//den
        assert (base-hi)//den == val == (base+2-lo)//den
        control.append(int(val % modulus))
    return sample, control, precision


def check(limit):
    end = 2*limit + limit.bit_length()
    sample, control, precision = cutoff_samples(end)
    print("precision", precision)
    expected = {
        64: (41, 48, 26, 17), 128: (72, 128, 40, 51),
        256: (169, 249, 58, 64), 512: (324, 503, 76, 82),
        1024: (645, 977, 132, 80), 2048: (1281, 1865, 179, 79),
    }
    N = 64
    while N <= limit:
        row = tuple(counts(sample, N) + counts(control, N))
        print(N, *row)
        assert row == expected[N]
        N *= 2


if __name__ == "__main__":
    if "--fast" in sys.argv:
        from gmpy2 import mpq
        recurrence.Q = mpq
    check(2048 if "--extended" in sys.argv else 512)
