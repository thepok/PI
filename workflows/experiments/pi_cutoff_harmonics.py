"""Exact amplitude inequalities and rotation tests. Optional gmpy2 via --fast."""

from pi_grid_projection import cutoffs, machin
from salikhov_mod5_support_20260906 import linear_2adic as recurrence
from math import isqrt, factorial
from collections import Counter
import sys
from pi_salikhov_gcd import coefficients
from fractions import Fraction as Q

if "--fast" in sys.argv:
    from gmpy2 import mpq

    recurrence.Q = mpq

D, root_low = 10**7, 218516913962


def chi(x, D=D):
    return ((108 * x - 2359989 * D) * x + 138304 * D**2) * x - 2048 * D**3


assert chi(root_low) < 0 < chi(root_low + 1)
for j, r in enumerate((-2048, 138304, -2359989)):
    for s in (-1, 1):
        a = []
        for t in range(1, 23):
            p = coefficients(t)
            h = (p[j] * 108) ** 2 * (t + 3)
            g = (p[3] * r) ** 2 * (t + j)
            a.append(g + s * (h - g) * t * t)
        while a:
            assert a[0] >= 0
            a = [b - c for c, b in zip(a, a[1:])]
n = 1024
a, b = recurrence.seq(n + 2)
scale = 10**6070
for j, (lo, hi) in enumerate(((9270, 9280), (286, 287), (8, 9))):
    if j:
        assert 21800 < b[n + j] / b[n + j - 1] < 21900
    for x in machin(scale):
        z = (a[n + j] + b[n + j] * Q(x, scale)) / b[n]
        assert z > 0
        for u in (root_low, root_low + 1):
            E = z * z * Q(n + j, n) * Q(108 * u**3, 2048 * D**3) ** n
            assert lo**2 < 10**6 * E < hi**2

D = 10**20


def cosine(j):
    t = Q(314159265358979323846 * min(j, 100 - j), 50 * D)
    return int((D * sum((-t * t) ** a / factorial(2 * a) for a in range(21))) // 1)


cos = [cosine(j) for j in range(100)]


def moduli(V, N):
    counts = Counter(V[N : 2 * N])
    for q in (1, 2):
        x = sum(
            w * z * cos[q * (a - b) % 100]
            for a, w in counts.items()
            for b, z in counts.items()
        )
        f = isqrt((x - 10 * N * N) * 10**12 // (D * N * N))
        assert f == isqrt((x + 10 * N * N) * 10**12 // (D * N * N))
        yield f


def check():
    end = 4281
    a, b = recurrence.seq(end)
    m = list(cutoffs(end))
    precision = max(6100, m[-1] + 20)
    Q = 10**precision
    lo, hi = machin(Q)
    z = 3 * Q + sum(10 ** (precision - i * i) for i in range(2, isqrt(precision) + 1))
    sample, control = [], []
    for x, y, d in zip(a, b, m):
        v = -x / y
        sample.append(int(v.numerator * 10**d // v.denominator % 100))
        den = 10 ** (precision - d)
        base = v.numerator * Q // v.denominator + z
        val = (base - lo) // den
        assert (base - hi) // den == val == (base + 2 - lo) // den
        control.append(int(val % 100))

    assert precision == 25150
    expected = {
        64: (71449, 17391, 28, 977878, 914668, 9),
        128: (75868, 46156, 65, 972869, 897035, 19),
        256: (32250, 96317, 127, 974702, 904419, 28),
        512: (63247, 23771, 261, 975179, 905227, 68),
        1024: (40878, 32716, 537, 975071, 905246, 134),
        2048: (2841, 28869, 1021, 975922, 907889, 257),
    }
    for N, target in expected.items():
        row = []
        for stream in (sample, control):
            row.extend(moduli(stream, N))
            row.append(
                sum(
                    (stream[i] % 10 >= 5) != (stream[i + 185] % 10 >= 5)
                    for i in range(N, 2 * N)
                )
            )
        print(N, *row)
        assert tuple(row) == target


if __name__ == "__main__":
    check()
