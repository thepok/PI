"""Exact joint collision counts for two parity streams and the square-marker control."""

from collections import Counter
from math import isqrt
from pi_grid_projection import seq, cutoffs, machin, ratios

f = ratios()
F, K = sum(f), 6244
Q = 10**K
lo, hi = machin(Q)
marker = 3 * Q + sum(10 ** (K - i * i) for i in range(2, 1 + isqrt(K)))
a, b = seq(1040)
y = [-x / z for x, z in zip(a, b)]
raw = [v.numerator * Q // v.denominator for v in y]
m = list(cutoffs(1040))
targets = ((1260, 4590, 17406, 67184), (2742, 10562, 41156, 160976))
for d, target in zip((0, marker - lo), targets):

    def channel(n, parity):
        v = sum(f[i] * (raw[n + i] + d) for i in range(parity, 7, 2))
        err = (2 + hi - lo) * sum(map(abs, f))
        den = F * 10 ** (K - m[n] - 3)
        s = 6 * v // den
        assert s == 6 * (v - err) // den == 6 * (v + err) // den
        return s % 60000

    C = [(channel(n, 0), channel(n, 1)) for n in range(1032)]

    def word(n, j):
        return tuple(
            tuple(
                (v // 10 ** (3 - j) + (t if i == 0 else 0)) // 3 % 2
                for i, v in enumerate(C[n + 2 * t])
            )
            for t in range(3)
        )

    words = [word(n, j) for n in range(1024) for j in range(4)]
    for N in range(64, 513):
        T = sum(v * v for v in Counter(words[4 * N : 8 * N]).values())
        assert (T**8 * 2**45 < (4 * N) ** 16) == (d == 0)
        if N & (N - 1) == 0:
            print(N, T)
            assert T == target[N.bit_length() - 7]
