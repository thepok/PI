"""Three overlapping pairs, digit projections and certified controls. Optional gmpy2 via --fast."""

from fractions import Fraction as Q
from math import factorial, isqrt
from itertools import product, combinations
from bisect import bisect_left
from collections import Counter
import sys
from pi_cutoff_words import cutoff_samples, recurrence


def pair_certificate():
    D = 10**10

    def cosine(t):
        x = Q(3141592653589793 * min(t, 100 - t), 50 * 10**15)
        return int(D * sum((-x * x) ** j / factorial(2 * j) for j in range(19))) - 2

    cs = [cosine(t) for t in range(100)]
    for h, k in enumerate([5, 9, 13, 16, 15, -17, -12, -6, -1], 1):
        scores = []
        for a in range(10 - h):

            def G(t):
                return sum(
                    w * cs[(t // 10**i - 11 * a - k) % 100]
                    for i, w in enumerate((1, 5, 4))
                )

            T = [
                sum((x + a) * 10**i for i, x in enumerate(u))
                for u in product((0, h), repeat=4)
                if all(x * y == 0 for x, y in zip(u, u[1:]))
            ]
            assert 50 * min(G(t + j) for t in T for j in range(-11, 12)) > 10 * D
            scores.append(
                sum(
                    (2 if R == 5 else 1)
                    * min(G(t + s * j) for j in range(R + 1) for t in T)
                    for s in (-1, 1)
                    for R in (5, 11)
                )
            )
        print(h, min(scores) / (60 * D))
        assert 15 * min(scores) > 60 * D


def digit_certificate():
    R, D = 1024, 10**9
    a, b = 0, D
    while a + 1 < b:
        c = (a + b) // 2
        if 10 * c**R < D**R:
            a = c
        else:
            b = c
    r = [D]
    for i in range(R):
        r.append((r[-1] * a) // D)

    def cosine(i):
        t = Q(3141592653589793 * i, 2 * R * 10**15)
        return int(D * sum((-t * t) ** j / factorial(2 * j) for j in range(9)))

    v = [cosine(i) for i in range(R + 1)]
    lo = sorted(x * max(0, y - 1) for x in r[1:] for y in v[1:])
    hi = sorted((x + 2 * R) * (y + 1) for x in r[:-1] for y in v[:-1])

    def tail(A, k, t):
        return R**2 - bisect_left(A, (20 * t * D * D + 9 * k - 1) // (9 * k))

    def score(a, b, j):
        T = [sum(x * 10**i for i, x in enumerate(u)) for u in product((a, b), repeat=6)]
        C = {
            d: max(sum((t + d) // 10**i % 10 % 3 == j for i in range(6)) for t in T)
            for d in range(-12, 13)
        }

        def m(u):
            return max(C[(2 * a - u) // 18], C[(2 * b - u) // 18])

        s = [0] * 72
        for sign in (-1, 1):
            prev = 0
            for t in range(96):
                now = m(sign * (2 * t + 1))
                if now != prev:
                    for i in range(72):
                        count = (
                            tail(hi, i + 141, t) if now > prev else tail(lo, i + 140, t)
                        )
                        s[i] += (now - prev) * count
                prev = now
        return max(s)

    res = [
        (min(score(a, b, j) for j in range(3) if j not in (a % 3, b % 3)), a, b)
        for a, b in combinations(range(10), 2)
    ]
    n, a, b = max(res)
    print(n, a, b, n / (2 * R * R), 0.5 - n / (8 * R * R))

    assert (n, a, b) == (3183898, 1, 8) and 25 * n < 38 * (2 * R * R)


D = 10**20


def cosine(t):
    x = Q(314159265358979323846 * min(t, 100 - t), 50 * D)
    return int(D * sum((-x * x) ** j / factorial(2 * j) for j in range(21)))


cs = [cosine(t) for t in range(100)]


def pair_norm(words):
    counts = Counter()
    for word in words:
        for i, w in enumerate((1, 5, 4)):
            counts[word // 10**i % 100] += w
    t = sum(counts.values())
    x = sum(
        c * d * cs[(i - j) % 100] for i, c in counts.items() for j, d in counts.items()
    )
    # Bounds for the squared modulus times D*t*t.
    return x - 10 * t * t, x + 10 * t * t, D * t * t


def paired(words):
    x, y, z = pair_norm(words)
    val = isqrt(x * 10**12 // z)
    assert val == isqrt(y * 10**12 // z)
    hits = []
    for i in range(len(words) - 1):
        a, b, d = pair_norm(words[i : i + 2])
        assert (2500 * a <= d) == (2500 * b <= d)
        if 2500 * b <= d:
            hits.append(i)
    return val, hits


def projections(words):
    row = []
    for start, length in ((2, 2), (2, 3), (13, 1), (0, 6)):
        c = Counter(
            w // 10**j % 10 % 3 for w in words for j in range(start, start + length)
        )
        t = length * len(words)
        row.append(
            isqrt(10**12 * (3 * sum(v * v for v in c.values()) - t * t) // 2) // t
        )
    return row


def run():
    pair_certificate()
    digit_certificate()
    if "--fast" in sys.argv:
        from gmpy2 import mpq

        recurrence.Q = mpq
    sample, control, prec = cutoff_samples(4095, 14, 24135)
    assert prec == 24135
    table = {
        64: (86996, 27063, 15625, 92108, 832278),
        128: (99052, 117274, 118224, 78999, 865235),
        256: (91171, 73183, 121282, 66645, 844735),
        512: (99211, 101418, 128787, 98880, 848633),
        1024: (112911, 115056, 111563, 108497, 844727),
        2048: (107365, 97113, 75938, 102440, 849978),
    }
    for i, (N, target) in enumerate(table.items()):
        x = sample[N : 2 * N]
        y = control[N : 2 * N]
        v, hits = paired(x)
        ref, control_hits = paired(y)
        row = (*projections(x), min(projections(y)))
        print(N, v, len(hits), ref, *row)
        assert row == target
        assert v == [25768, 65444, 31711, 19006, 46162, 8400][i]
        assert ref == [994973, 994797, 994692, 996915, 996061, 996655][i]
        assert len(hits) == [0, 0, 0, 0, 2, 7][i] and not control_hits
        if N == 1024:
            assert N + hits[0] == 1063 and [w % 10000 for w in sample[1063:1065]] == [
                508,
                1684,
            ]


if __name__ == "__main__":
    run()
