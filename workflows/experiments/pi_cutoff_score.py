"""Rational projection bounds, character exclusions and a sharper amplitude estimate."""

from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
from pi_grid_projection import seq, machin
from pi_salikhov_gcd import coefficients

R = 4096
D = 10**11
pi = Q(3141592653589793, 10**15)


def cos(x, r):
    return int(D * sum((-x * x) ** j / factorial(2 * j) for j in range(r + 1)))


cs = [cos(pi * min(k, 100 - k) / 50, 18) for k in range(100)]
v = [cos(pi * j / (2 * R), 8) + 1 for j in range(R)]
assert min(v) > 0
assert all(x > y for x, y in zip(v, v[1:]))
a, b = 0, D
while a + 1 < b:
    c = (a + b) // 2
    if 10 * c**R < D**R:
        a = c
    else:
        b = c
r = [D]
for j in range(R - 1):
    r.append((r[-1] * b + D - 1) // D)


@lru_cache(None)
def tail(t):
    frac = 5 * t * D * D
    num = 0
    for s in r:
        z = (frac - 1) // (53 * 99 * s)
        lo = 0
        hi = R
        while lo < hi:
            mid = (lo + hi) // 2
            if v[mid] > z:
                lo = mid + 1
            else:
                hi = mid
        num += lo
    return num


V = [
    (56, 17, 15, 10),
    (38, 26, 0, -1),
    (20, 27, 4, -13),
    (8, 24, 16, -10),
    (1, 6, 26, 3),
    (86, -157, 145, 160),
    (208, -201, 5, 146),
    (33, -14, -8, 9),
    (48, -3, 1, 0),
]


def cert(h, a, x):
    def score(y):
        return sum(
            c * cs[t % 100] for c, t in zip(x, [y, 25 - y, 2 * y, 25 - 2 * y])
        ) - 2 * sum(map(abs, x))

    S = 0
    for sign in (-1, 1):
        cand = []
        for T, width in zip((0, h, 10 * h), (10 * h, h, 10 * h)):
            for j in range(-13, 14):
                low, high = 11 * a - 99 * (j + 1), 11 * a + width - 99 * j
                if sign < 0:
                    low, high = -high, -low
                if high > 0 and low < 11 * 99:
                    cand.append((max(low, 0), score(T + j)))
        cand.sort()
        z = cand[0][1]
        assert cand[0][0] == 0
        S += z * R * R
        for t, y in cand[1:]:
            if y < z:
                S -= (z - y) * tail(t)
                z = y
    H = x[0] ** 2 + x[1] ** 2 + 2 * (x[2] ** 2 + x[3] ** 2)
    assert S > 0 and 1000 * S * S > 283 * H * (2 * R * R * D) ** 2
    return 2 * S * S / (H * (2 * R * R * D) ** 2)


for h, x in enumerate(V, 1):
    print(h, min(cert(h, a, x) for a in range(10 - h)), flush=True)


def fits_semicircle_test(q, h):
    points = sorted((0, q * h % 100, 10 * q * h % 100, 100))
    return max(b - a for a, b in zip(points, points[1:])) <= 50


assert [
    q
    for q in range(1, 100)
    if not any(fits_semicircle_test(q, h) for h in range(1, 10))
] == [20, 40, 60, 80]
# Floors of the moduli times one million from pi_cutoff_harmonics.py
for a, b, x, y in [
    (71449, 17391, 977878, 914668),
    (75868, 46156, 972869, 897035),
    (32250, 96317, 974702, 904419),
    (63247, 23771, 975179, 905227),
    (40878, 32716, 975071, 905246),
    (2841, 28869, 975922, 907889),
]:
    assert 2 * (a + 1) ** 2 + (b + 1) ** 2 < 14 * 10**9
    assert 2 * x * x + y * y > 26 * 10**11

D, root_low = 10**11, 2185169139621956


def chi(x):
    return ((108 * x - 2359989 * D) * x + 138304 * D**2) * x - 2048 * D**3


assert chi(root_low) < 0 < chi(root_low + 1)
for j, r in enumerate((-2048, 138304, -2359989)):
    for s in (-1, 1):
        a = []
        for t in range(1000, 1022):
            p = coefficients(t)
            h = (p[j] * 108) ** 2 * (t + 3)
            g = (p[3] * r) ** 2 * (t + j)
            a.append(Q([24, 24, 4][j], 100) * g + s * (h - g) * t * t)
        while a:
            assert a[0] >= 0
            a = [b - c for c, b in zip(a, a[1:])]
n = 2048
a, b = seq(n + 2)
scale = 10**12100
for j, (lo, hi) in enumerate(((101584, 101585), (195, 196), (99, 100))):
    if j:
        assert 21846 < b[n + j] / b[n + j - 1] < 21847
    for x in machin(scale):
        z = (a[n + j] + b[n + j] * Q(x, scale)) / b[n]
        assert (z < 0) == (j == 0)
        for u in (root_low, root_low + 1):
            E = z * z * Q(n + j, n) * Q(108 * u**3, 2048 * D**3) ** n
            assert lo**2 < 10**10 * E < hi**2
print("A OK")
