"""Exact certificates for the finite ranks and interval sums in 20261229-three-rows.md.

Run python -B workflows/experiments/pi_three_rows.py without -O. No third-party packages.
"""

from fractions import Fraction as Q
from math import comb, isqrt

P = 65537
I = 256
K = 64


def coeffs(k, e, t):
    """Coefficients of (25-D)^u (800-56D+D^2)^v in increasing powers of D."""
    u, v = k + e + t, 2 * k + e
    a = [1]
    for b in [[25, -1]] * u + [[800, -56, 1]] * v:
        c = [0] * (len(a) + len(b) - 1)
        for j, x in enumerate(a):
            for l, y in enumerate(b):
                c[j + l] = (c[j + l] + x * y) % P
        a = c
    return a


def imaginary(f):
    return (f(-1 + 2 * I) - f(-1 - 2 * I)) * pow(2 * I, -1, P) % P


def functionals(k, e, t):
    """Logarithm coefficient in units of 1/D and imaginary rational primitive."""
    a = coeffs(k, e, t)
    d = 3 * k + 1 + 2 * e
    H = {d - j: c for j, c in enumerate(a)}
    A = 0
    # d/dX (X/D^j) = (1-2j)/D^j + 50j/D^(j+1).
    for j in range(d - 1, 0, -1):
        c = H.get(j + 1, 0) * pow(50 * j, -1, P) % P
        A += c * imaginary(lambda x: x * pow(25 - x * x, -j, P))
        H[j] = (H.get(j, 0) + (2 * j - 1) * c) % P
    # Directly integrate each nonnegative power D^j = (25-X^2)^j.
    for j in range(len(a) - d):
        for l in range(j + 1):
            c = H[-j] * comb(j, l) * 25 ** (j - l) * (-1) ** l
            A += c * pow(2 * l + 1, -1, P) * imaginary(lambda x: pow(x, 2 * l + 1, P))
    return H.get(1, 0) % P, A % P


def check():
    assert __debug__ and all(P % j for j in range(2, isqrt(P) + 1))
    assert (I * I + 1) % P == 0
    for e in [0, 1]:
        p1 = p2 = 1
        for k in range(K):
            a, b = functionals(k, e, 0)
            c, d = functionals(k, e, 1)
            assert a and (a * d - b * c) % P, (k, e)
            p1 = p1 * a % P
            p2 = p2 * (a * d - b * c) % P
        print("e, products of first entries and determinants:", e, p1, p2)

    # Elementary interval bounds for logs, using 2 sum t^(2i+1)/(2i+1).
    def ln_bounds(x):
        t = Q(x - 1, x + 1)
        lo = 2 * sum(t ** (2 * i + 1) / (2 * i + 1) for i in range(128))
        return lo, lo + 2 * t**257 / (257 * (1 - t * t))

    l, u = ln_bounds(10)
    assert Q(434294, 10**6) < 1 / u < 1 / l < Q(434295, 10**6)
    a, b = ln_bounds(2)
    assert Q(301029, 10**6) < a / u < b / l < Q(301031, 10**6)

    def mass(x, y):
        return sum(1 / (k + x) - 1 / (k + y) for k in range(int(x == 0), K))

    j = mass(Q(0), Q(1, 4)) + mass(Q(2, 3), Q(3, 4))
    assert Q(25054, 10**5) < j / u < j / l < Q(25056, 10**5)
    h = mass(Q(1, 2), Q(2, 3))
    assert Q(27910, 10**5) < h / u < h / l < Q(27912, 10**5)
    print("All checks passed.")


if __name__ == "__main__":
    check()
