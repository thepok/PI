"""Check the nine digit-gap projections with rational arithmetic."""

if not __debug__:
    raise SystemExit("Run with assertions enabled")

from fractions import Fraction as Q
from math import factorial

pi0 = Q(3141592653589793, 10**15)


def cospi(x):
    y = pi0 * x
    assert abs(x) <= 1
    return sum((-y * y) ** j / factorial(2 * j) for j in range(11))


T = Q(6284, 10**5)
L = Q(976, 1000)
assert T * T * Q(53, 5) ** 2 * Q(99, 100) / (8 * Q(2302, 1000)) < 1 - L
assert Q(3142, 1000) ** 22 / factorial(22) + Q(1, 10**15) < Q(1, 10**9)
for h, angle in enumerate([16, 33, 49, 66, 82, -60, -40, -20, 0], 1):
    f = Q(angle, 180)
    d = Q(10 * h, 99)
    base = L * cospi(f - d / 50) - T * d
    alt = L * cospi(Q(h, 11)) * cospi(Q(h, 9) - f)
    assert min(base, alt) - T / 2 - Q(4, 10**9) > Q(10065, 100000)
assert Q(10065, 100000) - Q(27, 10) * Q(216, 10**6) > Q(1, 10)

print("PASS: all nine projection inequalities imply a lower bound above 0.10")
