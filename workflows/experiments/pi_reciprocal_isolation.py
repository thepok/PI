"""Check reciprocal digit separation in a decimal cylinder containing pi."""

from collections import Counter
from fractions import Fraction
from itertools import product


PLACES = 24
C = 3141592653589793238462643
DEPTH = 20


def atan_bounds(d):
    """Alternating sums of 24 and 25 terms for atan(1/d)."""
    lower = sum(Fraction((-1) ** i, (2 * i + 1) * d ** (2 * i + 1))
                for i in range(24))
    return lower, lower + Fraction(1, 49 * d**49)


def check_pi_cylinder():
    a = Fraction(1, 5)
    for _ in range(2):
        a = 2 * a / (1 - a * a)
    b = Fraction(1, 239)
    assert (a - b) / (1 + a * b) == 1
    a_lo, a_hi = atan_bounds(5)
    b_lo, b_hi = atan_bounds(239)
    lo = 16 * a_lo - 4 * b_hi
    hi = 16 * a_hi - 4 * b_lo
    assert C < lo * 10**PLACES < hi * 10**PLACES < C + 1
    assert 10**PLACES * (2 * C + 1) < C**2


def first_empty_level(g, h, d):
    p = g * 10 ** (2 * PLACES + d)
    q = h * C**2
    increments = {p * a - q * b
                  for a, b in product((-1, 0, 1), repeat=2)}
    states = {p - q}
    for i in range(DEPTH + 1):
        states = {r for r in states if 8 * abs(r) <= p + q}
        if not states:
            return i
        if i < DEPTH:
            states = {10 * r + step for r in states for step in increments}
    raise AssertionError((g, h, d, states))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the cylinder checks are active.")
    check_pi_cylinder()
    levels = Counter(first_empty_level(g, h, d)
                     for g, h, d in product(range(1, 10), range(1, 10), range(3)))
    assert sum(levels.values()) == 243
    print("Certified the 24-place cylinder containing pi.")
    print("First empty level and number of triples")
    for level, count in sorted(levels.items()):
        print(level, count)


if __name__ == "__main__":
    main()
