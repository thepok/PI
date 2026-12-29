"""Exact finite rank certificates for digit windows. Run with Python 3.10+."""

from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt
from pi_grid_rigidity import machin

P = 1_000_003


def digits(base, length, reciprocal=False):
    """Fractional digits, certified by a common floor for both endpoints."""
    scale = 10 ** (length + 32)
    lo, hi = machin(scale)
    unit = base**length
    if reciprocal:
        a, b = unit * scale // hi, unit * scale // lo
    else:
        a, b = unit * lo // scale, unit * hi // scale
    assert a == b
    out = []
    for _ in range(length):
        a, digit = divmod(a, base)
        out.append(digit)
    return out[::-1]


def rank(rows):
    """A nonzero minor over F_P certifies the same lower bound over C."""
    pivots = {}
    for row in rows:
        for i, x in enumerate(row):
            if x == 0:
                continue
            if i not in pivots:
                inv = pow(x, -1, P)
                pivots[i] = [y * inv % P for y in row[i:]]
                break
            for j, y in enumerate(pivots[i], start=i):
                row[j] = (row[j] - x * y) % P
    return len(pivots)


def common_order(u, s):
    """Certify the least common recurrence order by two full-rank tests."""
    n = len(u)
    t = (s * n + s) // (s + 1)
    for width in (n - t + 1, n - t):
        rows = (
            [pow(2, a * i, P) * d % P for a in range(s) for d in u[i : i + width]]
            for i in range(t)
        )
        assert rank(rows) == min(t, s * width)
    return t


def quadratic(u, width):
    exponents = sorted({a + b for a in (0, 1, 3) for b in (0, 1, 3)})
    offsets = list(combinations_with_replacement(range(width), 2))
    size = len(exponents) * len(offsets)
    assert size + width - 1 <= len(u)
    rows = (
        [
            pow(2, a * i, P) * u[i + j] * u[i + k] % P
            for a in exponents
            for j, k in offsets
        ]
        for i in range(size)
    )
    counts = Counter(tuple(u[i : i + width]) for i in range(size))
    # Each fixed nonzero word gives at most one direction per exponent.
    upper = sum(min(len(exponents), m) for word, m in counts.items() if any(word))
    lower = rank(rows)
    assert lower == upper
    return lower, size


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that verification is enabled.")
    assert all(P % i for i in range(2, isqrt(P) + 1))
    for n in (96, 144, 240):
        for name, base, reciprocal in (
            ("pi", 10, False),
            ("1/pi", 10, True),
            ("pi base 9", 9, False),
            ("pi base 2", 2, False),
        ):
            u = digits(base, n, reciprocal)
            orders = [common_order(u, s) for s in range(1, 5)]
            print(n, name, "orders", orders)
            if n == 96:
                r, size = quadratic(u, 5)
                assert r == (86 if base == 2 else 90)
                print("quadratic", r, "/", size)
