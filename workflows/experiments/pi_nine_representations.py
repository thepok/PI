"""Certify both decimal patterns on both parities for all 18 shifts."""

import re
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled")
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

N = 240000
S = 10**N


def arc(q, n):
    def split(l, r):
        if r - l == 1:
            return 1, 2 * l + 1
        t = (l + r) // 2
        a, b = split(l, t)
        c, d = split(t, r)
        e = a * d * q ** (2 * (r - t))
        f = c * b
        return (e + f if (t - l) % 2 == 0 else e - f), b * d

    a, b = split(0, n)
    return a * S // (b * q ** (2 * n - 1))


P = 16 * arc(5, 3 * N // 4) - 4 * arc(239, N // 4)
for h in (1, -1, 2, -2, 5, -5):
    for r in (0, 3, 6):
        base = 9 * P + (8 + r) * h * S
        pad = 9 * 41 + 9 * abs(h) * 10**10
        x, y = sorted((base + sign * pad) // (9 * h * 10**13) for sign in (-1, 1))
        assert x == y
        st = str(x % 10 ** (N - 13)).zfill(N - 13)
        for digit in "90":
            pattern = f"(?=({digit * 2}[0-8]{digit * 2}[0-3]))"
            assert {
                a.start() % 2 for a in re.finditer(pattern, st) if a.start() >= 3
            } == {0, 1}
print("PASS: both patterns on both parities for all 18 choices of h and r")
