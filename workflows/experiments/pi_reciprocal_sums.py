"""Integer checks for simultaneous two-letter tails of pi and its reciprocal."""

from fractions import Fraction
from functools import lru_cache
from itertools import product

PLACES = 240
SCALE = 10**PLACES


def atan_bounds(d):
    n = PLACES
    lo = sum(Fraction((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(n))
    return lo, lo + Fraction(1, (2 * n + 1) * d ** (2 * n + 1))


def constants():
    assert PLACES % 2 == 0
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    lo, hi = 16 * a - 4 * d, 16 * b - 4 * c
    p = int(lo * SCALE)
    r = int(SCALE / hi)
    assert p + 1 > hi * SCALE and r + 1 > SCALE / lo
    return p, r


PI, INV = constants()
JUMPS = [j for j in range(-9, 10) if j]


@lru_cache(None)
def phases(q, cap):
    coprime = q
    for p in (2, 5):
        while coprime % p == 0:
            coprime //= p
    good = []
    for t in range(coprime):
        r = t
        while True:
            digit, r = divmod(10 * r, coprime)
            if digit > cap:
                break
            if r == t:
                good.append(t * (q // coprime))
                break
    return good


def check(h, k, cap, gap):
    """The first empty depth. No merging or sampling of the possible digit triples."""
    q = 81 * abs(h * k)
    unit = q * SCALE
    a = (q // k) * INV
    b = (q // h) * PI
    low = (min(a, 0) + min(b, 0)) // 9
    high = (max(a, 0) + max(b, 0) + cap * unit) // 9 + 1
    bound = 2000
    states = [
        (t * SCALE + i * unit, 0, 0, 0, 0)
        for t in phases(q, cap)
        for i in (-1, 0, 1)
        if low - bound <= t * SCALE + i * unit <= high + bound
    ]
    choices = ((0, 0, 0), (1, 0, a), (0, 1, b), (1, 1, a + b))
    cooldown = gap - 1
    total = 0
    for n in range(1, PLACES - 5):
        total += len(states)
        bound *= 10
        l = low - bound
        u = high + bound
        target = []
        # Pack prefix indicators as base-512 digits. Each convolution
        # coefficient is at most n < 256. Adding 255-cap//2 tests all
        # coefficient bounds with the high bits and never carries.
        rows = (1 << (18 * n)) // 511
        for r, i, j, X, Y in states:
            scaled = 10 * r
            for x, y, z in choices:
                if x and i or y and j or n == 1 and x + y == 0:
                    continue
                raw = scaled - z
                value = min(cap, (raw - l) // unit)
                while value >= 0 and raw - value * unit <= u:
                    nx = (X << 9) + x
                    ny = (Y << 9) + y
                    if (
                        cap >= 6
                        or not (x or y)
                        or ((nx * ny + (255 - cap // 2) * rows) & (256 * rows)) == 0
                    ):
                        target.append(
                            (
                                raw - value * unit,
                                cooldown if x else max(0, i - 1),
                                cooldown if y else max(0, j - 1),
                                nx,
                                ny,
                            )
                        )
                    value -= 1
        if not target:
            return n, total
        states = target
    raise AssertionError((h, k, cap, gap, len(states)))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O for the exact checks")
    for cap, gap, expected in [
        (3, 1, 34),
        (4, 2, 93),
        (5, 4, 144),
        (6, 11, 215),
        (7, 30, 110),
        (8, 95, 196),
    ]:
        results = [check(h, k, cap, gap) for h, k in product(JUMPS, repeat=2)]
        depth = max(n for n, _ in results)
        count = sum(t for _, t in results)
        assert depth == expected
        print(
            f"gap {gap:2d}  cap {cap}  empty by depth {depth:3d}  expanded {count:7d} states"
        )


if __name__ == "__main__":
    main()
