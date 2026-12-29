"""Exact gap enumeration and integer thresholds for the powers note."""

from itertools import product

for v in range(81):
    if v % 9:
        assert len(set(f"{10**9 * v // 81:09d}")) >= 3
Z = 10**5
for g in range(1, 10):
    out = set()
    for p in range(9):
        for bits in product("01", repeat=5):
            t = int("1" + "".join(bits))
            c = 9 * p * 10**4 * Z * Z
            lo = (c + 2 * g * g * (9 * t) ** 2 - 1) // (81 * Z)
            hi = (c + 2 * g * g * (9 * t + 1) ** 2) // (81 * Z)
            for x in range(lo, hi + 1):
                a = set(map(int, f"{x:09d}")) | {p}
                if len(a) <= 2:
                    out.add((sum(a - {p}) - p, t, len(a)))
    print(g, out)

    gaps = {1: 2, 2: 8, 3: 2, 5: 5, 6: 8, 9: 2}
    assert out == (
        {(gaps[g], 100000 if g in (1, 2, 5) else 111111, 2)} if g in gaps else set()
    )
for m, r in [(1476042, 2046229), (80031, 110946)]:
    # Rational log comparisons. The first 30 terms of the atanh
    # expansion for log(2) have tail at most 3 * (1/3)^61.
    from fractions import Fraction as Q

    lo = sum(2 * Q(1, 3) ** j / j for j in range(1, 60, 2))
    hi = lo + 3 * Q(1, 3) ** 61
    u = Q(1, 2 * m)
    assert r * (u - u * u / 2 + u**3 / 3) < lo < hi < (r + 1) * (u - u * u / 2)
assert 10**976298 < 3**2046227 < 10**976299
