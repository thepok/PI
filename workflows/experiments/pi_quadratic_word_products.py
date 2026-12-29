"""Exact finite checks of the products used in growing quadratic words.

Run with Python 3.10+ and assertions enabled. No prime estimates or
asymptotic statements are inferred from these examples.
"""

from math import factorial, gcd, prod
from random import Random


def prime_powers(b: int) -> dict[int, int]:
    result = {}
    p = 2
    while p * p <= b:
        while b % p == 0:
            b //= p
            result[p] = result.get(p, 0) + 1
        p += 1
    if b > 1:
        result[b] = 1
    return result


def factors_for_step(b: int, L: int, a: int) -> tuple[list[int], list[int]]:
    d = (2 * a + L - 1) // L
    unit = factorial(d - 1)
    steps = [1] * d
    for p, v in prime_powers(b).items():
        exponent = a * v
        while unit % p == 0:
            exponent -= 1
            unit //= p
        q, r = divmod(exponent, d)
        assert q >= v
        for i in range(d):
            steps[i] *= p ** (q + (i < r))
    even, odd = [1], []
    for s in steps:
        even, odd = even + [f + s for f in odd], odd + [f + s for f in even]
    assert (prod(even) - prod(odd) + unit * b**a) % b ** (a + 1) == 0
    return even, odd


def construct(b: int, L: int, h: int, target: int) -> list[int]:
    assert b >= 2 and L >= 16 and 1 <= h <= L**2 // 32 and gcd(b, target) == 1
    mod = b**h
    rows = [factors_for_step(b, L, a) for a in range(1, h)]
    factors = [target % b]
    value = (factors[0] * pow(prod(prod(odd) for _, odd in rows), b - 1, mod)) % mod
    place = b
    for even, odd in rows:
        nxt = place * b
        ratio = prod(even) * pow(prod(odd), -1, mod) % mod
        assert value % place == target % place
        for j in range(b):
            if value % nxt == target % nxt:
                break
            value = value * ratio % mod
        else:
            raise AssertionError("no lift")
        factors += even * j + odd * (b - 1 - j)
        place = nxt
    assert len(factors) <= b**L and all(
        0 < u <= b**L and gcd(u, b) == 1 for u in factors
    )
    acc = 1
    for u in factors:
        acc = acc * u % mod
    assert acc == target % mod
    return factors


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    for b, h in [(2, 8), (3, 5), (6, 3), (10, 3)]:
        for t in range(b**h):
            if gcd(t, b) == 1:
                construct(b, 16, h, t)
    rng = Random(1706)
    for b in (2, 3, 6, 10, 12, 16, 30):
        L = 96
        h = L**2 // 32
        t = rng.randrange(b**h)
        while gcd(t, b) != 1:
            t += 1
        factors = construct(b, L, h, t)
        print(f"base {b}, digits {h}, factors {len(factors)}")
    print("All lift checks passed.")


if __name__ == "__main__":
    main()
