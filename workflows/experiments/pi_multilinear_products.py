"""Finite checks for the prime-subset step in 20261229-multilinear-products.md.

Run python -B workflows/experiments/pi_multilinear_products.py.
The finite choices of pool count and cutoff are illustrative. No estimate
on Bourgain's asymptotic constants is used or inferred.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt, prod


def run(base, h):
    q = base**h
    x = 200
    primes = [
        p for p in range(x // 2 + 1, x) if all(p % d for d in range(2, isqrt(p) + 1))
    ]
    pools = [primes[i::3] for i in range(3)]
    r = 0
    while x ** (2 * (r + 1)) <= q:
        r += 1
    assert r >= 1
    divisors = {1}
    for p in (2, 3, 5):
        d = q
        factors = [1]
        while d % p == 0:
            factors.append(factors[-1] * p)
            d //= p
        divisors = {u * v for u in divisors for v in factors}
    assert max(divisors) == q
    lists = []
    for pool in pools:
        assert r <= len(pool)
        A = [prod(c) for c in combinations(pool, r)]
        assert len(set(A)) == comb(len(pool), r)
        assert all(gcd(a, q) == 1 and a * a < q for a in A)
        for d in divisors:
            ell = 0
            while ell < r and x ** (ell + 1) <= d:
                ell += 1
            top = max(Counter(a % d for a in A).values())
            assert top * comb(len(pool) - r + ell, ell) <= len(A)
        lists.append(A)
    residues = sorted(prod(group) % q for group in product(*lists))
    gaps = [v - u for u, v in zip(residues, residues[1:] + [q + residues[0]])]
    bins = {1000 * u // q for u in residues}
    print(
        f"base {base}, h={h}, r={r}, {len(residues)} tuples, max gap {max(gaps)}/{q}, {len(bins)}/1000 cells"
    )
    assert len(bins) == 1000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for b, h in [(10, 14), (2, 48), (3, 32), (12, 14)]:
        run(b, h)
