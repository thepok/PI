"""Exact coefficient-box thresholds for pairs of digit blocks of pi. Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import floor


def pi_prefix(base, length):
    """Use alternating upper and lower bounds in Machin's identity."""
    def atan(k, m):
        return sum(Fraction((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(m))

    m = 2 * length + 4
    lo = 16*atan(5, m) - 4*atan(239, m+1)
    hi = 16*atan(5, m+1) - 4*atan(239, m)
    prefix = floor(base**length * lo)
    assert prefix == floor(base**length * hi)
    return prefix


def affine_size(q, x, y, m):
    """Take the union of m^2 cyclic intervals of length m."""
    r = sorted((i*x + j*y) % q for i, j in product(range(m), repeat=2))
    return sum(min(m, b-a) for a, b in zip(r, r[1:] + [q+r[0]]))


def quadratic_size(q, x, y, m):
    """Keys give the two derivatives mod q. Bits give the value mod q^2."""
    n = q*q
    mask = (1 << n) - 1
    cells = {(0, 0): (1 << min(n, m)) - 1}
    for v, a, b in [(x, 1, 0), (y, 0, 1), (x*x, 2*x, 0),
                    (x*y, y, x), (y*y, 0, 2*y)]:
        new = {}
        for j in range(m):
            s = (j*v) % n
            for (u, w), bits in cells.items():
                key = ((u+j*a) % q, (w+j*b) % q)
                moved = ((bits << s) & mask) | (bits >> (n-s))
                new[key] = new.get(key, 0) | moved
        cells = new
    return sum(bits.bit_count() for bits in cells.values())


def thresholds(q, x, y, d):
    count = affine_size if d == 1 else quadratic_size
    cols, total = (3, q) if d == 1 else (6, q**4)
    cache = {}

    def size(m):
        if m not in cache:
            cache[m] = count(q, x, y, m)
            assert cache[m] <= min(total, m**cols)
        return cache[m]

    def first(test):
        lo, hi = 0, 1
        while not test(hi):
            lo, hi = hi, 2 * hi
            assert hi <= 2 * q**d
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if test(mid):
                hi = mid
            else:
                lo = mid
        return hi

    return first(lambda m: size(m) < m**cols) - 1, first(lambda m: size(m) == total)


def audit():
    # Compare both counting algorithms with direct enumeration.
    for q in (3, 4):
        for x, y in product(range(q), repeat=2):
            for m in (2, 3):
                affine = {(u+v*x+w*y) % q for u,v,w in product(range(m), repeat=3)}
                quad = {((u+v*x+w*y+a*x*x+b*x*y+c*y*y) % (q*q),
                         (v+2*a*x+b*y) % q, (w+b*x+2*c*y) % q)
                        for u,v,w,a,b,c in product(range(m), repeat=6)}
                assert len(affine) == affine_size(q, x, y, m)
                assert len(quad) == quadratic_size(q, x, y, m)

    print("base L start gap degree W1 W2 last_injective first_onto")
    for base, length, start, d, gaps in [
        (10, 4, 17, 1, (1, 2, 4)), (10, 6, 39, 1, (1, 2, 6)),
        (10, 1, 7, 2, (1, 2)), (2, 4, 27, 2, (1, 2, 4)),
        (3, 4, 4, 2, (1,)),
    ]:
        q = base**length
        for g in gaps:
            p = pi_prefix(base, start+g+length)
            x, y = p // base**g % q, p % q
            inj, onto = thresholds(q, x, y, d)
            if g < length:
                # The sum of absolute coefficients of the overlap
                # form is at most twice the shift multiplier.
                assert inj <= (2 * base**g)**d
            if (base, length, start, g, d) == (3, 4, 4, 1, 2):
                assert (x, y, inj) == (37, 32, 11)
            print(base, length, start, g, d, x, y, inj, onto)


if __name__ == "__main__":
    audit()
