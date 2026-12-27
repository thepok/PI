"""Exhaustive integer audit for two-digit residues. Python 3, no dependencies."""
from fractions import Fraction as F
from itertools import combinations
from math import floor


def check(ok):
    if not ok:
        raise ArithmeticError("rotation audit failed")


def atan(v, terms):
    return sum(F((-1)**j, (2*j+1)*v**(2*j+1)) for j in range(terms))


pi_lo = 16*atan(5, 96) - 4*atan(239, 31)
pi_hi = 16*atan(5, 97) - 4*atan(239, 30)
UNIT = 1 << 64


def binary(m):
    out = [0]
    for j in range(m):
        x = 10**j
        out.extend([a+x for a in out])
    return out


def repunit(m):
    return (10**m-1)//9


def lookup(n):
    # Split the suffix word at its t least significant positions.
    # Each candidate alphabet is a+d*{0,1}, where d ranges from 1 to 9.
    t = min(n, 9)
    m = n-t
    M = 5**t
    first = binary(t)
    sets = {j:{a % (5**j) for a in binary(j)} for j in (m, max(0, m-1))}
    table = {}
    for a, b in combinations(range(10), 2):
        d = b-a
        g = 5 if d == 5 and m > 0 else 1
        mod = 5**m // g
        inv = pow((2**t)*(d//g), -1, mod)
        accept = sets[m-int(g == 5)]
        for u in first:
            low = a*repunit(t) + d*u
            base = low + a*repunit(m)*10**t
            table.setdefault(low % M, []).append((base, g, inv, mod, accept))

    def contains(q):
        for base, g, inv, mod, accept in table.get(q % M, ()):
            tail = (q-base)//M
            if tail % g == 0 and ((tail//g)*inv % mod) in accept:
                return True
        return False

    return contains


def audit(n):
    contains = lookup(n)
    M = 5**n
    X = floor(pi_lo * M * UNIT)
    check(X == floor(pi_hi * M * UNIT))
    X %= M*UNIT
    if n <= 6 or 10 <= n <= 14:
        expected = {(a*repunit(n)+(b-a)*u) % M
                    for a,b in combinations(range(10), 2) for u in binary(n)}
        if n <= 6:
            check(all(contains(q) == (q in expected) for q in range(M)))
        else:
            check(all(contains(q) for q in expected))
            check(all(contains(q) == (q % M in expected)
                      for k in range(1, (9**n // 4**n)+1)
                      for q in [(k*X) >> 64]))
    count = 0
    first = None
    for k in range(1, (9**n // 4**n)+1):
        y = k*X
        q = y >> 64
        check(q == (y+k) >> 64)
        if contains(q):
            if not count:
                first = (k, q % M)
            count += 1
    # A two-digit replacement x has k=2^n in the tested range.
    control = sum(10**(n-j) for j in range(1, n+1) if j & (j-1) == 0)
    check(contains(control))
    print(n, count, first, flush=True)


if __name__ == "__main__":
    for n in range(4, 23):
        audit(n)
