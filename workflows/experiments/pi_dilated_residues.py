"""Restricted dilates of two-letter decimal words. Python 3, no dependencies."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import floor


def check(ok):
    if not ok:
        raise ArithmeticError("dilate audit failed")


def atan(v, terms):
    return sum(F((-1)**j, (2*j+1)*v**(2*j+1)) for j in range(terms))


pi_lo = 16*atan(5, 96) - 4*atan(239, 31)
pi_hi = 16*atan(5, 97) - 4*atan(239, 30)
UNIT = 1 << 64


def isolated(n):
    # Binary length-n words with no adjacent ones.
    out = [0]
    saved = 1
    for j in range(n):
        x = 10**j
        out, saved = out + [a+x for a in out[:saved]], len(out)
    if n <= 6:
        check(sorted(out) == [int(bin(i)[2:]) for i in range(1 << n)
                              if "11" not in bin(i)[2:]])
    return out


def binary(n):
    return [int(bin(i)[2:]) for i in range(1 << n)]


def audit(n, unrestricted=False):
    M = 5**n
    K, T = 9**n//4**n, 9**n//8**n
    d = 0
    while 10**d < T:
        d += 1
    R = 10**d
    X = floor(pi_lo * M * UNIT)
    check(X == floor(pi_hi * M * UNIT))
    X %= M*UNIT
    # Record all rotations. Keep repeated values to count distinct k.
    points = {}
    for k in range(1, K+1):
        y = k*X
        q = y >> 64
        check(q == (y+k) >> 64)
        r = q % M
        if r not in points:
            points[r] = k
        elif isinstance(points[r], int):
            points[r] = [points[r], k]
        else:
            points[r].append(k)

    words = binary if unrestricted else isolated
    A = words(n)
    V = words(d)
    hits = set()
    single = set()
    pairs = set()
    # Control x = 3 + sum 10^(-2^j), j >= 1, has separated markers.
    # This many digits plus a coarse rational tail encloses every floor.
    z = 3 + sum(F(1, 10**(2**j)) for j in range(1, 8))
    control = set()
    for m in range(1, T+1):
        k = m * 2**n
        check(k <= K)
        q = floor(M*k*z)
        check(q == floor(M*k*(z+F(1, 10**255))))
        control.add((m,q % M))
    alphabets = combinations if unrestricted else permutations
    for a,b in alphabets(range(10), 2):
        values = [a*((10**n-1)//9)+(b-a)*u for u in A]
        future = [a*((R-1)//9)+(b-a)*v for v in V]
        for m in range(1, T+1):
            carries = {c for v in future
                       for c in range((m*v)//R, (m*(v+1)-1)//R+1)}
            for u in values:
                w = m*u
                for c in carries:
                    r = (w+c) % M
                    if a == 0 and b == 1:
                        control.discard((m,r))
                    if r in points:
                        p = points[r]
                        ks = [p] if isinstance(p,int) else p
                        hits.update(ks)
                        pairs.update((m,k) for k in ks)
                        if m == 1:
                            single.update(ks)
    check(not control)
    print(n, K, T, len(single), len(hits), len(pairs),
          min(hits-single, default=None), flush=True)


if __name__ == "__main__":
    print("isolated")
    for n in range(4, 18):
        audit(n)
    print("unrestricted")
    for n in range(4, 15):
        audit(n, unrestricted=True)
