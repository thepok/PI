"""Exhaustive five-adic one-loop sieve. Standard Python 3.8+."""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, isqrt
import sys


def atan(d, m):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(m))


PI_LO = 16*atan(5, 96) - 4*atan(239, 31)
PI_HI = 16*atan(5, 97) - 4*atan(239, 30)


def check(condition):
    if not condition:
        raise ArithmeticError("sieve audit failed")


@lru_cache(None)
def words(n):
    if n == 0:
        return (0,)
    if n == 1:
        return (0, 1)
    return words(n-1) + tuple(10**(n-1)+w for w in words(n-2))


def residue(k, M):
    a = floor(M*k*PI_LO)
    check(a == floor(M*k*PI_HI))
    return a % M


def audit(n):
    M, K = 5**n, 5**n // 2**n
    ratio = PI_LO.limit_denominator(isqrt(M*K))
    p, q = ratio.numerator, ratio.denominator
    inv = pow(p, -1, q)
    D = ceil(M*K*max(abs(q*PI_LO-p), abs(q*PI_HI-p)))
    rep = (10**n-1)//9
    t = n//2
    hits = set()
    for c in range(-9, 10):
        if not c:
            continue
        low = sorted((q*c*w % M, w) for w in words(t))
        keys = [z for z, w in low]
        for a in range(max(0, -c), min(10, 10-c)):
            for R in words(n-t):
                base = a*rep + c*10**t*R
                # q*(base+c*L) must lie in [-q-D,D] modulo M.
                u = (-q-D-q*base) % M
                v = u + q + 2*D
                if v-u >= M-1:
                    windows = ((0, M-1),)
                elif v >= M:
                    windows = ((u, M-1), (0, v-M))
                else:
                    windows = ((u, v),)
                for l, h in windows:
                    for ix in range(bisect_left(keys, l), bisect_right(keys, h)):
                        L = low[ix][1]
                        if R % 10 and L >= 10**(t-1):
                            continue
                        r = (base + c*L) % M
                        for J in range((q*r-D+M-1)//M, (q*(r+1)+D)//M+1):
                            for k in range(J*inv % q or q, K+1, q):
                                if residue(k, M) == r:
                                    hits.add(k)
    if n <= 10:
        all_residues = {(a*rep + (d-a)*w) % M
                        for a in range(10) for d in range(10) if a != d
                        for w in words(n)}
        check(hits == {k for k in range(1, K+1)
                       if residue(k, M) in all_residues})
    print(n, K, len(hits), min(hits, default=None), flush=True)


if __name__ == "__main__":
    for n in range(2, 1+int(sys.argv[1] if len(sys.argv)>1 else 36)):
        audit(n)
