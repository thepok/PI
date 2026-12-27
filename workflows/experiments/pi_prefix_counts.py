"""Count every affine hit and the least-height contribution per prefix."""
from math import gcd
import sys

from pi_affine_diagonal import LO, HI, floors, sweep


def counts(T, lo=LO, hi=HI):
    # The least integer n with 10^(2n) >= T^7.
    n = (len(str(T**7 - 1)) + 1) // 2
    _, candidates, hits = sweep(T, lo, hi, precision=n)
    M = 10**n
    P = floors(T, M, lo, hi)
    least = {}
    copies = 0
    for u, v, w in hits:
        q = (P[u] - M*w) // v
        h = max(u, v)
        least[q] = min(least.get(q, T), h)
        if gcd(gcd(u, v), w) == 1:
            copies += T // h
    compressed = sum(T // h for h in least.values())
    if copies != len(hits) or not len(least) <= compressed <= copies:
        raise ArithmeticError("multiplicity check failed")
    return n, candidates, copies, len(least), compressed


if __name__ == "__main__":
    print("T digits candidates all distinct least_height_sum")
    for j in range(1, 1 + (int(sys.argv[1]) if len(sys.argv) > 1 else 10)):
        T = 2**j
        print(T, *counts(T), flush=True)
        if T <= 64:
            # At the rational control x=3, y=0 already has height one.
            _, _, total, _, compressed = counts(T, 3, 3)
            if total < T*T or compressed < T:
                raise ArithmeticError("missing rational rays")
