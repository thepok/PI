"""Finite integer certificate for the lag-two deficit. Requires NumPy."""
from fractions import Fraction
from math import factorial

import numpy as np


M = 36_000
S = 10_000_000
C = 11_500                       # .00115 S
Q = 300                          # .00003 S
STEPS = 12


def lower_table():
    """Bounds L <= S*(1-cos(2*pi*j/(10*M))) <= L+2."""
    # Replace pi by 3.14159265, then use the degree-20 lower polynomial.
    # Both errors combined are < 1/S. Floor using unbounded integers.
    p, q = 2 * 314159265, 100000000 * 10 * M
    den = factorial(20) * q**20
    coef = [(-1)**(k + 1) * (factorial(20) // factorial(2*k))
            * p**(2*k) * q**(20-2*k) for k in range(1, 11)]

    def value(j):
        x = j*j
        y = 0
        for a in reversed(coef):
            y = (y + a)*x
        return S*y // den

    return np.fromiter((value(j) for j in range(5*M + 1)), dtype=np.int64)


def radius(a, n):
    """Distance from an integer array to n Z."""
    return np.abs((a + n//2) % n - n//2)


def check_control():
    def bounds(t):
        pi_lo = Fraction(314159265358979, 100000000000000)
        x = 2*pi_lo*abs((t+Fraction(1, 2)) % 1-Fraction(1, 2))
        lo = sum((-1)**(k+1)*x**(2*k)/factorial(2*k) for k in range(1, 11))
        return lo, lo + Fraction(1, 10000000000)

    cycle = "00101"
    num = den = 0
    for j in range(len(cycle)):
        x = Fraction(int(cycle[j:]+cycle[:j]), 99999)
        wl, wh = bounds(99*x)
        den += wl
        num += wh * bounds(10*x-Fraction(257, 40000))[1]
    if not (den > 0 and num < den*Fraction(11774, 10000000)):
        raise ArithmeticError("periodic control")
    print("control ratio below 0.0011774")


def main():
    if not (M % 180 == 0 and 39*Q >= C and 4*S*S*(STEPS+1) < 2**63):
        raise ArithmeticError("parameters")
    table = lower_table()
    if table.min() < 0 or table.max() > 2*S:
        raise ArithmeticError("cosine table")
    edges = np.arange(10*M, dtype=np.int64)
    cells = edges[:M]
    center = radius(99*(2*edges+1), 20*M)
    low = np.maximum(0, (center-99)//2)
    high = np.minimum(5*M, (center+99)//2)
    wl, wh = table[low], np.minimum(2*S, table[high]+2)
    small = high <= M//2
    next_low = 5*np.maximum(0, radius(99*(2*cells+1), 2*M)-99)
    offset = np.tile(Q*table[next_low], 10)

    def certify(left, right):
        # theta ranges from left/M to right/M. The destination cell
        # of edge e is e modulo M. All cosine indices are in units 1/(10M).
        delta = radius(2*cells+1-left-right, 2*M)
        h = table[5*np.maximum(0, delta-1-right+left)]
        factor = np.tile(h-C-Q, 10)
        cost = factor*np.where(factor < 0, wh, wl) + offset
        cost[small] = np.maximum(cost[small], 0)
        labels = np.zeros(M, dtype=np.int64)
        for depth in range(STEPS):
            update = (cost + np.tile(labels, 10)).reshape(M, 10).min(axis=1)
            if (update >= labels).all():
                return 1, depth, int(labels.min())
            labels = np.minimum(update, labels)
        if right-left <= 1:
            raise ArithmeticError(("uncertified", left, right))
        mid = (left+right)//2
        a = certify(left, mid)
        b = certify(mid, right)
        return a[0]+b[0], max(a[1], b[1]), min(a[2], b[2])

    count, depth, minimum = certify(0, M//18)
    if 300*(minimum - 2*Q*S) < -S*S:
        raise ArithmeticError("endpoint loss")
    print("cells", M, "leaves", count, "max depth", depth,
          "least label", minimum, "scale", S*S)
    check_control()


if __name__ == "__main__":
    main()
