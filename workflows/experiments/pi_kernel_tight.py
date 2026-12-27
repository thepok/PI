"""Tighter finite interval for Fourier effective rank. Label: experiment.

Run from the PI repository root with Python 3.10+ and NumPy. Each row
uses fractional digits at offsets [D, 2D+L) only, D=10^L. Bounds hold
for every continuation. Printed ranks are rounded outwards to integers.
No claim about unbounded scales is made.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, factorial, floor
from pathlib import Path

import numpy as np


B, K, UNIT = 1000, 150, 10**12
PL, PH = Q(31415926535, 10**10), Q(31415926536, 10**10)


def check(ok):
    if not ok:
        raise ArithmeticError("Fourier interval check failed")


def atan(q, n):
    return sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))


def sine(x, n):
    return sum((-1)**i * x**(2*i+1)/factorial(2*i+1) for i in range(n))


def envelopes():
    """Bounds in units of 10^-12 on sinc(u)^2 for u>=0, |Bu-j|<=1."""
    check(PL < 16*atan(5, 10)-4*atan(239, 5))
    check(16*atan(5, 11)-4*atan(239, 4) < PH)
    check(PH*(B//2-1)/B < PL/2)
    lo, hi = [], []
    for j in range(B//2 + 1):
        a = Q(1) if 2*j == B else sine(PL*j/B, 10)
        b = Q(1) if 2*j == B else sine(PH*j/B, 11)
        check(0 <= a <= b)
        lo.append(floor((a*B/PH)**2 * UNIT))
        hi.append(ceil((b*B/PL)**2 * UNIT))
    fold = [min(j, B-j) for j in range(B+1)]
    lo, hi = [lo[j] for j in fold], [hi[j] for j in fold]
    # The extrema of sin^2 on a grid interval occur at a grid point
    # because B is even. For u<=1 use monotonicity of sinc^2 instead.
    mn = [min(lo[(j+t) % B] for t in (-1, 0, 1)) for j in range(B)]
    mx = [max(hi[(j+t) % B] for t in (-1, 0, 1)) for j in range(B)]
    lower, upper = [], []
    for j in range(B*K+100):
        a, b = j-1, j+1
        lower.append((lo[b] if b <= B else mn[j % B]) // (b*b))
        num = hi[a] if b <= B and a >= 0 else mx[j % B]
        upper.append(UNIT if a <= 0 else (num+a*a-1) // (a*a))
    lower, upper = np.asarray(lower, dtype=np.int64), np.asarray(upper, dtype=np.int64)
    check(lower.min() >= 0 and upper.max() <= UNIT and (lower <= upper).all())
    return lower, upper


def rank_interval(d, L, lower, upper):
    D = 10**L
    check(1 <= L <= 6 and len(d) == D+L and d.min() >= 0 and d.max() <= 9)
    P = B*D
    # q/P is a lower endpoint. The missing digits are padded by zeros.
    # q<P<=10^9 and concatenated circular coordinates are <2*10^9.
    q = np.zeros(D, dtype=np.int32)
    for i in range(L+3):
        q *= 10
        q[:min(D, len(d)-i)] += d[i:i+D]
    g = np.bincount(q//B, minlength=D).astype(np.int64)
    C = int(g @ g)  # at most 10^12
    N = D-2
    s = np.sort(q[:N])
    sp = np.concatenate((s, s+P))
    limit = min(B*K, P//2)
    h = np.zeros(limit+1, dtype=np.int64)
    # For every distinct pair count its shorter clockwise orientation.
    # Gaps from any fixed start increase weakly with sorted offset m.
    for m in range(1, N):
        gap = sp[m:m+N] - s
        if gap.min() > limit:
            break
        h += np.bincount(gap[gap <= limit], minlength=limit+1)
    h *= 2
    if 2*limit == P:
        h[-1] //= 2  # both orientations were already counted
    check(int(h.sum()) <= N*(N-1))
    # Python integers avoid overflow in the weighted sums.
    le = sum(int(x)*int(y) for x, y in zip(h, lower))
    he = sum(int(x)*int(y) for x, y in zip(h, upper))
    # Only the last two phases have fewer than three guard digits.
    # Their uncertainty radii in grid units are 10 and 100. A difference
    # of two nonnegative errors is bounded by the larger radius.
    for n, r in [(D-2, 10), (D-1, 100)]:
        gap = np.abs(q[:n]-q[n])
        gap = np.minimum(gap, P-gap)
        gap = gap[gap <= limit]
        elo, ehi = lower[gap], upper[gap]
        for j in range(1, r):
            a, b = np.maximum(gap-j, 0), gap+j
            elo = np.minimum(elo, np.minimum(lower[a], lower[b]))
            ehi = np.maximum(ehi, np.maximum(upper[a], upper[b]))
        # Each sum is at most 10^6 * 10^12, below 2^63.
        le += 2*int(elo.sum())
        he += 2*int(ehi.sum())

    # With t=pi*u/D, 0<=csc^2(t)-1/t^2<=1 by tan(t)>=t on [0,pi/2).
    # Thus replacing the Fourier kernel by sinc^2 costs at most 1 total.
    e_lo = Q(le, UNIT)+D
    e_hi = Q(he, UNIT)+D+1
    if D//2 > K:
        # Omitted pairs have circular coarse-cell gap k>=K. At most
        # 2*C pairs per gap by Cauchy, and sinc^2<=1/(9*(k-1)^2).
        e_hi += Q(2*C, 9*(K-2))
    check(D <= e_lo <= e_hi)
    return C, D*D/e_hi, D*D/e_lo


def run():
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and len(raw) == 4_700_000)
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    lower, upper = envelopes()
    print("L    collisions    effective rank")
    for L in range(1, 7):
        D = 10**L
        C, rlo, rhi = rank_interval(digits[D:2*D+L], L, lower, upper)
        print(f"{L} {C:13}    [{floor(rlo):6}, {ceil(rhi):6}]")


if __name__ == "__main__":
    run()
