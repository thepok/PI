"""Finite audit of the Fourier tensor covariance. Label: experiment.

Run from the PI repository root with Python 3.10+ and NumPy. Integer
histograms and rational kernel bounds certify R for any continuation of
the given digits. Logs are for display only. No asymptotic inference.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import ceil, factorial, floor, log10
from pathlib import Path

import numpy as np


def check(ok):
    if not ok:
        raise ArithmeticError("Fourier tensor audit failed")


PI_LO, PI_HI = Q(314159, 100000), Q(314160, 100000)
B = 10
K = 8


def atan(q, n):
    return sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))


@lru_cache(None)
def sine(j):
    """Bounds for |sin(pi*j/B)|. Fold to [0,pi/2]."""
    r = min(j % B, (-j) % B)
    if 2*r == B:
        return Q(1), Q(1)
    lo, hi = PI_LO*r/B, PI_HI*r/B
    check(hi < PI_LO/2)
    def taylor(x, n):
        return sum((-1)**i * x**(2*i+1)/factorial(2*i+1) for i in range(n))
    return taylor(lo, 8), taylor(hi, 7)


@lru_cache(None)
def envelope(j):
    """Bounds for sinc(u)^2 when |B*u-j|<=1, u>=0."""
    a, b = max(0, j-1), j+1
    if b <= B:
        # sin(pi*u)/(pi*u) decreases from 1 to 0.
        lo = (B*sine(b)[0]/(PI_HI*b))**2
        hi = (B*sine(a)[1]/(PI_LO*a))**2 if a else Q(1)
    else:
        # Extrema of |sin| occur at endpoints or half-integer grid points.
        lo = (B*min(sine(i)[0] for i in range(a, b+1))/(PI_HI*b))**2
        hi = (B*max(sine(i)[1] for i in range(a, b+1))/(PI_LO*a))**2
    check(0 <= lo <= hi <= 1)
    # Round outwards to keep the energy fractions small.
    unit = 10**8
    return Q(floor(lo*unit), unit), Q(ceil(hi*unit), unit)


def audit(d, L, name):
    """d starts at the first phase and includes its final L-digit lookahead."""
    D = 10**L
    check(1 <= L <= 6 and len(d) == D+L and d.min() >= 0 and d.max() <= 9)
    # All labels are <10^7 and all dot products are <=10^12.
    q = np.zeros(D, dtype=np.int32)
    for i in range(L+1):
        q *= 10
        q += d[i:i+D]
    h = np.bincount(q, minlength=B*D).astype(np.int64, copy=False)
    g = h.reshape(D, B).sum(axis=1)
    distinct = int(np.count_nonzero(g))
    C = int(g @ g)
    lo = hi = Q(D)  # diagonal
    for j in range(min(B*K, D*B//2)+1):
        if j == 0:
            pairs = int(h @ h)-D
        else:
            pairs = int(h[j:] @ h[:-j]) + int(h[:j] @ h[-j:])
            if 2*j != B*D:
                pairs *= 2
        lower, upper = envelope(j)
        lo += pairs*lower
        hi += pairs*upper
    if D//2 > K:
        hi += Q(2*C, 9*(K-2))
    hi += 1  # total error from replacing the Fourier kernel by sinc^2
    check(D <= lo <= hi)
    rmin = max(Q(D*D, 4*C), D*D/hi, Q(1))
    rmax = min(Q(D), Q(5*D*D, C), D*D/lo)
    check(rmin <= rmax)
    print(f"{name:10} {L} {distinct:7} {C:13} [{floor(rmin):7}, {ceil(rmax):7}]"
          f"  {log10(float(rmin))/L:.5f} .. {log10(float(rmax))/L:.5f}")
    return distinct, C, rmin, rmax


def de_bruijn(L):
    """One cyclic decimal de Bruijn word and its wraparound digits."""
    a = [0]*(L+1)
    def visit(t, p):
        if t > L:
            if L % p == 0:
                yield from a[1:p+1]
            return
        a[t] = a[t-p]
        yield from visit(t+1, p)
        for digit in range(a[t-p]+1, 10):
            a[t] = digit
            yield from visit(t+1, t)
    seq = bytes(visit(1, 1))
    return np.frombuffer(seq + seq[:L-1] + b"\x00", dtype=np.uint8)


def sparse(L):
    """Slice [D,2D+L) of all j-words inserted at zero-based index 10^(j^2+3)."""
    D = 10**L
    d = np.zeros(D+L, dtype=np.uint8)
    j = 1
    while (start := 10**(j*j+3)) < 2*D+L:
        if start+j*10**j > D:
            packet = "".join(str(i).zfill(j) for i in range(10**j)).encode()
            a, b = max(start, D), min(start+len(packet), 2*D+L)
            d[a-D:b-D] = np.frombuffer(packet[a-start:b-start], dtype=np.uint8)-48
        j += 1
    return d


def run():
    check(PI_LO < 16*atan(5, 6)-4*atan(239, 3))
    check(16*atan(5, 7)-4*atan(239, 2) < PI_HI)
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and len(raw) == 4_700_000)
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    print("sample     L support    collisions         rank         exponent (approx.)")
    for L in range(1, 7):
        D = 10**L
        audit(digits[D:2*D+L], L, "pi")
    for L in range(1, 7):
        D = 10**L
        count, C, low, high = audit(de_bruijn(L), L, "de Bruijn")
        check(count == C == D and low >= Q(D, 4))
    for L in range(1, 7):
        _, _, low, high = audit(sparse(L), L, "sparse")
        if L != 4:
            check(low <= 1 <= high)
        check(high < 2)


if __name__ == "__main__":
    run()
