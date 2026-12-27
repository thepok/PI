"""TRIAD finite calibration. Label: experiment. Python 3.10+ and NumPy.

Run from the PI repository root. Bounds assume the stored digits and
allow arbitrary continuations. They do not prove any late occurrence.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path

import numpy as np


D = 100_000  # use five fractional digits for each phase
S = 100_000  # cosine and final score scale
ERR = 900    # absolute score error in units of 1/S


def check(ok):
    if not ok:
        raise ArithmeticError("TRIAD audit failed")


def atan(q, n):
    return sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))


def ceiling():
    """Upper bound V when four consecutive digits use at most two values."""
    check(16*atan(5, 5)-4*atan(239, 2) < Q(31416,10000))
    def upper(t):
        x = Q(31416,10000)*min(t,1-t)
        check(0 <= x <= 2)
        # sin at the true angle is <= its degree-9 Taylor polynomial.
        # Evaluate at the enlarged angle only when below pi/2.
        check(x < Q(157,100))
        return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(5))
    check(64*upper(Q(1,10))**6 < Q(274,100))
    check(64*upper(Q(6,100))**2 < Q(274,100))
    for h in range(6,10):
        A, d = Q(h,10), Q(h+1,100)
        check(64*(upper(d)*upper(A)*upper(A-d))**2 < Q(274,100))
    print("Two-digit ceiling below 2.74 verified.")


def cosine():
    """Integer table approximating S*cos(2*pi*j/D), error below two units."""
    lo = 3141592653589
    check(Q(lo, 10**12) < 16*atan(5, 12) - 4*atan(239, 5))
    check(16*atan(5, 13) - 4*atan(239, 4) < Q(lo+1, 10**12))
    check(Q(22, 7)**22 / factorial(22) + Q(1, 10**12) < Q(1, S))
    b = D*10**12
    coeff = [(-1)**i * (factorial(20)//factorial(2*i)) * b**(20-2*i)
             for i in range(10, -1, -1)]
    values = []
    for j in range(D//2+1):
        x2 = (2*lo*j)**2
        y = 0
        for t in coeff:
            y = y*x2 + t
        values.append(y*S//(factorial(20)*b**20))
    # Clipping to [-1,1] can only reduce the error.
    return np.clip(np.array(values+values[-2:0:-1], dtype=np.int64), -S, S)


def scores(d, table):
    """Approximate V=8*product(1-cos(2*pi*(x_i-x_j))) by integer arithmetic."""
    n = len(d)-4
    x = sum(10**(4-j)*d[j:j+n].astype(np.int32) for j in range(5))
    # Each difference of truncated phases has error <= 1/D. Every
    # factor is in [0,2]. Telescope three factors then round down.
    check(8*3*4*(Q(2, S)+2*Q(22, 7)/D) + Q(1, S) < Q(ERR, S))
    check(64*S**3 < 2**63 and 64*S*n < 2**63)
    a, b, c = x[:-2], x[1:-1], x[2:]
    return (8*(S-table[(a-b)%D])*(S-table[(b-c)%D])*
            (S-table[(a-c)%D])) // (S*S)


def de_bruijn(m):
    """Cyclic sequence with each m-letter word on {0,5} exactly once."""
    a = [0]*(m+1)
    def visit(t, p):
        if t > m:
            if m % p == 0:
                yield from a[1:p+1]
            return
        a[t] = a[t-p]
        yield from visit(t+1, p)
        if a[t-p] == 0:
            a[t] = 5
            yield from visit(t+1, t)
    seq = bytes(visit(1, 1))
    ext = seq + seq[:m-1]
    check(len(seq) == len({ext[i:i+m] for i in range(len(seq))}) == 2**m)
    return np.frombuffer(ext, dtype=np.uint8)


def run():
    ceiling()
    tab = cosine()
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and len(raw) == 4_700_000)
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    v = scores(digits, tab)
    good = np.flatnonzero(v > 3*S + ERR)
    gaps = np.diff(np.r_[-1, good, len(v)]) - 1
    print(f"pi: {len(v)} starts, at least {len(good)} with V>3,"
          f" longest uncertified run {gaps.max()}")
    total = np.r_[np.int64(0), v.cumsum(dtype=np.int64)]
    for L in (64, 128, 256, 512, 1024, len(v)):
        sums = total[L:] - total[:-L]
        j = int(sums.argmin())
        bound = int(sums[j])//L - ERR
        if L == 128:
            check(bound > 274000)
        if L == 256:
            check(bound > 300000)
        print(f"L={L}, windows={len(sums)}, approx-min start={j},"
              f" every mean >= {bound}/{S}")

    blocks = np.ones(65536, dtype=np.uint8)
    blocks[1::2] += digits[:32768] % 2
    for name, d in (("11/12", blocks), ("0/5 de Bruijn", de_bruijn(15))):
        upper = int(scores(d, tab).max()) + ERR
        check(upper < 3*S)
        print(f"{name}: all scores <= {upper}/{S}")
    lower = int(scores(np.tile([0, 3, 7], 4), tab).min()) - ERR
    check(lower > 26*S)
    print(f"1/27: all scores >= {lower}/{S}")


if __name__ == "__main__":
    run()
