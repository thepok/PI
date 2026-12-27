"""Label: experiment. Signed score for the sorted digit streams.

Run from the PI repository root with Python 3.10+ and NumPy. The
calculation uses integer enclosures and allows arbitrary continuations.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, factorial, floor
from pathlib import Path

import numpy as np


DIGITS = 4
M = 10**DIGITS
SCALE = 10**8
PI_LO = Q(314159265358979, 10**14)
PI_HI = PI_LO + Q(1, 10**14)


def check(ok):
    if not ok:
        raise ArithmeticError("sorted-stream audit failed")


def atan(q, n):
    return sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))


def lower(t):
    x = 2*PI_LO*t
    return floor(SCALE * sum((-1)**(n+1) * x**(2*n) / factorial(2*n)
                             for n in range(1, 11)))


def grid():
    check(PI_LO < 16*atan(5, 14)-4*atan(239, 5))
    check(16*atan(5, 15)-4*atan(239, 6) < PI_HI)
    check(SCALE * (PI_HI-PI_LO+PI_HI**22/factorial(22)) < 1)
    # First omitted Taylor term is positive.
    half = [lower(Q(j, M)) for j in range(M//2+1)]
    return np.array(half + half[-2:0:-1], dtype=np.int64)


def cycle(word):
    n = len(word)
    def average(values):
        j = sum(v*10**(n-i-1) for i, v in enumerate(values))
        total = 0
        for i in range(n):
            phase = Q((10**3-1)*j*10**i, 10**n-1) % 1
            total += lower(min(phase, 1-phase))
        return Q(total, n*SCALE), Q(total+2*n, n*SCALE)
    d = list(map(int, word))
    a, b = average([x+y for x, y in zip(d, d[1:]+d[:1])])
    c, e = average([abs(x-y) for x, y in zip(d, d[1:]+d[:1])])
    check(a > 0)
    print(word, "W per start", floor(a*10**6), ceil(b*10**6),
          "ratio", floor((1-e/a)*10**6), ceil((1-c/b)*10**6), "in millionths")


def bounds(label, digits, start, end, r, table):
    n = end-start
    check(n > 0 and end+4*r+DIGITS-1 <= len(digits))
    check(4*SCALE*n < 2**63 and 4*M < 2**31)
    # digits must be signed since the absolute value follows subtraction.
    x = digits[start:end+4*r+DIGITS-1].astype(np.int32)
    left, right = x[:-r], x[r:]
    def energy(values, span):
        y = np.zeros(n+3*r, dtype=np.int32)
        for j in range(DIGITS):
            y *= 10
            y += values[j:j+len(y)]
        v = (y[3*r:]-y[:-3*r]) % M
        total = int(table[v].sum())
        # A truncated tail lies in [0,span/M]. Their difference has
        # absolute value at most span/M, even across a circle wrap.
        err = ceil(SCALE * 2*PI_HI*span/M)
        return total-n*err, total+n*(err+2)
    a, b = energy(left+right, 2)
    c, d = energy(np.abs(left-right), 1)
    check(a > 0)
    # Enclose 1-B/W using W in [a,b], B in [max(0,c),d].
    lo, hi = 1-Q(d, a), 1-Q(max(0, c), b)
    print(f"{label:9} {end:8} {r:3} {floor(10**4*lo):5} {ceil(10**4*hi):5}")
    return lo, hi


def main():
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(len(raw) == 4_700_000 and raw.isdigit())
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    table = grid()
    print("sample       end   r    floor and ceiling of 10000 times the score ratio")
    for root in (10, 20, 32, 46):
        for r in (1, 2, 3, 7, 28, 100):
            lo, hi = bounds("pi", digits, root**3, root**4, r, table)
            check(Q(1, 50) < lo <= hi)
    for word in ("0011", "0099", "0001"):
        cycle(word)


if __name__ == "__main__":
    main()
