"""Finite audit of the lag-two residual test. Label: experiment.

Run from the PI repository root with Python 3.10+ and NumPy.
The integer trigonometric table is shared with the TRIAD experiment.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import factorial
from pathlib import Path

import numpy as np

from pi_idea_audit import S, D, atan, cosine


def check(ok):
    if not ok:
        raise ArithmeticError("lag-two audit failed")


def constants():
    pi0, pi1 = Q(314159, 100000), Q(314160, 100000)
    check(pi0 < 16*atan(5, 6)-4*atan(239, 3))
    check(16*atan(5, 5)-4*atan(239, 2) < pi1)
    for h, top in [(7, 79), (8, 203)]:
        x = pi0*(1-Q(10*h, 99))
        check(0 < x < 1)
        low = x - x**3/6 + x**5/120 - x**7/5040
        check((pi1*Q(10*h, 99))**2 < 99*Q(top, 1000)*low**2)
    for t, goal in [(Q(1,20),951), (Q(8,99)-Q(1,40),939),
                    (Q(9,40),156), (Q(1,10),809)]:
        x = 2*pi1*t
        check(sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(6))
              > Q(goal, 1000))
    check(S == D == 100000)
    # Component errors in W and W*z are <=9 and <=28 units.
    check(2+2*pi1*S/D <= 9)
    check(9+2*9+1 == 28)
    check(Q(4,5)*9+Q(142,100)*28 < 48)


def rows(digits, tab):
    n = len(digits)-4
    x = sum(10**(4-j)*digits[j:j+n].astype(np.int32) for j in range(5))
    w = S-tab[(x[2:]-x[:-2]) % D]
    m = x[1:-1]
    return w, (w*tab[m])//S, (w*tab[(D//4-m) % D])//S


def sums(x, length):
    c = np.r_[np.int64(0), x.cumsum(dtype=np.int64)]
    return c[length:]-c[:-length]


def lower(rows3, length):
    """Integer lower bound, in units of 1/S, for the minimum score."""
    n = len(rows3[0])
    check(length <= n and 2*S*n < 2**63 and (30*S*length)**2 < 2**63)
    w, u, v = (sums(x, length) for x in rows3)
    # Determine the largest integer t such that 4*w - 5*|u+iv| >= 5*t
    # for every window, using exact comparisons without square roots.
    norm2 = 25*(u*u+v*v)
    lo, hi = -3*S*length, 2*S*length
    while lo+1 < hi:
        mid = (lo+hi)//2
        test = 4*w-5*mid
        if test.min() >= 0 and np.all(test*test >= norm2):
            lo = mid
        else:
            hi = mid
    return lo - 48*length


def pattern(word, n=300):
    return np.frombuffer((word*(1+n//len(word))).encode(), dtype=np.uint8)[:n]-48


def controls(tab):
    # All phase estimates allow arbitrary digits past the specified prefix.
    lag = lower(rows(pattern("22266"), tab), 64)
    check(lag > S//4)
    print("22266 minimum certified 64-score in units of 1/S:", lag)
    for word, length in [("0407",64), ("0506",256)]:
        digits = pattern(word)
        x = sum(10**(4-j)*digits[j:j+length].astype(np.int32) for j in range(5))
        def energy(k):
            # For the second harmonic the angle uncertainty doubles.
            error = (2 + 7*k)*length
            u = abs(int(tab[(k*x)%D].sum())) + error
            v = abs(int(tab[(D//4-k*x)%D].sum())) + error
            return Q(u*u+v*v, (length*S)**2)
        if word == "0407":
            check(energy(1)+energy(2)/2 < Q(101,1000))
            sc = [int(x[1]), int(x[2]), int(x[3])]
            prod = Q(8)
            for i,j in [(0,1),(0,2),(1,2)]:
                prod *= Q(S-int(tab[(sc[i]-sc[j])%D])-9, S)
            check(prod > 25)
        else:
            check(energy(1) < Q(1,1000))
    print("0407: E64 < .101, TRIAD at offset 1 > 25; 0506: |M256|^2 < .001")


def run():
    constants()
    tab = cosine()
    controls(tab)
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and len(raw)==4_700_000)
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    values = rows(np.frombuffer(raw, dtype=np.uint8)-48, tab)
    for length in (32, 64, 128):
        bound = lower(values, length)
        print(length, len(values[0])+1-length, "score lower bound in units of 1/S:", bound)
        if length == 64:
            check(bound > S//4)


if __name__ == "__main__":
    run()
