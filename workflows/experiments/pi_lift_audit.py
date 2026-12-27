"""Label: experiment. Bound the two-harmonic energy in sliding windows.
Uses the first 4,700,000 stored fractional digits, not a proof of their
provenance. Tables and threshold comparisons use integer arithmetic.
Python 3.10+ and NumPy. Run from the repository root.
"""
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
import numpy as np


def check(ok):
    if not ok:
        raise ArithmeticError("check failed")


def atan(q, n):
    return sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))


def verify_separator():
    # Table from the two-digit lift, including an arctan enclosure of pi.
    check(16*atan(5, 5)-4*atan(239, 2) < Q(31416, 10000))
    check(2236067**2 < 5*10**12 < 2236068**2)
    for h, ul, uh, cl, target in [
        (5, 0, 0, 929776, 4322), (6, 95491, 95492, 904826, 3475),
        (7, 345491, 345492, 876306, 3418), (8, 654508, 654509, 844326, 3977),
        (9, 904508, 904509, 809015, 4542)
    ]:
        x = Q(2*31416*(h+1), 100*10000)
        c = Q(cl, 10**6)
        check(1-x**2/2+x**4/24-x**6/720 > c)
        check((c+2*Q(ul,10**6))**2 > Q(target,10000)*(2+8*(1+c)*Q(uh,10**6)))


D = 10000
S = 100000


def cos_table():
    # floor of polynomial at 2*pi_lower*j/D, then reflect indices.
    pl = 3141592653589
    check(Q(pl,10**12) < 16*atan(5,12)-4*atan(239,5))
    check(16*atan(5,13)-4*atan(239,4) < Q(pl+1,10**12))
    check(Q(22,7)**22 / factorial(22) + Q(1,10**12) < Q(1,S))
    b = D*10**12
    coeff = [(-1)**i*(factorial(20)//factorial(2*i))*b**(20-2*i)
             for i in range(10,-1,-1)]
    values = []
    for j in range(D//2+1):
        sq = (2*pl*j)**2
        v = 0
        for t in coeff:
            v = v*sq+t
        values.append(v*S//(factorial(20)*b**20))
    return np.array(values+values[-2:0:-1], dtype=np.int64)


def windows(digits, lengths, tab):
    a = np.frombuffer(digits, dtype=np.uint8).astype(np.int32)-48
    idx = 1000*a[:-3] + 100*a[1:-2] + 10*a[2:-1] + a[3:]
    # cos at the first four digits has scalar error < 2/S + 4*pi/D
    # for either harmonic, including truncation and the table error.
    # This is < 128/S. The energy error is bounded by
    # 1.5*(2*sqrt(2)*128/S+2*(128/S)^2) < .006.
    e = Q(128,S)
    check(2*Q(1,S)+4*Q(22,7)/D < e)
    check(Q(3,2)*(2*Q(10,7)*e+2*e**2) < Q(6,1000))
    check(6*(len(idx)*(S+2)) < 2**63)
    totals = [np.r_[np.int64(0), np.cumsum(tab[(h*idx-shift)%D], dtype=np.int64)]
              for h in (1,2) for shift in (0,D//4)]
    for L in lengths:
        check(6*(L*(S+2))**2 < 2**63)
        val = sum(w*(arr[L:]-arr[:-L])**2 for arr,w in zip(totals,(2,2,1,1)))
        j = int(val.argmax())
        # Twice S^2*L^2 times the computed energy. Round the bound UP.
        upper = Q(int(val[j]), 2*(S*L)**2) + Q(6,1000)
        print(f"L={L}, windows={len(val)}, table-max start={j}, "
              f"energy upper <= {-(-upper*10**6//1)/10**6:.6f}")
        if L in (64,128,256):
            check(upper < Q(3418,10000))


if __name__ == "__main__":
    verify_separator()
    path = Path("workflows/experiments/data/pi_digits_4700000.txt")
    digits = path.read_bytes().strip()
    check(len(digits)==4700000 and digits.isdigit())
    windows(digits, (32,64,128,256), cos_table())
