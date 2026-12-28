"""Exact certificate for the modified Salikhov recurrence and a numerator gcd experiment.
Python 3.10+, standard library. Run python pi_salikhov_gcd.py [maximum_N].

P_0,...,P_3 in the same normalization as
https://sites.math.rutgers.edu/~zeilberg/tokhniot/oSALIKHOVpi3.txt
The minus signs below account for the external factor (-1)^(n+1)
in Zeilberger and Zudilin's I_n, https://arxiv.org/pdf/1912.06345, (1).

Put y=x^2, G=y^2+6y+25, D=25-y, B=y G^2/D^3 and R_n=5 B^n/D.
We exhibit d/dx [B^n x G T(y)/D^9] = sum_i (-1)^i P_i(n) R_(n+i)
for some degree <=12 polynomial T. Multiplying by D^10/B^n gives
    A T + y C T' = S,
    A=(2n+1)GD+(4n+2)y G'D+(18+6n)y G,     C=2GD,
    S=5 sum_i (-1)^i P_i(n) y^i G^(2i) D^(9-3i).
In particular the operator sends y^j to y^j(A+jC).
At each step scale the residual by its nonzero pivot 625(2n+1+2j)
and subtract this image times the old residual coefficient at j.
After 13 steps each residual coefficient in y has degree <=9+13=22
in n. Vanishing at n=0,...,22 proves the identity, with only nonzero
pivots for n>=0. The primitive vanishes at x=0 and at -1+2i, -1-2i
because of xG. Thus integration gives the homogeneous recurrence,
including separately for the two paths from zero.
"""


from collections import Counter
from fractions import Fraction
from math import gcd
import sys


def coefficients(n):
    return (
        -1024*(2*n+5)*(2*n+3)*(2*n+1)*(n+2)*(n+1)
        *(559455*n**4+5637736*n**3+21207869*n**2+35294652*n+21926016),
        64*(2*n+5)*(2*n+3)*(n+2)
        *(1208982255*n**6+14601112006*n**5+71554462078*n**4
          +181444545414*n**3+250049018747*n**2+176898555884*n+50159702880),
        -6*(2*n+5)
        *(440102548665*n**8+7075613606958*n**7+49182254436312*n**6
          +192978557313766*n**5+467319046780891*n**4+714892923466956*n**3
          +674376299494052*n**2+358497976451216*n+82191375084672),
        3*(4*n+11)*(3*n+8)*(3*n+7)*(4*n+9)*(n+3)
        *(559455*n**4+3399916*n**3+7651391*n**2+7554302*n+2760952)
    )


def multiply(f, g):
    result = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            result[i+j] += a*b
    return result


def verify(n):
    G, D = [25, 6, 1], [25, -1]
    GD = multiply(G, D)
    yGprimeD = [0] + multiply([6, 2], D)
    A = [(2*n+1)*a + (4*n+2)*b + (18+6*n)*c
         for a, b, c in zip(GD, yGprimeD, [0]+G)]
    S = [0]*16
    for i, p in enumerate(coefficients(n)):
        term = [0]*i + [5*(-1)**i*p]
        for factor in [G]*(2*i) + [D]*(9-3*i):
            term = multiply(term, factor)
        for j, value in enumerate(term):
            S[j] += value
    for j in range(13):
        image = [a + 2*j*g for a, g in zip(A, GD)]
        pivot, lead = image[0], S[j]
        S = [pivot*v for v in S]
        for i, value in enumerate(image):
            S[i+j] -= lead*value
    if any(S):
        raise ArithmeticError((n, S))


def interpolate(values):
    """Newton interpolation on 0, ..., len(values)-1. Low degrees first."""
    result = [Fraction(0)]*len(values)
    basis = [Fraction(1)]
    for j in range(len(values)):
        for i, coef in enumerate(basis):
            result[i] += coef*values[0]
        basis = [c/(j+1) for c in multiply(basis, [-j, 1])]
        values = [b-a for a, b in zip(values, values[1:])]
    assert all(c.denominator == 1 for c in result)
    return list(map(int, result))


def cancel_quartic():
    # Q(X+1) in the note, from the first recurrence coefficient.
    divisor = [21926016, 35294652, 21207869, 5637736, 559455]
    for j in (2, 3):
        values = []
        for n in range(19):  # degree at most 18
            a, b = coefficients(n), coefficients(n+1)
            values.append(b[0]*a[j] - a[1]*b[j-1])
        poly = interpolate(values)
        while len(poly) >= len(divisor):
            scale, rem = divmod(poly[-1], divisor[-1])
            assert rem == 0
            start = len(poly)-len(divisor)
            for i, c in enumerate(divisor):
                poly[start+i] -= scale*c
            leading = poly.pop()
            assert leading == 0
        assert not any(poly)


def scales(limit):
    """Return D_n/D_(n-1) and Phi_n. See arXiv:1912.06345, Lemmas 2-3."""
    inc = [1]*(limit+1)
    phi = [1]*(limit+1)
    composite = bytearray(4*limit+1)
    for p in range(2, 4*limit+1):
        if composite[p]:
            continue
        for m in range(p*p, 4*limit+1, p):
            composite[m] = 1
        e = p
        while e <= 4*limit:
            inc[(e+3)//4] *= p
            e *= p
        if p > 5:
            stop = min(limit+1, (p*p+2)//3)
            for start in range(0, stop, p):
                for n in range(start+(p+1)//2, min(stop, start+(2*p+2)//3)):
                    phi[n] *= p
    return inc, phi


def numerators(limit):
    inc, phi = scales(limit)
    # a_n is the rational part of I_n. Store A_n = -D_n a_n.
    last = [0, 11272*4, 6156093056*8]
    for n in range(1, limit+1):
        if n <= 2:
            A = last[n]
        else:
            p = coefficients(n-3)
            x, y, z = last
            A, rem = divmod(-inc[n]*((x*p[0]*inc[n-2] + y*p[1])*inc[n-1] + z*p[2]), p[3])
            assert rem == 0
            last = [y, z, A]
        R, rem = divmod(A, phi[n] << (2*n+5*n//2-2))
        assert not rem and R > 0
        if n == 9:
            assert R == 2046899795429258280182948238163553807392
        v = (R & -R).bit_length() - 1
        bound = n.bit_length() + 2 + (n % 2) - n.bit_count()
        assert v >= bound >= 3 and (not n % 2 or v == bound)
        yield R


def go(N):
    prev = None
    pair = [0]
    for r in numerators(20*N):
        if prev is not None:
            pair.append(gcd(prev, r))
        prev = r
    print("N  G_2  G_4  G_10  G_20")
    counts = [Counter() for _ in range(4)]
    for n in range(1, N+1):
        row = tuple(gcd(*pair[n:k*n]) for k in (2, 4, 10, 20))
        for c, v in zip(counts, row):
            c[v] += 1
        assert row[3] == 8
        if n <= 5 or n % 50 == 0 or n == N:
            print(n, *row)
    for k,c in zip((2,4,10,20),counts):
        print(f"k={k} gcd:count",dict(sorted(c.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that verification is enabled.")
    for n in range(23):
        verify(n)
    cancel_quartic()
    print("All 16 residual polynomials vanish at 23 nodes (degree <=22).")
    print("Both polynomial divisions have integral quotients and zero remainder.")
    go(int(sys.argv[1]) if len(sys.argv) > 1 else 100)
