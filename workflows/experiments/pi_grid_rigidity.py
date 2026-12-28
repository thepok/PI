"""Finite check of simultaneous Salikhov grids, N=100. Python 3.10+.

For x in [3,4], if ||g_n x / 8|| <= 10^-80 throughout [100,2000],
all the rounded numerators must equal R_n. This uses a stricter tolerance
than the asymptotic theorem. The final section checks pi independently.
"""
from fractions import Fraction
from math import gcd, prod
from pi_salikhov_gcd import scales, coefficients, numerators

N = 100
END = 20*N
T = 10**80


def v2(a):
    assert a
    return (a & -a).bit_length() - 1


def grid():
    inc, phi = scales(END)
    # Generate b from its own recurrence. Scale by w_n to obtain g_n=A_n/4^n.
    b = [Fraction(1, 4), Fraction(1196), Fraction(18662336)]
    A = [1]
    D = 1
    w = [4]
    for n in range(1, END+1):
        D *= inc[n]
        if n > 2:
            p = coefficients(n-3)
            b.append(-sum(p[j]*b[n-3+j] for j in range(3))/p[3])
        w.append(Fraction(D, phi[n] << (2*n+5*n//2-2)))
        An = b[n]*w[n]*4**n
        assert An.denominator == 1 and An > 0
        A.append(An.numerator)
    return A, w


def force_line(A, w, R):
    drop = 0
    worst = 0
    for n in range(N, END-2):
        p = coefficients(n)
        ratios = [w[j+1]/w[j] for j in range(n, n+3)]
        factor = w[n]*prod(a.numerator for a in ratios[:2])
        weights = [factor*p[i]/w[n+i] for i in range(4)]
        assert all(q.denominator == 1 for q in weights)
        weight = sum(map(abs, weights))
        assert weight*8 < T
        worst = max(worst, weight)
        assert sum(weights[i]*R[n+i] for i in range(4)) == 0
        assert sum(weights[i]*Fraction(A[n+i], 4**(n+i)) for i in range(4)) == 0
        # Exact decrease in valuation of det[R,g,r] at this step.
        drop += v2(weights[3].numerator)-v2(weights[0].numerator)
    print("largest recurrence weight sum", worst)
    Hmin = drop-2*END
    # Subtract x*g from r. Every term in the 3x3 determinant has a factor <=8/T.
    rows = range(N, N+3)
    g = {j: Fraction(A[j], 4**j) for j in rows}
    assert Hmin > 0
    assert 6*max(R[j] for j in rows)*max(g.values())*8 < T*2**Hmin
    print("minimum v2 of a nonzero first determinant", Hmin)
    i, j = N, N+1
    delta = R[i]*g[j]-R[j]*g[i]
    assert delta
    m = 1 << (END.bit_length()-1)
    Emin = 2*m-v2(A[m])-2*j
    assert Emin > 0
    assert 4*abs(delta)+(R[i]+R[j])*Fraction(8, T) < 2**Emin
    print("minimum v2 of a nonzero second determinant", Emin)
    assert gcd(*R[N:]) == 8
    # r=cR, 8|r, hence c is integral. First row and 3<=x<=4 force c=1.
    assert 3*g[i]-Fraction(8, T) > 0 and 4*g[i]+Fraction(8, T) < 2*R[i]
    assert 16*4**END*10**8800 < A[END]*T


def machin(scale):
    """Fixed point enclosure with outward rounding and an alternating tail."""
    def atan(k):
        a = b = j = 0
        power = scale//k
        while power:
            t = power//(2*j+1)
            if j % 2:
                a -= t+1
                b -= t
            else:
                a += t
                b += t+1
            j += 1
            power //= k*k
        return a-1, b+1
    a, b = atan(5)
    c, d = atan(239)
    return 16*a-4*d, 16*b-4*c


def check_actual(A, R):
    scale = 10**9200
    lo, hi = machin(scale)
    assert 3*scale < lo < hi < 4*scale
    for n in range(N, END+1):
        den = scale*4**n
        err = max(abs(v*A[n]-den*R[n]) for v in (lo, hi))
        assert err*T <= 8*den
    print("pi passes all 1901 grids")
    # Any passing x is within 10^-8800 of pi by the last row.
    margin = scale//10**8800
    unit = scale//10**8790
    prefix = (lo-margin)//unit
    assert prefix == (hi+margin)//unit
    print("all passing reals have the same first 8790 fractional digits")
    # A three-pair tail after the first 8000 digits, isolated 1 at square sites.
    start = lo//10**1200
    assert start == hi//10**1200
    y = start*10**1200 + sum(10**(1200-j*j) for j in range(1, 35))
    # The omitted tail contributes less than one unit after scaling.
    for n in range(N, END+1):
        den = 8*scale*4**n
        a = (y*A[n]) % den
        if a*T > den and (den-a-A[n])*T > den:
            print("8000-digit control rejected at index", n)
            return
    raise ArithmeticError("control not rejected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that verification is enabled.")
    A, w = grid()
    R = [0, *numerators(END)]
    force_line(A, w, R)
    check_actual(A, R)
