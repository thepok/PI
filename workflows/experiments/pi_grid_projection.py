"""Seven shifted rational approximants, exact finite check. Python 3.10+.

All integer bounds. Four offsets at the certified decimal cutoff.
Finite calibration only, independent of asymptotic cutoffs.
"""
from itertools import permutations
from math import gcd, isqrt, prod

from pi_grid_rigidity import machin
from pi_salikhov_gcd import interpolate
from salikhov_mod5_support_20260906.linear_2adic import seq


def resultant(t):
    """Res_X(chi(X), chi(tX)) by the Sylvester determinant."""
    chi = [108, -2359989, 138304, -2048]
    rows = []
    for z in (1, t):
        coeffs = [x*z**(3-i) for i, x in enumerate(chi)]
        rows.extend([0]*j + coeffs + [0]*(2-j) for j in range(3))
    total = 0
    for p in permutations(range(6)):
        inversions = sum(p[j] > p[i] for i in range(6) for j in range(i))
        total += (-1)**inversions * prod(row[i] for row, i in zip(rows, p))
    return total


def ratios():
    # Degree <= 9. Divide out the three diagonal root ratios.
    f = interpolate([resultant(t) for t in range(10)])
    for _ in range(3):
        q = [f[-1]]
        for x in f[-2:0:-1]:
            q.append(x+q[-1])
        assert f[0]+q[-1] == 0
        f = q[::-1]
    content = gcd(*f)*(1 if sum(f) > 0 else -1)
    f = [x//content for x in f]
    assert len(f) == 7 and all(f) and f == f[::-1] and sum(f) > 0
    print("f =", f)
    print("f(1) =", sum(f), "norm =", sum(map(abs, f)))
    return f


def cutoffs(end):
    """Certify m_n by bracketing 10^(2 omega)=108 Lambda^3/2048."""
    D = 10**7

    def chi(x):
        return ((108*x-2359989*D)*x+138304*D**2)*x-2048*D**3

    a, b = 20000*D, 22000*D
    while a+1 < b:
        mid = (a+b)//2
        if chi(mid) > 0:
            b = mid
        else:
            a = mid
    assert chi(a) < 0 < chi(b)
    m = 0
    lo = hi = threshold = 1
    yield m
    for _ in range(end):
        lo *= 108*a**3
        hi *= 108*b**3
        threshold *= 2048*D**3
        while threshold*100 <= lo:
            m += 1
            threshold *= 100
        assert threshold <= lo < hi < threshold*100
        yield m


def magnitude(counts):
    """Enclose 10^6 * |mean of e(d/10)| between consecutive integers."""
    # 4 cos(2 pi k/10) = a + b sqrt(5).
    table = [(4, 0), (1, 1), (-1, 1), (1, -1), (-1, -1), (-4, 0)]
    x = y = 0
    for i, c in enumerate(counts):
        for j, d in enumerate(counts):
            k = abs(i-j)
            a, b = table[min(k, 10-k)]
            x += a*c*d
            y += b*c*d
    D = 10**30
    r = isqrt(5*D*D)
    den = 4*D*sum(counts)**2
    bounds = [isqrt((D*x+y*t)*10**12//den) for t in (r, r+1)]
    assert bounds[0] == bounds[1]
    return bounds[0]


def check():
    f = ratios()
    start, end = 64, 1024
    Q = 10**26
    assert sum(map(abs, f))*10**7 < Q
    K = 6*end+100
    scale = 10**K
    lo, hi = machin(scale)
    marker = 3*scale+sum(10**(K-k*k) for k in range(2, 1+isqrt(K)))
    a, b = seq(end+6)
    y = [-x/z for x, z in zip(a, b)]
    raw = [v.numerator*scale//v.denominator + marker-lo for v in y]
    m = list(cutoffs(end))
    hits = []
    checked = 0
    for n in range(start, end):
        if n & (n-1) == 0:
            real = [0]*10
            control = [0]*10
        B = 10**(m[n]+4)
        main_digits = [B*c*v.numerator//(sum(f)*v.denominator)
                       for c, v in zip(f, y[n:n+7])]
        alt_digits = [B*c*z//(scale*sum(f)) for c, z in zip(f, raw[n:n+7])]
        readings = [B*Q*v.numerator//(v.denominator*sum(f)) for v in y[n:n+7]]
        for j in range(4):
            p = m[n]+j
            power = 10**p
            u = [t//10**(4-j) % Q for t in readings]
            prediction = sum(x*z for x, z in zip(f, u)) % Q
            first = sum(d//10**(3-j) for d in main_digits) % 10
            alt = sum(d//10**(3-j) for d in alt_digits) % 10
            real[first] += 1
            control[alt] += 1
            for bound in (lo, hi):
                err = (prediction*scale-Q*power*bound) % (scale*Q)
                assert min(err, scale*Q-err)*10**6 < scale*Q
            assert (hi-lo)*power*10**7 < scale
            checked += 1
            if 1231*Q < 10000*prediction < 1289*Q and u[0] < Q//2:
                digit = (power*1000*lo//scale) % 1000
                assert digit == (power*1000*hi//scale) % 1000
                assert 123 <= digit <= 128
                hits.append((n, j, p, digit))
        if n & (n+1) == 0:
            print("N =", (n+1)//2, "millionths", magnitude(real), magnitude(control))
            assert magnitude(real) < 100000 < magnitude(control)
    print(checked, "projections checked,", len(hits), "hits (n, j, p, digits)")
    print(hits)


if __name__ == "__main__":
    check()
