"""Experiment on decimal digit series of pi. Python 3.10+, standard library.

Use the directory containing pi_grid_rigidity.py on the import path.
All coefficient lists have the constant term first. At start s and gap g,
X=A+t^g Y, Y=B+t^g Z, where A,B are the first two g-digit polynomials.
The ten series are 1,X,Y,Z,X^2,XY,XZ,Y^2,YZ,Z^2.
"""

from itertools import combinations_with_replacement
from math import gcd
from struct import Struct
from pi_grid_rigidity import machin

P = 32749
assert all(P % a for a in range(2, 182)) and 182**2 > P


def digits(count):
    lo, hi = machin(10**(count+12))
    assert lo//10**12 == hi//10**12
    text = str(lo//10**12)
    assert text[0] == "3" and len(text) == count+1
    return list(map(int, text[1:]))


def product(a, b):
    p = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i+j] += x*y
    return p


def degrees(x, y, z):
    """Yield degrees giving rank sum_i min(h,d_i) over F_P at each precision.

    At precision k the relation module has a polynomial basis with independent
    leading coefficient vectors and degrees d_i. Initially it is the standard
    basis. Store only its residuals (dot product with the ten series, divided
    by t^k, truncated modulo t^(N-k)). To require one more zero coefficient,
    use the shortest active row to clear the other constant residuals. Then
    multiply that pivot row by t. This generates precisely the next module,
    since after clearing, only the pivot multiplier must be divisible by t.
    Leading vectors stay independent by minimality of the pivot degree.
    Thus the degree of a nonzero combination is max_i(deg(multiplier_i)+d_i),
    so the kernel at width h has dimension sum_i max(0,h-d_i).
    """
    n = len(x)
    series = [x, y, z]
    r = [[1]+[0]*(n-1)] + series
    # Pack in base 2^16. Each coefficient of a digit product is <= 81*n,
    # so integer multiplication computes the exact convolution without carries.
    assert 81*n < min(65536, P)
    block = Struct(f"<{n}H")
    packed = [int.from_bytes(block.pack(*a), "little") for a in series]
    for a, b in combinations_with_replacement(packed, 2):
        r.append(list(block.unpack_from((a*b).to_bytes(4*n, "little"))))
    d = [0]*10
    for length in range(n, 0, -1):
        i = min((i for i in range(10) if r[i][0]), key=d.__getitem__)
        inv = pow(r[i][0], -1, P)
        tail = r[i][1:length]
        for j in range(10):
            if i != j:
                c = r[j][0]*inv % P
                r[j] = [(a-c*b) % P for a, b in zip(r[j][1:length], tail)]
        d[i] += 1
        # The pivot residual is unchanged apart from the unused last term.
        yield d.copy()


def primitive(row):
    d = gcd(*row)
    return [x//d for x in row] if d > 1 else row


def nullvector(rows, h):
    """Nonzero integral solution to rows*c=0 by fraction-free elimination."""
    pivots = []
    for row in rows:
        for i, p in pivots:
            if row[i]:
                row = primitive([p[i]*x-row[i]*y for x, y in zip(row, p)])
        if any(row):
            pivots.append((next(i for i, x in enumerate(row) if x), row))
    free = min(set(range(h)) - {i for i, _ in pivots})
    c = [int(j == free) for j in range(h)]
    for i, p in reversed(pivots):
        a = sum(x*y for x, y in zip(c, p))
        c = [x*p[i] for x in c]
        c[i] = -a
        c = primitive(c)
    assert any(c)
    return c if c[free] > 0 else [-x for x in c]


def relation(A, B, h):
    """Build and check c(XZ-Y^2)+uX+vY+wZ+d=0 for arbitrary tail Z."""
    g = len(A)
    assert len(B) == g and 1 <= h <= g
    # The low h coefficients of cB,cA determine -k,-w. The others
    # below t^g vanish by 2(g-h) constraints on h unknowns.
    rows = [[p[i-j] for j in range(h)] for p in (A, B) for i in range(h, g)]
    c = nullvector(rows, h)
    ca, cb = product(c, A), product(c, B)
    assert not any(ca[h:g]+cb[h:g])
    k, w = [-x for x in cb[:h]], [-x for x in ca[:h]]
    u = cb[g:]+[0]
    v = [-x-y for x, y in zip(ca[g:]+[0], k)]
    diff = [x-y for x, y in zip(product(B, w), product(A, k))]
    assert not any(diff[:g])
    d = diff[g:]+[0]
    # Since XZ-Y^2=AZ-BY, verify exact polynomial cancellation
    # of the Z and constant coefficients after both substitutions.
    V = v+[0]*g
    U = [0]*g+u
    L = [x+y-z for x, y, z in zip(U, V, cb+[0])]
    assert not any(x+y+z for x, y, z in zip(ca+[0]*(g+1), w+[0]*(2*g), [0]*g+L))
    assert not any(x+y+z for x, y, z in zip(product(u, A)+[0]*g, product(L, B),
                                            d+[0]*(2*g-1)))
    return c, u, v, w, d


def check():
    starts = (0, 17, 200)
    a = digits(600)
    exceptions = []
    checked = 0
    widths = {(s,n): [] for s in starts for n in (180,300)}
    for s in starts:
        for g in range(1, 51):
            x, y, z = [a[j:j+300] for j in (s, s+g, s+2*g)]
            assert len(z) == 300
            relation(x[:g], y[:g], 2*g//3+1)
            for n, d in enumerate(degrees(x, y, z), 1):
                # Independent c's give independent relations. The universal
                # upper bound on rank for h <= g is min(n, 10h, 7h+2g).
                rank, slope = 0, 10
                for h in range(1, g+1):
                    slope -= d.count(h-1)
                    rank += slope  # sum_i min(h,d_i)
                    checked += 1
                    if rank != min(n, 10*h, 7*h+2*g):
                        exceptions.append((s, g, n, h, rank))
                if n in (180, 300) and abs(g-3*n//20) <= 3:
                    widths[s,n].append(min(d))
    for (s,n), row in widths.items():
        g0 = 3*n//20
        print("s =", s, "N =", n, "g =", g0-3, "..", g0+3, "maximum independent widths", row)
    assert checked == 1147500
    print(checked, "ranks checked, exceptions (s,g,N,h,rank)", exceptions)
    assert exceptions == [(17, 11, 10, 1, 9), (17, 22, 10, 1, 9)]
    # At both exceptions, U is Z for g=11 and Y for g=22.
    # Since 22-3X+2U vanishes modulo t^5, its square vanishes modulo t^10.
    assert all(3*a[17+i]-2*a[39+i] == (22 if i == 0 else 0) for i in range(5))

    # A different finite exception persists even with unlimited precision.
    s, g = 14, 3
    x, y, z = [a[j:j+19] for j in (s, s+g, s+2*g)]
    assert x[:g] == [3, 2, 3] and y[:g] == [8, 4, 6]
    coeff = relation(x[:g], y[:g], 2)
    d = list(degrees(x, y, z))[-1]
    assert min(d) == 1 and sum(min(2, e) for e in d) == 19
    print("s = 14, g = 3, h = 2, N >= 19, rank 19/20, (c,u,v,w,d) =", coeff)


if __name__ == "__main__":
    check()
