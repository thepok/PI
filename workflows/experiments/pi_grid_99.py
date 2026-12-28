"""Prove a uniform upper bound for the translated-grid score of 99-avoiders.

Python 3.10+ and python-flint. All final estimates use integer arithmetic.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, prod

from flint import fmpz_mat

Q = 3**65
SCALE = 99_000
U = SCALE * Q
P = 9 * U // 1000
BETA = 98 * U // 99
T = 9 * U // 10 + BETA // 10
LAST = (T - 99 * U // 100 + SCALE * 10**27,
        T - BETA, U - BETA - SCALE * 10**29)
POW = [10**j for j in range(52)]
MOD = [x % Q for x in POW]


def blocks(gaps):
    """Merge a gap if doing so improves the geometric mean mesh."""
    m, budget = len(gaps)+1, 31
    for g in sorted(gaps):
        if m*g > budget:
            break
        budget -= g
        m -= 1
    spans, starts = [], [0]
    width = 0
    for gap in gaps:
        if gap*m <= budget:
            width += gap
        else:
            spans.append(width)
            starts.append(starts[-1]+width+gap)
            width = 0
    spans.append(width)
    return tuple(starts), tuple(spans)


@lru_cache(maxsize=16384)
def errors(starts, spans):
    """Scaled coordinate widths of a centered fundamental cell."""
    n = len(starts)
    scales = [POW[w] for w in spans]
    if n == 1:
        return (SCALE*scales[0],)
    slope = [MOD[s] for s in starts]
    a = [[x*c for x, c in zip(slope, scales)]]
    for j in range(1, n):
        row = [0]*n
        row[j] = Q*scales[j]
        a.append(row)
    reduced = fmpz_mat(a).lll()
    rows = [[int(v) for v in row] for row in reduced.tolist()]
    # Verify membership and covolume independently of reduction quality.
    if abs(int(reduced.det())) != Q**(n-1)*prod(scales):
        raise ArithmeticError("wrong determinant")
    for row in rows:
        t, r = divmod(row[0], scales[0])
        if r or any((row[i]-t*a[0][i]) % (Q*scales[i]) for i in range(1,n)):
            raise ArithmeticError("wrong lattice")
    return tuple(SCALE*sum(map(abs, col)) for col in zip(*rows))


def moment(r):
    """Lower bound for odd order, upper bound for even order, units U**r."""
    sign = 1 if r % 2 == 0 else -1
    total = 0
    # Subtract two from every gap >=3. The last event is at most 51.
    for js in combinations(range(1, 52-2*(r-1)), r-1):
        gaps = tuple(j-i+2 for i, j in zip((0,)+js, js))
        length = sum(gaps)
        weights = LAST[max(0, length-49):]
        copies = max(0, 49-length)
        e = errors(*blocks(gaps))
        # Sum over the terminal positions compatible with these gaps.
        delta = sign * e[-1]
        z = copies*max(0,P+delta)+sum(max(0,w+delta) for w in weights)
        for h in e[:-1]:
            z *= max(0,P+sign*h)
        total += z * P**(r-len(e))
    return total


def exact_iid(r):
    return (P**r*comb(49-2*(r-1), r) +
            P**(r-1)*sum(w*comb(j-2*(r-1), r-1)
                         for j,w in enumerate(LAST,49)))


def bound():
    """Report one-sided bounds, rounding probabilities away from the claim."""
    total = U**6
    for r in range(1,7):
        a = moment(r)
        sign = (-1)**r
        error = sign*(a-exact_iid(r))
        if error < 0:
            raise ArithmeticError("incorrect comparison")
        total += sign*a*U**(6-r)
        print("order", r, "error in trillionths <=", -(-error*10**12//U**r),
              "running bound in trillionths <=", -(-total*10**12//U**6),
              flush=True)
    if total * 10**12 > 624993012613 * U**6:
        raise ArithmeticError("insufficient bound")
    print("All levels k >= 65 ruled out.")



def ceildiv(a, b):
    return -(-a//b)


def construct():
    """Lower bounds via the half-cell construction, with k=3 treated separately."""
    if any(sum("99" not in str((40*a+c)*10**5//1080).zfill(5) for a in range(27))
           < 22 for c in (1, 3)) or 44*6 > 270:
        raise ArithmeticError("level 3 failed")
    A = [1, 10]
    for j in range(2, 60):
        A.append(9*(A[-1]+A[-2]))
    gaps = [1, 9]+[8*A[n-1]+9*A[n-2] for n in range(2,60)]
    for k in range(4,65):
        q, u = 3**k, (k+2)//3
        G = 10**u
        N = q*G
        L = len(str(100*N-1))
        if 3*(L+1) > G or 2*N >= 99*10**len(gaps):
            raise ArithmeticError("insufficient space or gap levels")
        missing = 0
        for n, g in enumerate(gaps):
            d = 99*10**n
            missing += g*max(0,ceildiv(2*N-d,2*d))
        s = ceildiv(N-missing,G)
        if 8*s < 5*q or 3*(8*s-5*q)**2 < 64*q*u:
            raise ArithmeticError("lower estimate insufficient")
        if k in (4,63,64):
            print("level", k, "guaranteed score", s, "of", q,
                  "fraction in trillionths >=", s*10**12//q, flush=True)


if __name__ == "__main__":
    construct()
    bound()
