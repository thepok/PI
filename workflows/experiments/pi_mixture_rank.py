"""Experiment on all complex combinations of two or three pi Hankel matrices.
Python 3.10+, standard library. Run alongside pi_grid_rigidity.py.

For t starts, h=n-t+1 columns, the maximal minors are homogeneous forms
of degree h in t variables. Their number D=binom(n,t-1) equals the dimension
of this space. We evaluate them at D integral points. Nonsingularity modulo
a prime proves they span over C, so no common projective zero exists, even at
infinity. For t=2 this in particular certifies coprimality of the affine
minors, and also examines infinity through their full homogeneous span.
"""

from itertools import combinations
from math import comb, isqrt

from pi_grid_rigidity import machin

if not __debug__:
    raise RuntimeError("Run without -O to keep the certificate checks enabled.")

P = 65537
assert all(P % k for k in range(2, isqrt(P)+1))


def digits(count):
    lo, hi = machin(10**(count+12))
    assert lo//10**12 == hi//10**12
    s = str(lo//10**12)
    assert len(s) == count+1 and s[0] == "3"
    return list(map(int, s[1:]))


def minors(z, n, h):
    """Maximal minors up to a common nonzero scalar and fixed column signs.

    Compute a basis of the left kernel by reducing the transpose. Its
    complementary 1x1 or 2x2 minors give the answer. Indeed, for a reduced
    matrix [I A] the kernel basis is [-A^T I], so expanding at the identity
    columns gives corresponding minors of A. The sign of each complementary
    minor is the sign of the permutation listing the chosen indices first,
    up to one common sign. Thus it can be ignored in a rank test.
    """
    r = [z[i:i+n] for i in range(h)]
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k, h) if r[i][j]), None)
        if i is None:
            continue
        r[i], r[k] = r[k], r[i]
        inv = pow(r[k][j], -1, P)
        row = r[k] = [x*inv % P for x in r[k]]
        for i in range(h):
            c = r[i][j]
            if i != k and c:
                r[i] = [(x-c*y) % P for x, y in zip(r[i], row)]
        pivots.append(j)
        if len(pivots) == h:
            break
    if len(pivots) < h:
        return None
    kernel = []
    for j in range(n):
        if j in pivots:
            continue
        v = [0]*n
        v[j] = 1
        for i, k in enumerate(pivots):
            v[k] = -r[i][j] % P
        kernel.append(v)
    if n-h == 1:
        return kernel[0]
    v, w = kernel
    return [(v[i]*w[j]-v[j]*w[i]) % P for i, j in combinations(range(n), 2)]


def nonsingular(rows):
    for j in range(len(rows)):
        i = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if i is None:
            return False
        rows[i], rows[j] = rows[j], rows[i]
        inv = pow(rows[j][j], -1, P)
        tail = rows[j][j+1:]
        for i in range(j+1, len(rows)):
            c = rows[i][j]*inv % P
            if c:
                rows[i][j+1:] = [(x-c*y) % P for x, y in zip(rows[i][j+1:], tail)]
    return True


def certify(a, n, starts):
    t = len(starts)
    assert t in (2, 3) and len(set(starts)) == t
    h = n-t+1
    assert 1 <= h < P and min(starts) >= 0 and max(starts)+n+h-1 <= len(a)
    m = []
    for x in range(h+1):
        for y in range(h-x+1 if t == 3 else 1):
            weights = (1, x, y)[:t]
            z = [sum(w*a[s+j] for w, s in zip(weights, starts)) % P
                 for j in range(n+h-1)]
            row = minors(z, n, h)
            if row is None:
                return False
            m.append(row)
    assert len(m) == comb(n, t-1) and all(len(row) == len(m) for row in m)
    return nonsingular(m)


def check():
    a = digits(400)
    n = 10
    offsets = (*range(n+1), 17, 200)
    for t in (2, 3):
        count = 0
        for starts in combinations(offsets, t):
            assert certify(a, n, starts), (n, starts)
            count += 1
        print("n =", n, "t =", t, "h =", n-t+1, "certificates", count)

    for n, starts in [(24, (0, 1, 2)), (24, (0, 17, 200)), (24, (0, 24, 48)),
                      (64, (0, 1)), (64, (0, 17)), (64, (17, 200))]:
        assert certify(a, n, starts), (n, starts)
        print("n =", n, "starts", starts, "certified h =", n-len(starts)+1)

    # At n=5 there are genuine failures already over Q. Prove the maximum
    # by a witness at h=n-t+1 and a certificate on the first n-1 rows for
    # h-1 columns. No column in either counterexample vanishes individually.
    n = 5
    for starts, weights, v in [
        ((101, 193), (1, -1), (0, 1, -1, 1)),
        ((23, 55, 236), (-1, 2, -1), (1, -1, -1)),
    ]:
        h = n-len(starts)+1
        z = [sum(w*a[s+j] for w, s in zip(weights, starts)) for j in range(n+h-1)]
        assert len(v) == h and any(v) and all(any(z[j:j+n]) for j in range(h))
        assert all(sum(v[j]*z[i+j] for j in range(h)) == 0 for i in range(n))
        assert certify(a, n-1, starts)
        if len(starts) == 3:
            # Even the larger h=4 works for every constituent pair.
            assert all(certify(a, n, pair) for pair in combinations(starts, 2))
        print("n =", n, "starts", starts, "maximum h =", h-1,
              "weights", weights, "kernel", v, "sequence", z)


if __name__ == "__main__":
    check()
