"""An exact check for 20261229-remote-lists.md with integer and rational arithmetic.

Run python -B workflows/experiments/pi_remote_lists.py from the repository root.
No stored decimal expansion is used.
"""

from fractions import Fraction as Q
from math import gcd, lcm, prod, isqrt
from salikhov_mod5_support_20260906.linear_2adic import rec, seq


def qgcd(*x):
    return Q(gcd(*(v.numerator for v in x)), lcm(*(v.denominator for v in x)))


def qlcm(*x):
    return Q(lcm(*(v.numerator for v in x)), gcd(*(v.denominator for v in x)))


def series(m):
    # Logarithmic differentiation of (1+6z+25z^2)^(2m)/(1-25z)^(3m+1)
    v = [1]
    for k in range(m // 2):
        a = (87 * m + 25 + 19 * k) * v[k]
        if k >= 1:
            a += (250 * m + 150 + 125 * (k - 1)) * v[k - 1]
        if k >= 2:
            a += 625 * (k - 1 - m) * v[k - 2]
        t, r = divmod(a, k + 1)
        assert not r
        v.append(t)
    return v


def rows(N, M):
    primes = [
        p for p in range(3, 4 * M, 2) if all(p % d for d in range(3, isqrt(p) + 1, 2))
    ]
    a, b = seq(M)
    w, g, R, H = {}, {}, {}, {}
    D = lcm(*range(1, 4 * N - 3))
    for m in range(N, M + 1):
        D = lcm(D, *range(4 * m - 3, 4 * m + 1))
        phi = prod(
            p
            for p in primes
            if p > max(5, isqrt(3 * m)) and 2 * (m % p) >= p and 3 * (m % p) < 2 * p
        )
        w[m] = Q(D, phi * 2 ** (2 * m + 5 * m // 2 - 2))
        g[m] = b[m] * w[m]
        r = -a[m] * w[m]
        assert g[m] > 0 and r % 8 == 0
        R[m] = int(r)
        shell = [p for p in primes if 3 * m < p < 4 * m]
        H[m] = prod(shell)
        v = series(m)
        for p in shell:
            z = (
                20
                * (-1) ** ((p - 1) // 2)
                * pow(2, 2 - 2 * m - 5 * m // 2, p)
                * (D // (p * phi))
                * v[(4 * m - 1 - p) // 2]
            )
            assert D % (p * phi) == 0 and R[m] % p == z % p
    return w, g, R, H


def arctan_interval(d):
    # Alternating series for arctan(1/d) after an even number of terms.
    u = Q(0)
    power = d
    for i in range(700):
        u += Q((-1) ** i, (2 * i + 1) * power)
        power *= d * d
    return u, u + Q(1, 1401 * power)


def check_run(N, M):
    w, g, R, H = rows(N, M)
    J = Q(1)
    fmin = cmin = None
    for i in range(N, M - 1):
        j, k = i + 1, i + 2
        # Lower bound on the determinant lattice at N pulled back from i,j,k.
        # Allow one missing prime globally when comparing to fmax below.
        f = 64 * qgcd(g[i], g[j], g[k]) * gcd(H[i], H[j], H[k]) / abs(J)
        fmin = f if i == N else qlcm(fmin, f)
        for x, y in [(i, j), (i, k), (j, k)]:
            delta = abs(R[x] * g[y] - R[y] * g[x])
            if not delta:
                continue
            c = 8 * qgcd(H[x] * g[y], H[y] * g[x]) / delta
            cmin = c if cmin is None else qlcm(cmin, c)
        if i + 3 <= M:
            t = rec(i)
            a = [Q(t[z], 1) / w[i + z] for z in range(4)]
            v = [int(x / qgcd(*a)) for x in a]
            assert (
                sum(v[z] * g[i + z] for z in range(4))
                == sum(v[z] * R[i + z] for z in range(4))
                == 0
            )
            assert gcd(*(8 * H[i + z] * v[z] for z in range(4))) > 5 * (4 * M) * sum(
                map(abs, v)
            ), i
            J *= -Q(v[0], v[3])
    deltas = [
        abs(R[x] * g[y] - R[y] * g[x])
        for x, y in [(N, N + 1), (N, N + 2), (N + 1, N + 2)]
    ]
    fmax = 5 * sum(deltas)
    cmax = 1 + 5 * (g[N] + g[N + 1]) / deltas[0]
    assert fmin > 4 * M * fmax and cmin > 4 * M * cmax
    s = 8 / qgcd(*(g[m] / H[m] for m in range(N, M + 1)))
    # Removing a whole row from the translation conditions costs
    # only a power of two. Removing a single odd prime thus costs nothing.
    for i in range(N, M + 1):
        ratio = s * qgcd(*(g[m] / H[m] for m in range(N, M + 1) if m != i)) / 8
        assert ratio.denominator == 1 and ratio.numerator.bit_count() == 1
    center = R[M] / g[M]
    radius = 5 / g[M]
    assert 2 * radius < s
    assert all(abs(g[m] * center - R[m]) + radius * g[m] <= 5 for m in range(N, M + 1))
    # Separate non-vacuity check only. Machin's identity certifies that pi
    # belongs. Neither endpoint enters the exclusion search.
    lo, hi = arctan_interval(5)
    L, U = arctan_interval(239)
    for endpoint in (16 * lo - 4 * U, 16 * hi - 4 * L):
        assert 3 < endpoint < 4
        assert all(abs(g[m] * endpoint - R[m]) <= 5 for m in range(N, M + 1))
    return center, radius, s


def ceil(x):
    return -((-x.numerator) // x.denominator)


def words(ell):
    # Enumerate exactly the length-ell words using at most three ordered pairs.
    def extend(prefix, last, left, edges):
        if not left:
            yield prefix
            return
        if len(edges) == 3:
            for a, c in edges:
                if a == last:
                    yield from extend(10 * prefix + c, c, left - 1, edges)
        else:
            for c in range(10):
                yield from extend(10 * prefix + c, c, left - 1, edges | {(last, c)})

    return [word for a in range(10) for word in extend(a, a, ell - 1, set())]


def candidates(x, t, s, first, K, j, ell, allowed):
    base = (10**j * (x + first * s)) % 1
    step = (10**j * s) % 1
    slack = t * 10**j
    near = step.limit_denominator(K)
    a, q = near.numerator, near.denominator
    inv = pow(a, -1, q)
    C = int(q * base)
    extra = ceil(q * ((K - 1) * abs(step - near) + slack))
    H = 10**ell
    # Second check uses outward rounding. In units 1/U all accumulated
    # errors, including the center tolerance, are at most W.
    U = 10000 * K * H
    c, d = int(U * base), int(U * step)
    W = K + ceil(U * slack)
    hi0 = U // H
    out = set()
    for word in allowed:
        lo = q * word // H - C - extra
        hi = q * (word + 1) // H - C + extra
        target = word * hi0
        for n in range(lo, hi + 1):
            k0 = (inv * n) % q
            for k in range(k0, K, q):
                r = (c + k * d - target + W) % U
                if r <= hi0 + 2 * W:
                    out.add(k)
    return out


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    N, M = 100, 200
    x, t, s = check_run(N, M)
    first = ceil((3 - x - t) / s)
    last = (4 - x + t) // s
    K = last - first + 1
    assert x + first * s - t > 3 and x + last * s + t < 4
    print("Center shifts", K, flush=True)
    assert K == 1857228999360 and 4 * M < 1000 < (3 * N) ** 2
    tables = {ell: words(ell) for ell in (11, 12, 13)}
    for ell, expected in [(11, 25840), (12, 38890), (13, 59950)]:
        assert len(tables[ell]) == len(set(tables[ell])) == expected
    for partition in ("equal", "full"):
        previous = set()
        sizes = []
        j = 600
        while j < 800:
            ell = (
                13 if partition == "equal" else 11 if j in (636, 743, 778, 789) else 12
            )
            if j + ell > 800:
                break
            found = candidates(x, t, s, first, K, j, ell, tables[ell])
            print(j, ell, len(found), len(found & previous), flush=True)
            assert not previous & found
            previous.update(found)
            sizes.append(len(found))
            j += ell
        assert (len(sizes), j) == ((15, 795) if partition == "equal" else (17, 800))
    print(
        "Passed, at most one admissible block per shift in each partition.", flush=True
    )


if __name__ == "__main__":
    main()
