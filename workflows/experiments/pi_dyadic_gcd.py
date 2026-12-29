"""Exact seeds for the common divisor on [N, 2N). Python 3.10+."""

from fractions import Fraction as Q
from math import gcd, isqrt
from salikhov_mod5_support_20260906.linear_2adic import seq
from pi_salikhov_gcd import numerators


# Pairs of rational or integral coefficients in Q(i).
def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def inv(z):
    a, b = z
    t = Q(1, a * a + b * b)
    return t * a, -t * b


def power(x, n):
    if n < 0:
        return power(inv(x), -n)
    y = (1, 0)
    for _ in range(n):
        y = mul(y, x)
    return y


beta = (-1, 2)
den = add((25, 0), mul((-1, 0), power(beta, 2)))


def residue(k):
    # Taylor coefficients around beta in ascending order.
    size = 2 * k

    def product(*polys):
        h = [(1, 0)]
        for f in polys:
            v = [(0, 0)] * min(size, len(h) + len(f) - 1)
            for i, z in enumerate(h):
                for j, w in enumerate(f[: size - i]):
                    v[i + j] = add(v[i + j], mul(z, w))
            h = v
        return h

    D = [den, mul((-2, 0), beta), (-1, 0)]
    G = [
        add(mul((4, 0), power(beta, 3)), mul((12, 0), beta)),
        add(mul((6, 0), power(beta, 2)), (6, 0)),
        mul((4, 0), beta),
        (1, 0),
    ]
    y = product([(5, 0)], *([D] * (3 * k - 1)))
    h = product(*([[beta, (1, 0)], G] * size))
    q = []
    for j in range(size):
        v = y[j]
        for i in range(j):
            v = add(v, mul(q[i], mul((-1, 0), h[j - i])))
        q.append(mul(v, inv(h[0])))
    return q[-1]


def solve(rows):
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(len(rows)):
            if j != i:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def primitive(m, k, sigma):
    # Compute V'+g/D at 5m points in X^2. After clearing D^(3m)
    # both sides have degree at most 5m-1 in X^2.
    w = (-1, 2 * sigma)
    z = mul(residue(k), w)
    a = 4 * z[0]
    b = -4 * mul(z, power((-1, -2 * sigma), 2))[0]
    rows = []
    for i in range(5 * m):
        y = Q(i)
        d = 25 - y
        goal = y**m * (y * y + 6 * y + 25) ** (2 * m - 1) * (a * y + b) / d ** (3 * m)
        rows.append(
            [(2 * j + 1) * y**j for j in range(2 * m)]
            + [(d + 2 * j * y) / d ** (j + 1) for j in range(1, 3 * m)]
            + [1 / d, goal]
        )
    v = solve(rows)
    imag = sum(v[j] * power(beta, 2 * j + 1)[1] for j in range(2 * m))
    imag += sum(
        v[2 * m + j - 1] * mul(beta, power(den, -j))[1] for j in range(1, 3 * m)
    )
    return (-1 if (m - k) % 2 else 1) * 2 * sigma * imag


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def large():
    assert residue(1) == (Q(-7, 8), Q(17, 16))
    for sign, expected in [(1, Q(17027, 6)), (-1, Q(11789, 2))]:
        assert primitive(1, 1, sign) == expected and prime(expected.numerator)
        x, y = [primitive(1, k, sign) for k in (24, 25)]
        assert gcd(x.numerator, y.numerator) == 17 * 53 * 59 * 61 * 67 * 71
        for z in (x, y):
            d = z.denominator
            for p in (2, 3, 5):
                while d % p == 0:
                    d //= p
            assert d == 1
    assert primitive(2, 1, -1) == Q(3044506288, 35)
    assert 3044506288 % 677387
    assert 6156093056 == 128 * 71 * 677387
    assert all(map(prime, (71, 677387, 1409)))
    print("Primitive identities passed.")


def short_seeds():
    a, _ = seq(2818)
    R = [0] + list(numerators(6))
    assert gcd(*R[1:3]) == gcd(*R[2:4]) == gcd(*R[3:6]) == 8
    assert a[3].numerator % 677387 == 500941

    def unit(t, p):
        d = 1
        while d * p <= 4 * t:
            d *= p
        z = d * a[t]
        assert z.denominator % p
        return z.numerator % p != 0

    for j in range(3, 8):
        assert gcd(*(a[t].numerator for t in range(j, 2 * j - 1))) in [
            2**k for k in range(30)
        ]
    for p in [i for i in range(3, 128, 2) if prime(i)] + [1409]:
        assert unit(1762, p) if p == 1409 else unit(1, p)
        # Include the extra scale when the original q is at least p.
        if p in (7, 71):
            assert all(any(unit(t, p) for t in range(n, 2 * n)) for n in range(4, p))
            grid = sorted(
                [p * t for t in range(1, 2 * p + 1) if unit(t, p)]
                + [t for t in range(1, 4 * p + 1) if unit(t, p)]
            )
            stop = p
        else:
            grid = [t for t in range(1, 2 * p + 1) if unit(t, p)]
            stop = 1
        target = stop * p
        for j in grid:
            if j > 2 * stop:
                break
            stop = max(stop, j)
        assert stop >= target, p
    print("Finite prime covers passed.")


if __name__ == "__main__":
    large()
    short_seeds()
