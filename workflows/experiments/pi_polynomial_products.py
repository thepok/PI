"""Finite exact checks for products of 1+b^2 n modulo b^h. Run with Python 3.9+.

The certificate uses coefficients w/d on the original relation vectors R.
Output gives the common denominator d, fixed product length and targets tested.
"""

from fractions import Fraction
from math import lcm


def polynomial(r):
    # C = product (1-X^j). Each factor contributes one zero at X=1.
    steps = {2: (1, 2), 3: (1, 2, 3), 4: (1, 2, 3, 5), 5: (1, 2, 3, 4, 5)}
    c = [1]
    for j in steps[r]:
        c = [a - b for a, b in zip(c + [0] * j, [0] * j + c)]
    assert max(map(abs, c)) == 1 and abs(c[-1]) == 1
    for k in range(r + 1):
        assert (sum(a * i**k for i, a in enumerate(c)) == 0) == (k < r)
    return c


def divide(f, c):
    """Return integral quotient and remainder. Coefficients in ascending order."""
    f = f[:]
    L = len(c) - 1
    q = [0] * (len(f) - L)
    for j in reversed(range(len(q))):
        q[j] = f[j + L] * c[-1]  # leading coefficient is its own inverse
        if q[j]:
            for i, a in enumerate(c):
                f[j + i] -= q[j] * a
    assert not any(f[L:])
    return q, f[:L]


def solve(columns, target):
    """One exact rational solution, with the free variables set to zero."""
    rows = [list(map(Fraction, row)) for row in zip(*columns, target)]
    pivots = []
    for j in range(len(columns)):
        k = len(pivots)
        p = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if p is None:
            continue
        rows[k], rows[p] = rows[p], rows[k]
        rows[k] = [x / rows[k][j] for x in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[j]:
                rows[i] = [x - row[j] * y for x, y in zip(row, rows[k])]
        pivots.append(j)
    assert all(not any(row) for row in rows[len(pivots) :])
    out = [Fraction(0)] * len(columns)
    for i, j in enumerate(pivots):
        out[j] = rows[i][-1]
    return out


def add(v, scale, relation):
    for i, a in relation:
        v[i] += scale * a


def certificate(c, g):
    """Return d and a list (w,R) with sum w R = d e_1 in the ORIGINAL space."""
    L = len(c) - 1
    D = 1 + 2 * g * L
    linear = [((1 + g * n, 1), (1, -1), (n, -1)) for n in range(2 * L + 1)]
    columns = []
    for rel in linear:
        v = [0] * (D + 1)
        add(v, 1, rel)
        columns.append(divide(v, c)[1])
    e1 = [0] * (D + 1)
    e1[1] = 1
    coeff = solve(columns, e1[:L])
    d = lcm(*(x.denominator for x in coeff))
    terms = [(int(x * d), rel) for x, rel in zip(coeff, linear) if x]
    residual = [x * d for x in e1]
    for w, rel in terms:
        add(residual, -w, rel)
    q, remainder = divide(residual, c)
    assert not any(remainder)
    for j, w in enumerate(q):
        if w:
            terms.append((w, tuple((j + i, a) for i, a in enumerate(c) if a)))
    check = [0] * (D + 1)
    for w, rel in terms:
        add(check, w, rel)
    assert check == [x * d for x in e1]
    return d, terms


def check(b, h):
    T, mod = b * b, b**h
    g = 1 + T
    c = polynomial((h + 1) // 2)
    L = len(c) - 1
    D = 1 + 2 * g * L
    u = [1 + T * i for i in range(D + L + 1)]
    for n in range(D + 1):  # also test shifts beyond the last shift D-L used
        left = right = 1
        for i, a in enumerate(c):
            if a == 1:
                left = left * u[n + i] % mod
            elif a == -1:
                right = right * u[n + i] % mod
        assert left == right
    for n in range(2 * L + 1):
        assert u[1 + g * n] == u[1] * u[n]

    d, terms = certificate(c, g)
    pad = [0] * (D + 1)
    for _, rel in terms:
        for i, a in rel:
            pad[i] += abs(a)
    # Nearest-integer rounding gives coordinate error at most half the
    # absolute row sum. The final error is integral, so round the bound down.
    pad = [x // 2 for x in pad]

    def product(counts):
        value = 1
        for factor, count in zip(u, counts):
            if count:
                value = value * pow(factor, count, mod) % mod
        return value

    offset = product(pad)
    period = b ** (h - 2)
    assert offset % T == 1 and pow(g, period, mod) == 1
    # The prime divisors of the candidate period all divide b.
    for p in range(2, b + 1):
        if b % p == 0:
            assert pow(g, period // p, mod) != 1

    # Multiplication by offset permutes the period targets 1 mod T. Correct
    # for the same fixed pad at every exponent. Exhaust small target sets.
    exponents = (
        range(period) if period <= 128 else (0, 1, period // 3, period // 2, period - 1)
    )
    reached = set()
    for k in exponents:
        target = offset * pow(g, k, mod) % mod
        assert target * pow(offset, -1, mod) % mod == pow(g, k, mod)
        signed = [0] * (D + 1)
        signed[1] = k
        for w, rel in terms:
            add(signed, -((2 * k * w + d) // (2 * d)), rel)
        assert all(abs(x) <= p for x, p in zip(signed, pad))
        assert product(signed) == pow(g, k, mod)
        counts = [x + p for x, p in zip(signed, pad)]
        counts[0] += 2 * sum(pad) - sum(counts)  # u_0 = 1
        assert min(counts) >= 0 and sum(counts) == 2 * sum(pad)
        actual = product(counts)
        assert actual == target
        reached.add(actual)
    if period <= 128:
        assert reached == set(range(1, mod, T))
    print(f"{b:2} {h:2} {L:2} {D:4} {d:14} {2 * sum(pad):6} {len(reached):4}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are checked.")
    print(" b  h  L    D    denominator length hits")
    for base in (2, 3, 5, 6, 10, 11):
        for precision in (4, 6, 7, 8, 10):
            check(base, precision)
