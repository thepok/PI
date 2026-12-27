"""Label — experiment. Exact decimal hinge tests for the four-pair convex certificate."""

from fractions import Fraction


def determinant(rows):
    """The first column of ones is implicit."""
    origin, *others = rows
    (p, q, r), (s, t, u), (v, w, x) = [
        [j - k for j, k in zip(row, origin)] for row in others
    ]
    return p * (t * x - u * w) - q * (s * x - u * v) + r * (s * w - t * v)


def check(a, c, d, e, h, knot):
    D, x, y, z = c - a, c - d, c - e, c - h

    def phi(t):
        return max(t - knot, 0)

    def slope(t):
        return Fraction(phi(t) - phi(0), t)

    S = Fraction(phi(x) - phi(y), x - y)
    residual = z * (slope(y) - slope(-z)) + (S - slope(y)) * (
        z + y - Fraction(y * z, D)
    )
    pairs = ((a, a), (c, d), (c, e), (h, c))
    exact = determinant([(p, q, phi(p - q)) for p, q in pairs])
    minor = D * (x - y)
    if exact != residual * minor or exact < (knot == 0) * z * minor:
        raise ArithmeticError((pairs, knot, exact, residual))


def main():
    cases = 0
    for c in range(1, 10):
        for a in range(c):
            low = max(c - 2 * (c - a), 0)
            for d in range(low, c):
                for e in range(d + 1, c):
                    for h in range(low, c):
                        for knot in range(-8, 9):
                            check(a, c, d, e, h, knot)
                            cases += 1
    print(cases, "exact 4x4 hinge determinant checks, all PASS")


if __name__ == "__main__":
    main()
