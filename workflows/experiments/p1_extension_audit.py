"""Experiment for the rational margins in p1-extension.md, §§4–6.

All acceptance checks use fractions, assuming 3.14 < pi < 22/7.
No numerical check here verifies the limiting measure argument.
"""

from fractions import Fraction as F
from math import factorial


def exp_sum(x, n):
    return sum(x**j / factorial(j) for j in range(n + 1))


def decimal_gap(z):
    return 1 / (1 - z) + F("1.467") * z / (1 - z)**2


def check_margin(name, t, z, c_sq, ceiling, lower):
    t, ceiling, lower = map(F, (t, ceiling, lower))
    assert (t**3*z) > lower and lower**2 > 10**5
    assert decimal_gap(z)**2 * c_sq < ceiling**2 < 1
    print(name, "lambda^3 z >", lower, "and D C <", ceiling)


def cauchy_sq(r, y, z, m):
    assert z**2 < y < 1 and r > 0
    return r * (z**2/y)**m / (1 - z**2/y)


def main():
    # 3.14 < pi < 22/7 and elementary series bounds suffice.
    x = F(".45")
    assert exp_sum(x, 6) + x**7 / factorial(7) / (1 - x/8) < F("1.57")
    u = F("3.14") / 20
    assert 2 / (10 * (u - u**3 / 6)) - x * F(7, 11) < 1
    assert exp_sum(F("2.303"), 12) > 10
    assert 2 * F("2.303") / F("3.14") < F("1.467")

    z = F(3, 8)
    assert (F("9.472") - 5)**2 < 20
    check_margin("five pairs", "9.472", z, 5*z**4, ".95", "318")

    t = F("9.69")
    assert 10 - 3/t > t
    y, z = F(".2"), F(".349")
    v = y / (1 - y)
    for p in (0, 1, 2):
        q = 3 - p
        assert q*y**2 < 1 and (p+q)*v < 1
        r = (p*y*v*(1-q*v+q*y**2) + q*y**3*(1+p*v)) / (
            1-q*v-p*q*v*y**2
        )
        assert r <= F(1, 8)
    check_margin("mixed", t, z, cauchy_sq(F(1, 8), y, z, 2), ".946", "317")
    y = F(".30")
    r = y**2 * (3 - 2*y) / (1-y)**2
    check_margin("three pairs", t, z, cauchy_sq(r, y, z, 2), ".961", "317")
    t, y, z = F("9.73"), F(".27"), F(".344")
    assert 8 + 8/t + 8/(t-1) > t
    r = y**2 * (3 + 2*y) / (1-y-y**2)
    check_margin("aa ab ba", t, z, cauchy_sq(r, y, z, 2), ".989", "316.8")

    t, y, z = F("9.918"), F(".145"), F(".325")
    assert 10 - 8/t**2 > t
    r = 8*y**3 * (1 + 8*y) / (1 - 8*y**2 * (1+8*y) / (1-y))
    check_margin("eight long words", t, z, cauchy_sq(r, y, z, 3), ".915", "317")


if __name__ == "__main__":
    main()
