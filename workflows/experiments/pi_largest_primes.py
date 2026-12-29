#!/usr/bin/env python3
"""Exact two-prime, five-row example. Python 3.10+, standard library only.

Run python -B workflows/experiments/pi_largest_primes.py with assertions enabled.
The search index is supplied. Everything it claims is checked from scratch,
including primality and the original polynomial-coefficient definition.
"""

from fractions import Fraction
from math import comb, gcd, isqrt, prod

WORDS = ("31415", "92653")
INDEX = 1_004_355
FACTORS = (
    (11, 167, 35089, 566149, 31730459923),
    (2, 2, 17, 31, 479, 7927, 45953, 3148171711),
)


def binomial(x, j):
    """Generalized binomial, computed in Q."""
    return prod((x - i) / (i + 1) for i in range(j))


def c(k):
    """Coefficient of z^k in (1+6z+25z^2)^a (1-25z)^(-b)."""
    a, b = Fraction(2 * k + 1, 2), Fraction(6 * k + 7, 4)
    return sum(
        binomial(a, i)
        * comb(i, k - j - i)
        * 6 ** (2 * i - k + j)
        * 25 ** (k - j - i)
        * binomial(-b, j)
        * (-25) ** j
        for j in range(k + 1)
        for i in range((k - j + 1) // 2, k - j + 1)
    )


def dyadic_class():
    """Find a common class for p_1 and hence for p_2 = p_1-20."""
    residue, modulus = 1, 4
    for i, digit in enumerate(WORDS[0] + WORDS[1]):
        k = 3 + 2 * i
        v = c(k)
        D = v.denominator
        assert D == 1 << (3 * k - k.bit_count()) and D >= 32 * modulus
        gap = 0 if i < 5 else 20

        def distance(u):
            t = (-v.numerator * pow(u - gap, -1, D)) % D
            return abs(20 * t - (2 * int(digit) + 1) * D)

        # Nearest cell midpoint, with ties going to the smaller lift.
        residue = min(range(residue, D, modulus), key=distance)
        assert distance(residue) < D // 2
        modulus = D
    return residue, modulus


def build_pair():
    p0, D = dyadic_class()
    # x(x+19)+1 has odd derivative. Lift the even root one bit at a time.
    x0 = 0
    bit = 2
    while bit < D:
        if (x0 * (x0 + 19) + 1 - p0) % (2 * bit):
            x0 += bit
        bit *= 2
    assert (x0 * (x0 + 19) + 1 - p0) % D == 0
    x = x0 + INDEX * D
    p, q = x * (x + 19) + 1, (x - 1) * (x + 20) + 1
    assert p - q == 20 and (p + 7) % 4 == 0
    assert prod(FACTORS[0]) == x + 19 and prod(FACTORS[1]) == x + 20
    print("dyadic p_1 class", p0, "mod", D, "even root", x0)
    return (p + 7) // 4, (p, q)


def certify_prime(n, factors):
    """Pocklington certificate with the same base 5 for every factor."""
    F = prod(factors)
    assert n > 5 and (n - 1) % F == 0 and F * F > n
    assert pow(5, n - 1, n) == 1
    for f in set(factors):
        assert f >= 2 and all(f % d for d in range(2, isqrt(f) + 1))
        assert gcd(pow(5, (n - 1) // f, n) - 1, n) == 1
    # For every prime l dividing n the order of 5 modulo l divides n-1
    # but not (n-1)/f for any displayed f. Hence F divides l-1, so l>sqrt(n).


def V(m, k):
    """Direct integer expansion with original exponents 2m and -(3m+1)."""
    return sum(
        comb(3 * m + j, j)
        * 25**j
        * comb(2 * m, b)
        * 25**b
        * comb(2 * m - b, k - j - 2 * b)
        * 6 ** (k - j - 2 * b)
        for j in range(k + 1)
        for b in range((k - j) // 2 + 1)
    )


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    m, primes = build_pair()
    p, q = primes
    for n, factors in zip(primes, FACTORS):
        certify_prime(n, factors)
    assert 3 * (m + 4) < q < p < 4 * m
    # All even integers in the interval exceed 2. Every other odd integer
    # except p has an explicit compositeness witness by Fermat's theorem.
    intervening = [n for n in range(q + 2, 4 * (m + 4), 2) if n != p]
    assert len(intervening) == 20
    assert all(pow(2, n - 1, n) != 1 for n in intervening)

    print("m =", m)
    for i, prime in enumerate(primes):
        digits = []
        for j in range(5):
            row = m + j
            k = (4 * row - 1 - prime) // 2
            assert k == 3 + 10 * i + 2 * j
            residue = V(row, k) % prime
            value = c(k)
            A, D = value.numerator, value.denominator
            assert (D * residue - A) % prime == 0
            lift = (-A * pow(prime, -1, D)) % D
            assert D * residue == A + prime * lift
            assert 10 * lift // D == 10 * residue // prime
            digits.append(str(10 * residue // prime))
        word = "".join(digits)
        assert word == WORDS[i]
        print(f"p_{i + 1} = {prime}    digits {word}")
    print(
        "Both prime certificates, all intervening composites and all ten digits verified."
    )


if __name__ == "__main__":
    check()
