#!/usr/bin/env python3
"""Exact finite checks for 20261229-shell-residues.md. Python 3.10+ and the local Pi Lab repo.

python -B workflows/experiments/pi_shell_residues.py

The only dependency outside the standard library is the recurrence seq in
workflows/experiments/salikhov_mod5_support_20260906/linear_2adic.py.
All comparisons, including the minima and the control, use integer arithmetic
or fractions. No actual decimal digits of pi are read.
"""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as Q
from math import comb, isqrt, lcm, prod
from pathlib import Path
import sys
from typing import NamedTuple


class Row(NamedTuple):
    m: int
    g: Q
    M: int  # product of the selected odd primes
    Z: int  # simultaneous lift modulo 8 M, divisible by 8


def poly_power(coeff, exponent, k, p):
    """Polynomial power truncated above degree k, reduced modulo p."""
    out = [1] + [0] * k
    for _ in range(exponent):
        out = [
            sum(a * out[j - i] for i, a in enumerate(coeff) if i <= j) % p
            for j in range(k + 1)
        ]
    return out


def V(m, k, p):
    f = poly_power([1, 6, 25], 2 * m, k, p)
    return sum(f[k - i] * comb(3 * m + i, i) * pow(25, i, p) for i in range(k + 1)) % p


def shell_residue(m, p, D, phi):
    assert 3 * m < p < 4 * m and D % (p * phi) == 0
    k = (4 * m - 1 - p) // 2
    return (
        20
        * (-1) ** ((p - 1) // 2)
        * pow(2, 2 - 2 * m - 5 * m // 2, p)
        * (D // (p * phi))
        * V(m, k, p)
    ) % p


def imag_power(x, y, j, p):
    """Imaginary coefficient of (x + i y)^j in F_p[i]."""
    a, b = 1, 0
    for _ in range(j):
        a, b = (x * a - y * b) % p, (y * a + x * b) % p
    return b


def local_residue(m, p, D, phi):
    """Full companion, retaining only terms of maximal denominator p-power."""
    P = p
    while P * p <= 4 * m:
        P *= p
    assert D % (P * phi) == 0
    total = 0
    # The polynomial (w-1) (25(w-1)^4 + 6(w-1)^2 + 1).
    if P <= 3 * m:
        f = poly_power([-32, 144, -268, 256, -125, 25], 2 * m, 3 * m - P, p)
        for j in range(P, 3 * m + 1, P):
            k = 3 * m - j
            C = sum(
                f[k - i] * comb(3 * m + i, i) * pow(2, -3 * m - i - 1, p)
                for i in range(k + 1)
            )
            E = -2 * (
                imag_power(2, 1, j, p) * pow(2, -j, p)
                + imag_power(3, 1, j, p) * pow(4, -j, p)
            )
            total += (-1) ** (m + 1) * C * E * pow(j // P, -1, p)
    for j in range(P, 4 * m, 2 * P):
        k = (4 * m - 1 - j) // 2
        J = -2 * imag_power(-1, 2, j, p)
        total += 5 * V(m, k, p) * J * pow(j // P, -1, p)
    return (-pow(2, 2 - 2 * m - 5 * m // 2, p) * (D // (P * phi)) * total) % p


def make_row(m, a, b, full=False):
    primes = [
        p for p in range(3, 4 * m, 2) if all(p % i for i in range(2, isqrt(p) + 1))
    ]
    D = lcm(*range(1, 4 * m + 1))
    phi = prod(
        p
        for p in primes
        if p > max(5, isqrt(3 * m)) and 2 * (m % p) >= p and 3 * (m % p) < 2 * p
    )
    scale = Q(D, phi * 2 ** (2 * m + 5 * m // 2 - 2))
    R, g = -a[m] * scale, b[m] * scale
    assert R.denominator == 1 and R % 8 == 0 and g > 0
    # The comparison uses the CRT lift of the local expressions, with
    # the independent rational recurrence used to check normalization.
    Z, M = 0, 1
    for p in primes:
        if phi % p == 0 or (not full and p <= 3 * m):
            continue
        z = (local_residue if full else shell_residue)(m, p, D, phi)
        assert z == R % p, (m, p, z, R % p)
        Z += 8 * M * ((z - Z) * pow(8 * M, -1, p) % p)
        M *= p
    assert Z == R % (8 * M)
    return Row(m, g, M, Z)


def length(rows):
    g = max(row.g for row in rows)
    ell = len(str(g.numerator // g.denominator))
    assert 10 ** (ell - 1) <= g < 10**ell and ell < 200
    return ell


def blocks(k):
    """All binary no-11 words as decimal integers, leading zeros included."""
    zero, one = [0], []
    for _ in range(k):
        zero, one = [10 * t for t in zero + one], [10 * t + 1 for t in zero]
    return zero + one


def circular(t, m):
    r = t % m
    return min(r, m - r)


def search(rows, upper=None):
    """Exact comparison. Optional upper is an integer upper bound to certify
    for the one-row relaxed minimum. Otherwise check the main three rows."""
    ell = length(rows)
    scale = 10**ell
    relaxed = upper is not None
    assert (relaxed and len(rows) == 1) or (not relaxed and len(rows) == 3)
    # Search modulo the largest M first. Encode B = left*split + right.
    # In the relaxed experiment the no-11 constraint at this split is dropped.
    # For exact agreement with that experiment the split must be floor(ell/2).
    left_len = ell // 2 if relaxed else min(ell // 2, 25)
    split = 10 ** (ell - left_len)
    left, right = blocks(left_len), blocks(ell - left_len)
    first, *rest = sorted(rows, key=lambda row: -row.M)
    G = first.g.numerator
    D = 9 * scale * first.g.denominator
    modulus = 8 * first.M * D
    best, survivors = None, 0
    counts = [0] * (1 + len(rest))
    for h in range(1, 10):
        C = 9 * G * h
        radius = upper * D + h * G if relaxed else 5 * D
        assert 2 * radius < modulus
        # Pack each residue and its original decimal suffix into one integer.
        # Duplicate the low residues once to handle circular intervals.
        table = sorted(((C * b) % modulus) * split + b for b in right)
        end = bisect_left(table, (2 * radius + 1) * split)
        table.extend([t + modulus * split for t in table[:end]])
        table.append(2 * modulus * split)  # sentinel
        offsets = [(C * split * b) % modulus for b in left]
        for sign in (-1, 1):
            for a in range(10):
                if not 0 <= a + sign * h <= 9:
                    continue
                # With t=sign*h the exact word is a*(10^ell-1)/9+t*B.
                # The relaxed formula includes the infinite repeated-a tail.
                base = (27 + a) * scale - (0 if relaxed else a)
                z = sign * (first.Z * D - G * base)
                for i, x in enumerate(offsets):
                    low = (z - x - radius) % modulus
                    stop = (low + 2 * radius + 1) * split
                    j = bisect_left(table, low * split)
                    while table[j] < stop:
                        u, v = divmod(table[j], split)
                        j += 1
                        if relaxed:
                            score = abs(u - low - radius) - h * G
                            if best is None or score < best:
                                best = score
                            continue
                        if left[i] % 10 == 1 and v >= split // 10:
                            continue
                        B = left[i] * split + v
                        W = a * ((scale - 1) // 9) + sign * h * B
                        num = 3 * scale + W
                        # Independently recheck the first row in the
                        # unscaled word formulation before using the others.
                        d = first.g.denominator * scale
                        assert (
                            circular(
                                first.g.numerator * num - first.Z * d, 8 * first.M * d
                            )
                            <= 5 * d
                        )
                        counts[0] += 1
                        for idx, row in enumerate(rest, start=1):
                            d = row.g.denominator * scale
                            if (
                                circular(
                                    row.g.numerator * num - row.Z * d, 8 * row.M * d
                                )
                                > 5 * d
                            ):
                                break
                            counts[idx] += 1
                        else:
                            survivors += 1
    if relaxed:
        # Everything omitted by the range search has score > upper.
        assert best is not None and best < upper * D
        return Q(best, D)
    print(
        "Three-row order",
        [r.m for r in (first, *rest)],
        "surviving (menu, word) counts",
        counts,
        flush=True,
    )
    return survivors


def control(rows):
    ell = length(rows)
    prefix = 3 + sum(Q(1, 10 ** (j * j)) for j in range(1, isqrt(ell) + 1))
    x = 3 + sum(Q(1, 10 ** (j * j)) for j in range(1, 13))
    hi = x + Q(10, 9 * 10**169)
    assert prefix <= x <= hi < prefix + Q(1, 10**ell)
    for row in rows:
        rounded = 8 * round(row.g * x / 8)
        assert rounded == 8 * round(row.g * hi / 8)
        assert abs(rounded - row.g * prefix) <= 5
    print("Square control", [r.m for r in rows], "score 0", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo", type=Path, default=Path(__file__).resolve().parents[2]
    )
    parser.add_argument("--part", choices=("all", "single", "three"), default="all")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(args.repo / "workflows" / "experiments"))
    from salikhov_mod5_support_20260906.linear_2adic import seq

    a, b = seq(40)
    shell = {m: make_row(m, a, b) for m in range(3, 41)}
    print("Polynomial residues checked on 3 <= m <= 40", flush=True)
    if args.part != "single":
        triple = [shell[m] for m in (10, 11, 12)]
        print(
            "Three-row moduli", [r.M for r in triple], "ell", length(triple), flush=True
        )
        control(triple)
        assert search(triple) == 0
        assert 3**100 > 10 ** (3 * 10)
    if args.part != "three":
        for m, ell, M, low in [
            (8, 36, 7713865005, 26),
            (11, 48, 2893136075115, 9),
            (12, 53, 703535220352965, 6131),
        ]:
            row = make_row(m, a, b, full=True)
            assert length([row]) == ell and row.M == M
            if m == 8:
                control([row])
            value = search([row], low + 1)
            assert low < value < low + 1 and low > 6 and 3**100 > 10 ** (3 * m)
            print(
                f"One row m={m}, ell={ell}, M={M}: {low} < min < {low + 1}", flush=True
            )
    print("All selected checks passed.", flush=True)


if __name__ == "__main__":
    main()
