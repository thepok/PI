#!/usr/bin/env python3
"""Exact finite check of the two Salikhov readings. Python 3.10+.

Run python -B workflows/experiments/pi_projected_rows.py from the repository root.

Only the standard library and three local Pi Lab routines are used. No
stored digits of pi, floating point, GRH or probable-prime tests are used.
"""

from argparse import ArgumentParser
from math import isqrt, lcm
from pathlib import Path
import sys


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that verification is enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo", type=Path, default=Path(__file__).resolve().parents[2]
    )
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(args.repo / "workflows" / "experiments"))
    from pi_grid_rigidity import machin
    from pi_shell_residues import V
    from salikhov_mod5_support_20260906.linear_2adic import seq

    end = 64
    a, b = seq(end)
    scale = 10**600
    # Machin's identity, 16 atan(1/5) - 4 atan(1/239). Each alternating
    # term is rounded outward at this scale. The omitted tail of each
    # arctangent is below one unit by the alternating-series bound.
    lo, hi = machin(scale)
    assert 3 * scale < lo < hi < 4 * scale and hi - lo < 100_000
    primes = [
        p for p in range(3, 4 * end, 2) if all(p % j for j in range(2, isqrt(p) + 1))
    ]
    count = 0
    words = {139: [[], []], 137: [[], []]}
    for m in range(8, end + 1):
        D = lcm(*range(1, 4 * m + 1))
        # T is the independent recurrence prediction for D M pi.
        M = b[m] / 4 ** (m + 1)
        T = -D * a[m] / 4 ** (m + 1)
        assert M.denominator == T.denominator == 1 and M > 0
        M, T = M.numerator, T.numerator
        precision = 10 ** ((3 * m + 19) // 20)
        assert max(abs(u * D * M - scale * T) for u in (lo, hi)) * precision < scale
        shell = [p for p in primes if 3 * m < p < 4 * m]
        if 35 <= m <= 37:
            assert D == lcm(*range(1, 141))
            assert shell[-2:] == [137, 139]
        for p in shell:
            k = (4 * m - 1 - p) // 2
            v = V(m, k, p)
            chi = (-1) ** ((p - 1) // 2)
            symbol = 1 if p % 8 in (1, 7) else -1
            z = 5 * chi * pow(2, -2 * m, p) * v % p
            assert z == 5 * chi * symbol * pow(2, -k - 1, p) * v % p
            h = pow(D // p, -1, p)
            E = (D // p) * h
            assert 0 < E < D and E % p == 1 and E % (D // p) == 0
            assert h * T % p == z, (m, p)
            # Compare the actual E M pi enclosure to the lifted prediction
            # h T / p in R, valid even when z=0 and the circle wraps.
            low, high = E * M * lo, E * M * hi
            error = max(abs(p * u - h * T * scale) for u in (low, high))
            assert error * precision < p * scale, (m, p)
            count += 1
            if 35 <= m <= 37 and p in words:
                # Direct fractional digits, certified at both endpoints.
                digit = 10 * low // scale
                assert digit == 10 * high // scale and digit % 10 == 10 * z // p
                words[p][0].append(str(10 * v // p))
                words[p][1].append(str(digit % 10))
    print(f"Checked {count} shell incidences on 8 <= m <= {end}.")
    assert count == 394
    expected = {139: ("093", "586"), 137: ("434", "534")}
    for p, (raw, projected) in words.items():
        pair = "".join(raw), "".join(projected)
        assert pair == expected[p]
        print(f"m=35..37 p={p} raw={pair[0]} projected={pair[1]}")


if __name__ == "__main__":
    main()
