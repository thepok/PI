"""Reproduce the ten-column counts in the geometric progressions proof."""

from math import gcd
import numpy as np

expected = [
    [1, 90, 106, 260, 233, 139, 132, 144],
    [90, "-", 274, "-", 251, "-", 90],
    [106, 274, "-", 186, 244, "-"],
    [260, "-", 186, "-", 317],
    [233, 251, 244, 317],
    [139, "-", "-"],
    [132, 90],
    [144],
]
if not __debug__:
    raise RuntimeError("Enable assertions for the residue check.")
for u in range(1, 9):
    row = []
    for v in range(u + 1, 10):
        if gcd(u, v) > 1:
            row.append("-")
            continue
        D = {x - y for x in (0, u, v) for y in (0, u, v)}
        counts = np.ones(1, dtype=np.uint32)
        for i in range(1, 11):
            new = np.zeros(5**i, dtype=np.uint32)
            for d in D:
                z = d * pow(2**i, -1, 5**i) % 5**i
                new[z % 5 :: 5] += np.roll(counts, z // 5)
            counts = new
        row.append(int(counts.max()))
    print(u, row)
    assert row == expected[u - 1]
