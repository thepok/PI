"""Uniform arc and residue tests. Requires NumPy."""

import numpy as np
from pi_fixed_phases import digits, remaining

Q = 131072
for (g, p), Fs in remaining.items():
    d = 1 if g == 3 else 2
    for h in (g, -g):
        dec = digits(2 * h, 9 * p, 8400)
        for F in Fs:
            F = set(map(int, F))
            K = []
            for j in range(len(dec) - d):
                if g == 3:
                    if K and j + 1 <= K[-1] + 1:
                        continue
                    if dec[j] in F and 2 <= dec[j + 1] <= 7:
                        K.append(j + 1)
                elif dec[j : j + 2] == (3, 1):
                    K.append(j + 1)
            assert len(K) >= (1230 if g == 3 else 76)
            assert K[18] <= 2500 and K[-19] >= 5900
            r = min(96, len(K))
            I = np.array(
                [K[len(K) * j // r] + v for j in range(r) for v in (0, d)],
                dtype=np.int64,
            )
            for j in range(10, Q // 2 + 1, 1000):
                G = np.arange(j, min(j + 1000, Q // 2 + 1), dtype=np.int64)
                bins = ((G[:, None] * I) % Q) * 12 // Q
                H = np.bincount(
                    (bins + 12 * np.arange(len(G))[:, None]).ravel(),
                    minlength=12 * len(G),
                ).reshape(-1, 12)
                assert 6 * sum(np.roll(H, v, axis=1) for v in range(4)).max() <= 7 * r

print("All marker dispersion certificates passed.")
