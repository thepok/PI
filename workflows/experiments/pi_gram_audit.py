"""Two-channel Gram calibration. Label: experiment. Python 3.10+ and NumPy.

Run from the PI repository root. Integer calculations on the tracked
fractional digits give finite lower bounds, never a recurrence proof.
"""
from hashlib import sha256
from pathlib import Path

import numpy as np


def check(ok):
    if not ok:
        raise ArithmeticError("Gram audit failed")


def channels(d):
    # Both channels use the same starts. At the final start we need
    # two additional digits for the second channel.
    x, y, z = d[:-2], d[1:-1], d[2:]
    return ((x-y, x+y), (x-z, y))


def stats(d, length):
    # W <= 81 L, label <= 18. Check the prefix and product bounds.
    check(max(81*18**2*len(d), (81*18*length)**2) < 2**63)
    out = []
    for u, label in channels(d):
        def sums(a):
            p = np.empty(len(a)+1, dtype=np.int64)
            p[0] = 0
            np.cumsum(a, dtype=np.int64, out=p[1:])
            return p[length:] - p[:-length]
        w = u*u
        W, C, S = sums(w), sums(w*label), sums(w*label*label)
        det = W*S - C*C
        check(np.all((det == 0) | ((W >= 2) & (det >= W-1))))
        out.append((W, det))
    return out


def controls():
    # The first stream repeats 11 and 12. The second has only two
    # digits but both loops. The last has a common middle at failures.
    for block, expected in (("1112", (False, False)),
                            ("4455", (False, True)),
                            ("0407", (True, False))):
        d = np.array(list(map(int, block*20)), dtype=np.int64)
        for (W, det), flag in zip(stats(d, 64), expected):
            check(W.min() > 0 and np.all((det > 0) == flag))
    print("Controls passed: 1112, 4455, 0407.")


if __name__ == "__main__":
    controls()
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(len(raw) == 4_700_000 and raw.isdigit())
    check(sha256(raw + b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    d = np.frombuffer(raw, dtype=np.uint8).astype(np.int64) - 48
    for L in (8, 9, 10, 11, 12, 16, 32, 64):
        (w1, g1), (w2, g2) = stats(d, L)
        both = np.maximum(g1, g2)
        print(f"L={L} windows={len(both)} both_zero={np.count_nonzero(both==0)}"
              f" min_W=({w1.min()},{w2.min()}) min_det=({g1.min()},{g2.min()})"
              f" min_max_det={both.min()} first_at={both.argmin()}")
        del w1, w2, g1, g2, both
