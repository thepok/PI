"""Exact interval and digit checks. Pass the tracked 4700000-digit file for the experiment."""

from itertools import combinations
from pathlib import Path
import sys


def merge(arcs):
    out = []
    for a, b in sorted(arcs):
        if a > b:
            continue
        if not out or a > out[-1][1]:
            out.append((a, b))
        else:
            out[-1] = (out[-1][0], max(out[-1][1], b))
    return out


def meet(A, B):
    return merge((max(a, c), min(b, d)) for a, b in A for c, d in B)


def widths():
    s = 800 * 11 * 81
    w, e = 9*s, s//800
    bands = [(-s, 9*s//110 + e)] + [
        (9*h*s//100 - e, h*s//11 + e) for h in range(1, 10)
    ]
    A = merge((max(i*w//10, i*s + a), min((i+1)*w//10, i*s + b))
              for i in range(10) for a, b in bands)
    P = [(0, w)]
    sizes = []
    for j in range(10):
        t = w * ((29 * 10**j) % 81) // 81
        m = (w * 4 * 10**j + 10**13 - 1) // 10**13
        B = merge((a - t + k*w - m, b - t + k*w + m)
                  for a, b in A for k in (-1, 0, 1, 2))
        C = meet(meet(P, A), B)
        P = merge((max(0, 10*a - k*w), min(w, 10*b - k*w))
                  for a, b in C for k in range(11))
        sizes.append(len(P))
    assert sizes == [7, 12, 11, 13, 17, 13, 8, 8, 6, 0]
    print("Intervals", sizes)


def digits():
    menus = {(0, a, b): {29, -52} for a, b in combinations(range(1, 10), 2)}
    for j in range(10):
        menus = {A: {10*r - 81*(a-b) for r in R for a in A for b in A
                     if abs(10*r - 81*(a-b)) < 81} for A, R in menus.items()}
        menus = {A: R for A, R in menus.items() if R}
        if j == 8:
            assert set(menus) == {(0, 3, 8), (0, 5, 8)}
    assert not menus
    assert 81 * (510550212 - 152525521) == 29 * (10**9 - 1)
    print("Three-digit menus", len(menus))


def experiment(path):
    import numpy as np

    raw = Path(path).read_bytes().strip()
    assert len(raw) >= 2**22 + 15 and raw.startswith(b"14159265") and raw.isdigit()
    digits = np.frombuffer(raw, np.uint8) - 48
    scale = 10**16
    for k in ((22, 23) if len(raw) >= 2**24+15 else (20, 21)):
        N = 2**k
        v = np.zeros(N, dtype=np.int64)
        for i in range(16):
            v *= 10
            v += digits[N+i:2*N+i]
        order = v.argsort()
        y = v[order]
        certain, possible = [], []
        for num in (29, -52):
            target = 81*y + num*scale
            bound = 81 * 4000
            lo = np.searchsorted(81*y, target - bound - 81)
            hi = np.searchsorted(81*y, target + bound + 81, side="right")
            for i in np.flatnonzero(lo < hi):
                for j in range(lo[i], hi[i]):
                    pair = (N + int(order[i]), N + int(order[j]))
                    possible.append(pair)
                    if abs(81 * int(y[j]) - int(target[i])) + 81 <= bound:
                        certain.append(pair)
        assert certain == possible
        print("Level", k, "count", len(certain), "threshold",
              (4**k + 10**13 - 1) // 10**13, "first pairs", certain[:5])


if __name__ == "__main__":
    widths()
    digits()
    if len(sys.argv) > 1:
        experiment(sys.argv[1])
