"""Integer experiments for the two-start ratio and midpoint tests."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

import numpy as np


def intervals(w):
    # Four closed enclosures in units of 10^-4, one for each offset.
    answer = []
    for scale in (1, 10, 100, 1000):
        left = scale*w % 10000
        answer.append((left, left+scale))
    return answer


def possible(a, b, c):
    low = np.sort(np.stack([v[0] for v in (a, b, c)]), axis=0)
    high = np.sort(np.stack([v[1] for v in (a, b, c)]), axis=0)
    # Enclose the two sorted gaps u=B-A and v=C-B independently.
    u0, u1 = low[1]-high[0], high[1]-low[0]
    v0, v1 = low[2]-high[1], high[2]-low[1]
    return ((88*u0 <= v1) |
            ((911*u1 >= 89*v0) & (89*u0 <= 10*v1)) |
            (89*v0 <= u1))


def graph_test():
    words = np.arange(10000, dtype=np.int64)
    keep = np.ones(10000, dtype=bool)
    for triple in combinations(intervals(words), 3):
        keep &= possible(*triple)
    words = words[keep]
    left = np.repeat(words, len(words))
    right = np.tile(words, len(words))
    x, y = intervals(left), intervals(right)
    keep = np.ones(len(left), dtype=bool)
    for a, b in ((x, y), (y, x)):
        for t in range(3):
            for point in b:
                keep &= possible(a[t], a[t+1], point)

    neighbors = [set() for _ in range(100)]
    for p, q in zip(left[keep]//100, right[keep]//100):
        if p != q:
            neighbors[int(p)].add(int(q))

    def strongly_connected(edges):
        vertices = {v for e in edges for v in divmod(e, 10)}
        for start in vertices:
            reached = {start}
            for _ in vertices:
                reached |= {e % 10 for e in edges if e//10 in reached}
            if reached != vertices:
                return False
        return True

    def audit(edges, options):
        count = int(len(edges) >= 4)
        if count and strongly_connected(edges):
            raise ArithmeticError(edges)
        while options:
            p = options.pop()
            count += audit(edges+[p], options & neighbors[p])
        return count

    result = len(words), int(keep.sum()), audit([], set(range(100)))
    if result != (506, 5164, 876):
        raise ArithmeticError(result)
    print("Retained words, ordered word pairs, cliques of size >= 4", result)


def midpoint_test(path):
    raw = Path(path).read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != (
            "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ValueError("Unexpected digits")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    scale = 10**16
    x = np.zeros(len(digits)-15, dtype=np.int64)
    for t in range(16):
        x *= 10
        x += digits[t:t+len(x)]

    for k in range(4, 21):
        n = 1 << k
        a = np.arange(n, 2*n)
        a = a[np.abs(x[a]-x[a+1]) > scale//5]
        if not len(a):
            raise ArithmeticError(k)
        b = np.argsort(x[3*n:4*n]) + 3*n
        anchor = x[a]+x[a+1]
        target = 2*x[b]
        p = np.searchsorted(target, anchor)
        candidates = []
        for pos in (p.clip(0, n-1), (p-1).clip(0, n-1)):
            residual = np.abs(anchor-target[pos])
            t = np.argmin(residual)
            candidates.append((int(residual[t]), int(a[t]), int(b[pos[t]])))
        error, i, j = min(candidates)
        if (error+2)*n*n >= k*scale:
            raise ArithmeticError((k, error, i, j))
        print(k, i, j, error)


if __name__ == "__main__":
    graph_test()
    midpoint_test(sys.argv[1] if len(sys.argv)>1 else
                  "workflows/experiments/data/pi_digits_4700000.txt")
