"""Finite sanity checks for 20261227-pi-growing-rank.md. Label: experiment.

Run with Python 3.10+ and the standard library. No pi-prefix data is
required; these checks concern finite combinatorial and arithmetic steps.
"""

from collections import Counter
from itertools import product
from math import ceil


def check_powers():
    """Check the integer exponents used in the periodic-completion test."""
    cases = 0
    for b, h, U in product((2, 3, 10), (32, 64), (1, 2, 4, 8)):
        P = h * U
        for i in range(P, 2 * P):
            for p in range(1, U + 1):
                c = b**p - 1
                q = b**i * c
                assert b**P <= q <= b ** (3 * P)
                assert c**h <= q
                assert (i + p) * (h + 2) <= (i + 6 * U) * h
                # q^(1+2/h) <= b^(i+8U) by raising to h and bounding q.
                assert q <= b ** (i + p)
                cases += 1
    return cases


def check_middle():
    """Every short-menu run agrees in its middle with a small-period word."""
    cases = 0
    for k in range(1, 5):
        starts = 3 * k + 3
        for digits in product(range(2), repeat=starts + k - 1):
            menu = set()
            for i in range(starts):
                menu.add(digits[i : i + k])
                if len(menu) > k:
                    break
            else:
                middle = digits[k : starts - k]
                assert any(middle[p:] == middle[:-p] for p in range(1, k + 1))
                cases += 1
    return cases


def check_clipping_and_exits():
    """Exercise all binary strings giving two intervals of six starts."""
    cases = exits = 0
    B = 2
    for k in (1, 2):
        for digits in product(range(2), repeat=6 * B + k - 1):
            words = [digits[i : i + k] for i in range(6 * B)]
            halves = [words[i : i + 3] for i in range(0, len(words), 3)]
            if any(len(set(s)) <= k for s in halves):
                continue
            counts = Counter(words)
            assert sum(min(n, B) for n in counts.values()) >= (k + 1) * B
            common = counts.most_common()
            E = {w for w, _ in common[:k]}
            r = common[k][1]
            cases += 1
            if any(E.isdisjoint(s) for s in halves[::2]):
                assert sum(n for w, n in common if w not in E) >= 3
                continue
            destinations = []
            for start in range(0, len(words), 6):
                hits = [
                    words[i + 1]
                    for i in range(start, start + 5)
                    if words[i] in E and words[i + 1] not in E
                ]
                assert hits
                destinations.append(hits[0])
            assert len(set(destinations)) <= 2 * k
            assert max(Counter(destinations).values()) <= r
            assert B <= 2 * k * r
            exits += 1
    assert exits > 0
    return cases, exits


def check_markers(k, h=64, D=4):
    """Single-h model. Test every admissible start and period by run lengths."""
    U0 = 32
    assert U0 >= 2 * k
    first = h * U0
    end = first << D
    digits = bytearray(int(i % k == k - 1) for i in range(2 * end))
    serial = 0
    for j in range(D + 1):
        U = U0 << j
        P = h * U
        for i in range(h // 2):
            pos = P + (2 * i + 1) * U
            pos += (serial - pos) % k
            assert pos % k == serial % k
            digits[pos] = 2
            serial += 1
    for j in range(D):
        U = U0 << j
        P = h * U
        for p in range(1, U + 1):
            run = 0
            # A period-p block of length 8U requires 8U-p matches.
            for i in range(2 * P + 8 * U - p - 2, P - 1, -1):
                run = run + 1 if digits[i] == digits[i + p] else 0
                if i < 2 * P:
                    assert run < 8 * U - p
    cnt = Counter(bytes(digits[i : i + k]) for i in range(first, end))
    r = cnt.most_common()[k][1]
    cap = ceil((D * h // 2) / k)
    assert r <= cap
    return r, cap


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute.")
    print("Integer parameter cases:", check_powers())
    print("Short-menu binary runs:", check_middle())
    print("Clipping cases and exit cases:", check_clipping_and_exits())
    for k in (1, 2, 3, 7, 9, 16):
        r, cap = check_markers(k)
        print(f"Marker k={k}: rank {r}, cap {cap}")
    print("Finite checks passed. No infinite theorem was verified by this run.")
