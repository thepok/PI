"""Exact seven-digit check. Run from the repository root."""
from collections import Counter
from itertools import combinations, product

from pi_sidon_square import PLACES, digits, forced_masks

LENGTH = PLACES
WIDTH = 20


def transitions(h, Y):
    D = 2*h*h
    states = range((-D)//9, 1)
    steps = {}
    for d in range(10):
        row = {}
        for e in states:
            row[e] = []
            for z in (0, 1):
                y = (d-e+D*z) % 10
                if y in Y:
                    f = (e+y-d-D*z)//10
                    assert f in states
                    row[e].append((f, z))
        steps[d] = row
    return steps


def forced(word, steps):
    """Bit intersection over all paths. Return None if there are no paths."""
    paths = {e: 0 for e in steps[0]}
    for i in reversed(range(len(word))):
        new = {}
        for e, bits in paths.items():
            for f, z in steps[word[i]][e]:
                new[f] = new.get(f, -1) & (bits | (z << i))
        paths = new
    if not paths:
        return None
    mask = -1
    for bits in paths.values():
        mask &= bits
    return mask


def test(h, Y, phases):
    steps = transitions(h, Y)
    p = len(phases)
    missing = [0]*p
    count = 0
    for start in range(0, LENGTH, WIDTH):
        masks = []
        for j, dec in enumerate(phases):
            mask = forced(dec[start:start+WIDTH], steps)
            if mask is None:
                missing[j] += 1
                if missing[j] >= 2:
                    return "two empty blocks"
                mask = -1
            masks.append(mask)
        if any(2*sum((m >> i) & 1 for m in masks) > p
               for i in range(WIDTH)):
            count += 1
            if count > 2*p:
                return "forced majority"
    assert abs(h) == 3 and Y == (0, 1, 4, 5, 8, 9) and p == 1
    seq = phases[0]
    assert any(seq[k:k+3] == (1, 6, 8) for k in range(LENGTH-2))
    return "saturation"


def check():
    assert LENGTH % WIDTH == 0
    counts = Counter()
    for h in range(-9, 10):
        if h == 0:
            continue
        groups = [(0,)]
        if abs(h) <= 6:
            groups += [(9,), (36,), (63,)] if h % 3 == 0 else [(9, 36, 63)]
        for group in groups:
            phases = [digits(2*h, r, LENGTH) for r in group]
            for Y in combinations(range(10), 6):
                counts[test(h, Y, phases)] += 1
    print(dict(counts), "total", sum(counts.values()))


def discard(h, Y, M, dec):
    """Backward test, at most one odd ordered representation count."""
    A = h*h
    # A true ordered count is even in [0,2M], with at most one odd
    # value in [1,2M+1]. Reflection s -> 2M-s can give -1.
    current = [set(range(9*(Y[0]-(2*M+1)*A), 9*(Y[-1]+A))), set()]
    for k, digit in enumerate(reversed(dec), 1):
        previous = [set(), set()]
        for used in (0, 1):
            for t in current[used]:
                # After the first odd s, only even s are allowed.
                for s in range(used-1, 2*M+2, 1+used):
                    y = (digit - t + A*s) % 10
                    if y in Y:
                        previous[used | (s % 2)].add((t-digit+81*(y-A*s))//10)
        current = previous
        if not any(current):
            return k
    raise AssertionError((h, Y, M))


def test_alphabets():
    for M, d in ((3, 2), (2, 3), (1, 4), (1, 5)):
        count = worst = 0
        for h in range(1, 10):
            length = 2000 if h == 7 and d == 5 else 320
            dec = digits(162*h, 0, length)
            for Y in combinations(range(10), d):
                if d == h == 5 and len({y % 5 for y in Y}) == 5:
                    continue
                count += 1
                worst = max(worst, discard(h, Y, M, dec))
        print(f"M={M} d={d} cases={count} max_steps={worst}")


def test_fives():
    count, minimum = 0, PLACES
    for h in (-5, 5):
        for r in range(9):
            rows = list(zip(*(digits(2*h, r+9*j, PLACES) for j in range(9))))
            for Y in product(*[(j, j+5) for j in range(5)]):
                masks = forced_masks(Y, rows)
                # Weight five or more. Require a full orbit of nine distinct
                # rotations to avoid reusing any selected block.
                repeats = max((min(masks[v] for v in orbit)
                               for w in masks if sum(w) >= 5
                               for orbit in [{w[j:]+w[:j] for j in range(9)}]
                               if len(orbit) == 9), default=0)
                assert repeats >= 4, (h, r, Y, repeats)
                minimum = min(minimum, repeats)
                count += 1
    print(f"five-digit phase cases={count} min_repetitions={minimum}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
    test_alphabets()
    test_fives()
