"""Check the finite signed array in 20261227-four-offsets.md using rationals."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def ternary():
    offsets = (0, 1, 7, 8, 10, 12)
    c = (6, -2, -9, -6, 10, -1)
    words = '000002 010000 221001 100102 110100 200202 210200 011011 102010 222012 020112'
    xs = [tuple(int(d) - 1 for d in word) for word in words.split()]
    assert all(sum(a*t for a, t in zip(c, x)) == 0 for x in xs)
    assert sum(a*3**i for i, a in zip(offsets, c)) == 0
    pairs = defaultdict(list)
    for i, j in combinations(range(6), 2):
        pairs[offsets[j] - offsets[i]].append((i, j))
    copies = [(0, 1, 2, 3), (3, 4, 4, 5), (0, 2, 1, 3)]
    assert sorted(tuple(v[0]+v[1]) for v in pairs.values() if len(v)>1) == sorted(copies)
    assert max(map(len, pairs.values())) == 2
    assert len({tuple(offsets[i]-offsets[a] for i in (b, d))
                for a, b, d in combinations(range(6), 3)}) == 20
    rows = [list(row) for row in zip(*xs)][:5]
    for i, j, k, l in copies:
        for r in (1, 2):
            rows.append([x[k]**r * x[l]**(3-r)
                         - 3**(offsets[k]-offsets[i])*x[i]**r*x[j]**(3-r) for x in xs])
    det = 1
    for j in range(len(xs)):
        p = next(p for p in range(j, len(xs)) if rows[p][j] % 5)
        if p != j:
            rows[j], rows[p] = rows[p], rows[j]
            det *= -1
        det *= rows[j][j]
        for k in range(j+1, len(xs)):
            t = rows[k][j]*pow(rows[j][j], -1, 5)
            rows[k] = [(x-t*y) % 5 for x, y in zip(rows[k], rows[j])]
    print("ternary determinant modulo five", det % 5)
    assert det % 5 == 1


def main():
    ternary()
    offsets = (0, 1, 8, 9, 10, 12, 14)
    normal = (2, -1, -2, -3, -2, -3, 1)
    pairs = {
        '0101000': -7253, '1111000': -21759, '0010100': -41988,
        '1101100': -10920, '0100010': -16299, '1110010': -765,
        '1001010': -23556, '1100110': -8532,
    }
    weights = {}
    for raw, z in pairs.items():
        w = tuple(map(int, raw))
        weights[w] = z
        weights[tuple(1 - x for x in w)] = -z
    assert len(weights) == 16 and sum(weights.values()) == 0
    assert all(sum(a*x for a, x in zip(normal, w)) == -4 for w in weights)

    copies = defaultdict(list)
    for k in range(1, len(offsets) + 1):
        for subset in combinations(range(len(offsets)), k):
            u = offsets[subset[0]]
            shape = tuple(offsets[j] - u for j in subset)
            copies[shape].append((u, subset))
    repeated = 0
    for shape, views in copies.items():
        if len(views) < 2:
            continue
        repeated += 1
        for word in product((0, 1), repeat=len(shape)):
            masses = {Fraction(sum(z for w, z in weights.items()
                                   if tuple(w[i] for i in view) == word), 2**u)
                      for u, view in views}
            assert len(masses) == 1
            if all(word):
                value = masses.pop()
                if len(shape) == 1:
                    assert value == 8
                print(shape, [u for u, _ in views], value)
    assert len(copies) == 112 and repeated == 8


if __name__ == "__main__":
    main()
