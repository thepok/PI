"""Exact finite checks for the decimal square and sparse markers (Python 3.10+)."""
from collections import Counter
from itertools import combinations, product

PLACES = 8400
SCALE = 10 ** (PLACES + 16)


def arctan(q):
    """Integer approximation to SCALE * arctan(1/q) and absolute error bound."""
    z, k, v = 0, 0, SCALE // q
    while v:
        z += (-1)**k * (v // (2*k + 1))
        v //= q*q
        k += 1
    return z, k + 1


a, da = arctan(5)
b, db = arctan(239)
P, ERROR = 16*a - 4*b, 16*da + 4*db


def digits(m, r, length):
    """First length fractional digits of m*pi + r/81, including for m<0."""
    x = 81*m*P + r*SCALE
    e = 81*abs(m)*ERROR
    den = 81*(SCALE // 10**length)
    z = (x-e) // den
    assert z == (x+e) // den
    # Short chunks also work with Python's decimal string conversion limit.
    out = []
    for _ in range((length+11)//12):
        z, t = divmod(z, 10**12)
        out.append(f"{t:012d}")
    return tuple(map(int, "".join(reversed(out))[-length:]))


def discard(h, Y, M, dec):
    """Backward test, at most one odd ordered representation count."""
    A = h*h
    current = [set(range(9*(Y[0]-2*M*A), 9*Y[-1])), set()]
    for k, digit in enumerate(reversed(dec), 1):
        previous = [set(), set()]
        for used in (0, 1):
            for t in current[used]:
                # After the first odd s, only even s are allowed.
                for s in range(0, 2*M+1, 1+used):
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


def forced_masks(Y, rows):
    """Nine phases per row. Six digits plus one extra position per block."""
    D = {d % 10: d for y in Y for d in (y, y-5)}
    assert len(D) == 10
    step = {}
    for digit in range(10):
        for carry in (-1, 0):
            d = D[(digit-carry) % 10]
            new = (d+carry-digit)//10
            assert new in (-1, 0)
            step[digit, carry] = new, int(d not in Y)
    masks = Counter()
    for i in range(0, len(rows)-6, 7):
        bits = []
        for phase in range(9):
            c, e = -1, 0
            for pos in range(i+5, i-1, -1):
                c, s = step[rows[pos][phase], c]
                e, t = step[rows[pos][phase], e]
            bits.append(s & t)
        masks[tuple(bits)] += 1
    return masks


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
                assert repeats >= 3, (h, r, Y, repeats)
                minimum = min(minimum, repeats)
                count += 1
    print(f"five-digit phase cases={count} min_repetitions={minimum}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    test_alphabets()
    test_fives()
