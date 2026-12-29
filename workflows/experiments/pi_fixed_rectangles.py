"""Check recurrent link predictions on isolated clusters and the decimal target."""

from itertools import combinations


def subsets(indices):
    for n in range(len(indices) + 1):
        yield from combinations(indices, n)


def rectangle(word, lag):
    neighbors = {}
    for i in range(len(word) - lag - 1):
        a, b = word[i:i+2], word[i+lag:i+lag+2]
        neighbors.setdefault(a, set()).add(b)
    return any(len(u & v) >= 2 for u, v in combinations(neighbors.values(), 2))


def check_word(word, expected, limit):
    largest = max((s for s in range(1, limit + 1) if rectangle(word, s)), default=0)
    assert largest == expected, (word, largest, expected)


def check(width=8):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # Any word window used here sees at most one isolated cluster in
    # a limit word. Padding samples all undisturbed background phases.
    bound = 3 * width + 6
    pad = bound + 10
    totals = [0, 0, 0]
    for rest in subsets(range(1, width + 1)):
        positions = (0,) + rest
        diameter = positions[-1]
        if all(y-x >= 2 for x, y in zip(positions, rest)):
            block = "".join("1" if j in positions else "0" for j in range(diameter+1))
            check_word("0"*pad + block + "0"*pad, diameter+1 if rest else 0, bound)
            totals[0] += 1
        block = "".join("00" if j in positions else "10" for j in range(diameter+1))
        check_word("10"*pad + block + "10"*pad, 2*diameter+1, bound)
        totals[1] += 1
        if len(positions) % 2:
            for sign in (-1, 1):
                gaps = [3] * (diameter+1)
                for k, j in enumerate(positions):
                    gaps[j] += sign * (-1)**k
                block = "".join("1" + "0"*(g-1) for g in gaps)
                check_word("100"*pad + block + "100"*pad, 3*diameter-1 if rest else 0, bound)
                totals[2] += 1
    print("Clusters by background period 1, 2, 3:", totals)
    for h in range(1, 10):
        for factor in (-999, -9, 9, 999):
            for k in range(1, 5):
                r = (factor * h % 10**k) * 10**(4-k)
                assert not (4610 <= r <= 4990 or 5010 <= r <= 5390)
    print("Decimal accumulation intervals checked through depth four.")


if __name__ == "__main__":
    check()
