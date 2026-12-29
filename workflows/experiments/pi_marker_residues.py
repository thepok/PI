"""Exact marker residue tests for the decimal square. Run from the repository root."""
from pi_sidon_square import digits, PLACES

N = PLACES


def narrow_window(dec, low, high, width):
    """Minimum counts for every modulus at least four, one allowed residue."""
    positions = [[] for _ in range(10)]
    for i in range(1, N-1 if width == 1 else N-4):
        test = dec[i] if width == 1 else 10*dec[i]+dec[i+1]
        if low <= test <= high:
            positions[dec[i-1]].append(i)
    for indices in positions:
        small = len(indices)
        for m in range(4, 12):
            counts = [0]*m
            for i in indices:
                counts[i % m] += 1
            small = min(small, len(indices)-max(
                count+counts[j-1]+counts[j-2] for j, count in enumerate(counts)))
        # Disjoint pairs of candidates with positions 3 to 9 apart.
        # Each pair supplies at least one usable position for any m >= 12.
        pairs = 0
        lo = 0
        for hi, i in enumerate(indices):
            while indices[lo] < i-9:
                lo += 1
            if indices[lo] <= i-3:
                pairs += 1
                lo = hi+1
        yield small, pairs



def groups(h):
    yield [0]
    if abs(h) <= 6:
        if h % 3:
            yield [9, 36, 63]
        else:
            for a in (9, 36, 63):
                yield [a]


def parity(h, D):
    """One-based offsets z, stored as z-1. Pick disjoint triples."""
    for r in range(2):
        for w in range(10):
            picks = []
            for t in range(1, N-1):
                if (t+1) % 2 != r or (picks and picks[-1]+3 > t):
                    continue
                if len(D) == 1:
                    count = int(D[0][t-1] == w and D[0][t] <= 5)
                else:
                    count = sum((d[t] == w and d[t+1] == 0) or
                                (d[t-1] == w and d[t] <= 8) for d in D)
                if count > len(D)//2:
                    picks.append(t)
            yield len(picks)


def check():
    mins = {1: N, 3: N}
    expected = {(0, 2, 1): [31, 16], (3, 6, 1): [49, 34], (2, 4, 1): [33, 17],
                (0, 17, 2): [14, 4], (9, 34, 2): [27, 12], (21, 49, 2): [32, 15]}
    narrow = {key: [N, N] for key in expected}
    for h in range(-9, 10):
        if not h:
            continue
        for js in groups(h):
            D = [digits(2*h, j, N) for j in js]
            mins[len(D)] = min(mins[len(D)], min(parity(h, D)))
        for j in range(81):
            dec = digits(2*h, j, N)
            for key, result in narrow.items():
                for a, b in narrow_window(dec, *key):
                    result[0] = min(result[0], a)
                    result[1] = min(result[1], b)
    print("minimum disjoint parity tests by phase count", mins)
    print("minimum counts by digit interval, small and large moduli", narrow)
    assert mins == {1: 196, 3: 7}
    assert narrow == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check()
