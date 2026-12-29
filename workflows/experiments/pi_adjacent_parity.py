"""Exhaustive finite check of the four-offset adjacent-pair window.

Run with Python 3 and assertions enabled.  Check all L >= 1 for offset
diameters through MAX_SPAN.  A word covers every integer
from min(0,u) to L-1+max(1,v), inclusive.  Its unused sites also obey
the ban on adjacent ones.  Every word extends by zeros outside its span.

Check the larger interval [max(0,u-1), L-max(v-u,-u)].  The original
interval has lower endpoint max(1,u-1) and ends two rows earlier.
Examples use the original interval for the mixed and left tests, and
the larger interval for the right tests.  All endpoints are inclusive.
"""

MAX_SPAN = 20


def offsets(d):
    """All u<v with distinct offsets 0,1,u,v of diameter d."""
    for j in range(2, d):
        yield j, d  # 0 < 1 < u < v
        yield j - d, j  # u < 0 < 1 < v
        yield 1 - d, 1 - j  # u < v < 0 < 1


def exhaustive():
    total = original = larger = mixed = pairs = 0
    cycles = longest = 0
    seeds = [[]]
    for d in range(1, MAX_SPAN + 1):
        seeds = [w + [b] for w in seeds for b in (0, 1) if not (w and w[-1] and b)]
        for u, v in offsets(d):
            pairs += 1
            start = min(0, u)
            i, j, k = -start, u - start, v - start
            left, a, b, right = sorted((i, i + 1, j, k))
            assert 0 == left < a < b < right == d
            lo = max(0, u - 1)
            margin = max(v - u, -u)
            for seed in seeds:
                # Row n determines the new rightmost bit uniquely by
                # parity.  The same equation recovers the leftmost bit,
                # so the shift on all d-bit states is a permutation.
                # We must either fail adjacency or return to the seed.
                x = seed.copy()
                n = 0
                while True:
                    bit = x[n] ^ x[n + a] ^ x[n + b]
                    if bit and x[-1]:
                        break
                    x.append(bit)
                    assert x[n + i] + x[n + i + 1] == abs(x[n + j] - x[n + k])
                    n += 1
                    if x[-d:] == seed:
                        break

                if n and x[-d:] == seed:
                    # The word repeats forever.  Test a complete period
                    # for the stronger absence of one of the two kinds.
                    assert not any(x[:n]) or not any(
                        x[r + j] and x[r + k] for r in range(n)
                    )
                    cycles += 1
                    continue

                # One seed gives exactly one valid word at each length
                # 1,...,L.  For these nested windows the latest right
                # endpoint suffices.  Count each prefix separately.
                L = len(x) - d
                longest = max(longest, L)
                total += L
                end = L - margin
                larger += max(0, end - lo + 1)
                original += max(0, end - 2 - max(1, lo) + 1)
                seen_one = seen_stationary = False
                for n in range(lo, end + 1):
                    stationary = x[n + j] and x[n + k]
                    assert not (seen_one and stationary), (u, v, L, n, x)
                    seen_one = seen_one or x[n + i]
                    if max(1, lo) <= n <= end - 2:
                        # The original window ending at n corresponds
                        # to prefix length n + margin + 2.
                        if stationary:
                            seen_stationary = True
                        if seen_stationary and seen_one:
                            mixed += 1

    assert pairs == 3 * (MAX_SPAN - 1) * (MAX_SPAN - 2) // 2
    assert 0 < mixed <= original <= larger <= total
    print("PASS: span <= %d, all L >= 1" % MAX_SPAN)
    print("offset pairs:", pairs, "periodic seeds with offsets:", cycles)
    print("finite runs only, longest L:", longest, "words with offsets and L:", total)
    print("nonempty original windows:", original, "with both kinds:", mixed)
    print("nonempty larger windows:", larger)


def example(kind, u, v, L, digits, t, n):
    """Direct checks at signed positions, independent of the recurrence."""
    assert len(set((0, 1, u, v))) == 4 and u < v
    assert set(digits) <= set("01") and "11" not in digits
    assert len(digits) == L + max(1, v) - min(0, u)
    x = dict(enumerate(map(int, digits), min(0, u)))
    for r in range(L):
        assert x[r] + x[r + 1] == abs(x[r + u] - x[r + v])
    assert x[t] == x[n + u] == x[n + v] == 1
    lo, hi = max(1, u - 1), min(L - (v - u) - 2, L + u - 2)
    if kind == "mixed":
        assert lo <= n < t <= hi
    elif kind == "left":
        assert 0 <= t == lo - 1 < lo <= n <= hi
    else:
        assert kind == "right" and lo <= t <= hi < n == hi + 3 < L
    print(
        "%s: u=%d v=%d L=%d J=[%d,%d] one=%d stationary=%d word=%s"
        % (kind, u, v, L, lo, hi, t, n, digits)
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    exhaustive()
    example("mixed", 4, 7, 12, "1000000100100010100", 7, 3)
    example("left", 5, 8, 10, "100100001010010101", 3, 5)
    example("right", 7, 15, 17, "10100010100001010100101001010101", 6, 10)
    example("right", -5, -2, 10, "1000101001000001", 1, 6)
