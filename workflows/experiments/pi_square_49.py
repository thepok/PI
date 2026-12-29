"""Run python workflows/experiments/pi_square_49.py with assertions enabled (Python 3.10+)."""

import itertools, sys

N = 80_000
Y = (0, 1, 2, 4, 5, 7, 8)
F = {3, 6, 9}


def reference():
    # Machin and alternating series bounds in integer units.
    B = 10 ** (N + 20)

    def atan(q):
        z = 0
        v = B // q
        k = 0
        while v:
            z += (-1) ** k * (v // (2 * k + 1))
            v //= q * q
            k += 1
        return z, k + 1

    a, e = atan(5)
    b, f = atan(239)
    v = 16 * (16 * a - 4 * b)
    err = 16 * (16 * e + 4 * f)
    assert (v - err) // 10**20 == (v + err) // 10**20
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(N + 10)
    d = str(v // 10**20)[-N:]
    return tuple(map(int, d))


def transitions(a, b):
    # state 2*x + flag for carry x and next digit b
    E = [[] for _ in range(10)]
    for d in range(10):
        for x, t, z in itertools.product(range(16), range(2), range(2)):
            q, y = divmod(x + d + 128 * z, 10)
            if y not in F and not (y == a and t):
                E[d].append((2 * x + t, 2 * q + (y == b), z))
    return E


def witness(E, word):
    # Carry states extendible through earlier digits.
    prefix = [set(range(32))]
    for d in word:
        prefix.append({u for u, v, z in E[d] if v in prefix[-1]})
    # Intersect mandatory ones over all paths from later digits.
    bits = {2 * x: 0 for x in range(16)}
    pairs = {}
    for i in reversed(range(len(word))):
        forced = -1
        new = {}
        for u, v, z in E[word[i]]:
            if u not in bits or v not in prefix[i]:
                continue
            if not z:
                forced &= bits[u]
            new[v] = new.get(v, -1) & (bits[u] | (z << i))
        bits = new
        if forced == -1:
            return 1
        pairs[i] = forced
        while forced:
            j = (forced & -forced).bit_length() - 1
            if pairs[i] & pairs[j]:
                return 3
            forced &= forced - 1
    return 0


def check27():
    for last in range(10):
        word = (9, 8, 5, 1, last)
        for x in range(16):
            for counts in itertools.product(range(3), repeat=5):
                if counts.count(1) > 1 or counts[0] + counts[4] >= 2:
                    continue
                q = x
                right = -1
                for d, z in zip(reversed(word), reversed(counts)):
                    q, y = divmod(q + d + 64 * z, 10)
                    if y in F or (y, right) == (2, 7):
                        break
                    right = y
                else:
                    raise AssertionError((last, x, counts))


def report(dec):
    ends = []
    for a, b in itertools.product(Y, repeat=2):
        if (a, b) in {(0, 0), (2, 7), (2, 8)}:
            continue
        E = transitions(a, b)
        count = 0
        for i in range(0, len(dec), 50):
            if witness(E, dec[i : i + 50]):
                count += 1
                if count == 5:
                    ends.append((i + 50, a, b))
                    break
        assert count == 5, (a, b, count)
    k = next(i + 1 for i in range(len(dec) - 4) if dec[i : i + 4] == (9, 8, 5, 1))
    print(len(ends), max(ends), k, flush=True)
    return len(ends), max(ends), k


if __name__ == "__main__":
    check27()
    d = reference()
    assert report(d) == (46, (30350, 7, 0), 45712)
    assert report(tuple(9 - x for x in d)) == (46, (76600, 4, 0), 1491)
