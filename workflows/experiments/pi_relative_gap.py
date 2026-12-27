"""Integer interval audit of the relative pair test. Python 3, no dependencies."""
from math import isqrt
from pathlib import Path
from sys import argv

L = 22
P = 10**L


def window(a, eta):
    return isqrt((a * 3**a - 1)//eta) + 1


def columns(d, m):
    z = int(d[m:m+L])
    values = [z]
    for b in d[m+L:2*m+L-1]:
        z = (10*z+b-48) % P
        values.append(z)
    assert len(values) == m
    values.sort()
    return values


def pair(v, low, high):
    m = len(v)
    j = 0
    for i, x in enumerate(v):
        while j < m and v[j] < x+low:
            j += 1
        if j >= m:
            while j < i+m and v[j-m] < x+low-P:
                j += 1
        if j < m and v[j] <= x+high:
            return True
        if m <= j < i+m and v[j-m] <= x+high-P:
            return True
    return False


def audit(d, eta):
    hits, misses = [], []
    extended = len(d) == 16_777_316
    start = (24 if eta == 1 else 26) if extended else max(3, eta+1)
    for a in range(start, 30 if extended else 26):
        m = window(a, eta)
        if 2*m+L-1 > len(d):
            break
        assert 2*m+L-1 <= len(d)
        D = a * 3**a
        low, high = (a-eta)*P, (a+eta)*P
        v = columns(d, m)
        sure = pair(v, (low+D-1)//D+1, high//D-1)
        if not sure:
            assert not pair(v, low//D, (high+D-1)//D), a
        (hits if sure else misses).append(a)
    print("hit", len(hits), hits)
    print("miss", len(misses), misses)


if __name__ == "__main__":
    d = Path(argv[1]).read_bytes().strip()
    assert len(d) in (4_700_000, 16_777_316) and d.isdigit()
    t = bytes(48+(i.bit_count() & 1) for i in range(len(d)))
    for eta in [1, 8]:
        print("pi", eta)
        audit(d, eta)
        print("Thue-Morse", eta)
        audit(t, eta)
