"""Test every candidate continuation on a Salikhov denominator grid. Python 3.10+."""

from math import gcd
from pi_denominator_menus import data, pi_bounds


def candidates(n, prefix, k, length, D, u):
    """Use only the prefix and denominator data. Retain one full cell on either side."""
    A = D * u
    B = 4**n * 10**length
    span = 10**(length-k)
    low = prefix * span
    high = low + span - 1
    # rB/A must lie in [X-1, X+2] for the cell X in [low, high].
    first = ((low-1)*A + B-1) // B
    last = (high+2)*A // B
    for r in range(first, last+1):
        a = max(low, (r*B + A-1)//A - 2)
        b = min(high, r*B//A + 1)
        if a <= b:
            yield r, [str(x-low).zfill(length-k) for x in range(a, b+1)]


def prefix_only(k):
    """Enclose the old prefix with a short, adaptively refined Machin sum."""
    scale = 10**k
    m = k//8 + 1
    while True:
        lo, hi = pi_bounds(m)
        if int(lo * scale) == int(hi * scale):
            return int(lo * scale)
        m += 1


def independent_check(n, length, D, u):
    """Separate check that a sufficiently accurate grid point exists at this n."""
    lo, hi = pi_bounds(n)
    A = D * u
    v = round(lo*A / 4**n)
    assert v == round(hi*A / 4**n)
    a, b = lo*A-v*4**n, hi*A-v*4**n
    accurate = max(abs(a), abs(b)) * 10**length <= A
    if not accurate:
        assert a*b > 0 and min(abs(a), abs(b)) * 10**length > A
    return accurate, u // gcd(u, v) >= 10**n


def scan(n, mode, d, u, width=1):
    """No numerator of the Salikhov form, no input digits past the specified prefix."""
    U = 1 << (u-1).bit_length()
    length = 293*n//50
    slack = n//50 if mode == "linear" else len(str(n-1))
    k = len(str(d * U // 4**n)) - 1 - slack
    prefix = prefix_only(k)
    cells = points = 0
    minima = [length] * (10**width)
    for _, suffixes in candidates(n, prefix, k, length, d, u):
        points += 1
        for word in suffixes:
            cells += 1
            if width == 1:
                minima = [min(v, word.count(str(i))) for i, v in enumerate(minima)]
            else:
                counts = [0]*len(minima)
                for i in range(len(word) - width + 1):
                    counts[int(word[i:i+width])] += 1
                minima = list(map(min, minima, counts))
    assert cells >= points > 0
    return k, length, points, cells, min(minima)


def control(n, d, u):
    """An explicit exceptional v in the same size range, with a different old prefix."""
    U = 1 << (u-1).bit_length()
    length = 293*n//50
    k = len(str(d * U // 4**n)) - 1 - len(str(n-1))
    m, j = 0, 1
    while j <= n:
        m += 10**(2*n - 2*j)
        j *= 4
    assert j == 4*n and 2*n < k < length < 8*n-1
    trunc = 3*10**(2*n) + m
    prefix = trunc * 10**(k - 2*n)
    a, b = d * trunc, 4**n * 10**(2*n)
    s = b // gcd(a, b)
    v = U // s * s
    assert U//2 < v <= U and s >= 10**n
    target = a*v//b
    assert target*b == a*v
    assert any(r == target and "0"*(length-k) in cells
               for r, cells in candidates(n, prefix, k, length, d, v))
    print("sparse control", n, "zero continuation verified")


def check_enumerator():
    """For small grids compare against all r and suffixes near the test prefix."""
    for n, k, length, d, v in [(1, 1, 3, 10, 4), (1, 1, 3, 3, 11),
                                (2, 1, 4, 9, 21), (3, 2, 3, 100, 8)]:
        p = 31 if k == 1 else 314
        A, B = d*v, 4**n * 10**length
        brute = set()
        for r in range(5*A//4**n + 1):
            for i in range(10**(length-k)):
                x = p * 10**(length-k) + i
                if A*(x-1) <= r*B <= A*(x+2):
                    brute.add((r, str(i).zfill(length-k)))
        assert brute == {(r, w) for r, cells in candidates(n,p,k,length,d,v) for w in cells}


if __name__ == "__main__":
    check_enumerator()
    print("n mode K L points cells min_per_digit accurate large")
    for n in (50, 75, 100, 125, 150, 175, 200):
        D, _, _, u = data(n)
        for mode in ("linear", "log"):
            result = scan(n, mode, D, u)
            print(n, mode, *result, *independent_check(n, result[1], D, u), flush=True)
    D, _, _, u = data(64)
    control(64, D, u)
