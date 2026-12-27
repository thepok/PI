"""Positive decimal shift sums. Label — experiment.

Run from the repository root with Python 3.10+ and NumPy. All tests use
integer arithmetic. Only the consecutive-start scan uses pi digits.
"""
from hashlib import sha256
from math import gcd
from pathlib import Path

import numpy as np


def legal(length):
    v = np.array([0], dtype=np.int64)
    for _ in range(length):
        v = np.concatenate([10*v[(v % 10)+d <= 9] + d for d in range(10)])
    return v


def largest_gaps(v):
    q = 11 * 10**6
    if len(v) != 113641:
        raise ArithmeticError("Unexpected count of admissible prefixes")
    marked = np.zeros(q+1, dtype=bool)
    for end in (11*v, 11*v+10-v % 10):
        for h in range(1, 10):
            p = (h * end) % q
            # Represent zero twice, at both ends of [0,q].
            marked[p] = marked[q-p] = True
    positions = np.flatnonzero(marked)
    diffs = np.diff(positions)
    best = int(diffs.max())
    gaps = [(int(positions[i]), int(positions[i+1]))
            for i in np.flatnonzero(diffs == best)]
    if best <= 90 or gaps != [(854200, 854700), (10145300, 10145800)]:
        raise ArithmeticError("Unexpected largest gaps")
    print("Denominator", q, "maximum gap", best, "endpoints", gaps)
    return gaps


def excluded(length, v):
    # For prefix v the positive image after multiplication by h starts
    # at h*v and extends by h*(10-v%10)/11 target cells. Reflect the
    # target indices for the negative images.
    size = 10**length
    seen = np.zeros(size, dtype=bool)
    for h in range(1, 10):
        start = h*v
        count = (h*(10-v % 10)+10)//11
        for offset in range(h):
            seen[(start[count > offset]+offset) % size] = True
    return np.flatnonzero(~(seen | seen[::-1]))


def verify_division(length, targets):
    # Independent exclusion check by long division, as in the nine-sum
    # note. Reflection preserves the list, so check only positive h.
    size = 10**length
    if not np.array_equal(targets, size-1-targets[::-1]):
        raise ArithmeticError("Asymmetric targets")
    for h in range(1, 10):
        for j in range(h):
            v, r = np.divmod(targets+j*size, h)
            possible = 11*r < h*(10-v % 10)
            for _ in range(length-1):
                prev = v // 10
                possible &= (v % 10 + prev % 10) <= 9
                v = prev
            if possible.any():
                raise ArithmeticError("A target survives division")


def order_cases(q):
    # Each next factor is 2, 5 or 10, and a multiple of the previous one.
    def extend(m, r, previous):
        for g in (2, 5, 10):
            if g % previous:
                continue
            if r >= g-1:
                yield from extend(m*g, r-g+1, g)
            else:
                for d in range(1, g):
                    if gcd(d, g) == 1:
                        yield m, r, g, d
    return extend(1, q, 1)


def projections(length, q, v, expected):
    targets = excluded(length, v)
    size = 10**length
    if len(targets) != expected:
        raise ArithmeticError("Unexpected number of target cells")
    verify_division(length, targets)
    checked = 0
    for m, r, g, d in order_cases(q):
        if m >= size:
            continue
        # All interval starts are multiples of this common divisor.
        scale = gcd(m, size//g)
        period = size//scale
        mask = np.zeros(period, dtype=bool)
        mask[(targets*(m//scale)) % period] = True
        reached = mask.copy()
        for j in range(1, r+1):
            reached |= np.roll(mask, -j*d*(period//g))
        starts = np.flatnonzero(reached)
        gap = int(np.diff(np.r_[starts, starts[0]+period]).max())*scale
        if gap > m:
            raise ArithmeticError((m, r, g, d, gap))
        checked += 1
    print(length, "digits,", len(targets), "targets,", q, "terms,",
          checked, "nontrivial projections checked")


def consecutive_counts(gaps):
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != (
            "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ValueError("Unexpected digits")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    precision = 14
    n = len(raw)-precision+1
    x = np.zeros(n, dtype=np.int64)
    for i in range(precision):
        x *= 10
        x += digits[i:i+n]
    combined = sum(x[i:i+n-8] for i in range(9)) % 10**precision
    print("Consecutive windows", len(combined))
    # Rational endpoints with denominator 11 * 10^6. Each unseen
    # tail contributes less than one unit at precision 14.
    lo = 11*combined
    hi = lo + 11*9
    for a, b in gaps:
        lower, upper = a*10**(precision-6), b*10**(precision-6)
        hits = np.flatnonzero((lo > lower) & (hi <= upper))
        misses = np.count_nonzero((hi <= lower) | (lo >= upper))
        # A wrap can only enter [0, 9 * 10^-14), disjoint from both gaps.
        if len(hits) + misses != len(combined):
            raise ArithmeticError("Unresolved window")
        print((a, b), "hits", len(hits), "first/last", int(hits[0]), int(hits[-1]),
              "largest spacing", int(np.diff(hits).max()))


def cost(q, a, b, low, high):
    # The target is (low/Q, high/Q).
    Q, D = 11_000_000, 10**6
    h = abs(b-a)
    t = 9*low - q*a*Q if b > a else q*a*Q - 9*high
    width = 9*(high-low)
    den = 9*h*Q
    least = 100
    for j in range(h):
        start = (t + 9*Q*j) % den
        first = (D*start + den-1) // den
        stop = (D*(start+width) + den-1) // den
        for n in range(first, stop):
            least = min(least, sum(map(int, str(n % D))))
    return least

def sparse_thresholds():
    cases = [(346280, 346390, 32, 29), (854200, 854700, 27, 26)]
    for low, high, fixed, variable in cases:
        pairs = {(a, b) for a in range(10) for b in range(10) if a != b}
        missed = [
            {p for p in pairs if cost(q, *p, low, high) > q}
            for q in range(1, 46)
        ]
        first_fixed = next(i+1 for i, m in enumerate(missed) if not m)
        at_most = next(i+1 for i in range(45)
                       if not set.intersection(*missed[:i+1]))
        if (first_fixed, at_most) != (fixed, variable):
            raise ArithmeticError("Unexpected sparse threshold")
        if fixed == 27 and not (missed[27] and missed[28]):
            raise ArithmeticError("Expected failures at counts 28 and 29")
        print("sparse thresholds", low, first_fixed, at_most)


if __name__ == "__main__":
    sparse_thresholds()
    six = legal(6)
    arcs = largest_gaps(six)
    projections(6, 30, six, 15078)
    projections(7, 29, legal(7), 623196)
    consecutive_counts(arcs)
