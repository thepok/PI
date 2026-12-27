"""Exact lag counts, determinant checks and a finite distinct-difference control."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path

import numpy as np


def check(ok):
    if not ok:
        raise ArithmeticError("lag certificate")


def determinant(matrix):
    # Convert entries before multiplication. The determinant need not fit int64.
    total = 0
    for p in permutations(range(4)):
        v = 1
        for i, j in enumerate(p):
            v *= int(matrix[i, j])
            if sum(t > j for t in p[:i]) % 2:
                v = -v
        total += v
    return total


def check_growth():
    cases = 0
    for r in range(1, 13):
        for mask in range(1, 2**r):
            a = {i for i in range(r) if mask >> i & 1}
            b = {(i-j) % r for i in a for j in a}
            c = {(i+j) % r for i in a for j in b}
            if 2*len(c) < 3*len(a):
                check({(i+j) % r for i in b for j in b} == b and len(c) == len(b))
            cases += 1
    print("nonempty residue sets", cases)


def compare(name, digits, low, high, rare=None):
    n = len(digits)
    # The largest feature is 81, so the four-by-four Gram entries are exact.
    check(81*81*n < 2**63 and digits.min() >= 0 and digits.max() <= 9)
    rows = np.array([(1, a, b, (a-b)**2) for a in range(10) for b in range(10)],
                    dtype=np.int64)
    lags, counts, dets, fourth = [], [], [], []
    for r in range(low, high+1):
        ids = 10*digits[low:n-r] + digits[low+r:n]
        h = np.bincount(ids, minlength=100).astype(np.int64)
        check(h.sum() == n-r-low)
        gram = rows.T @ (h[:, None]*rows)
        det = determinant(gram)
        check(det >= 0)
        if rare is not None:
            check(h[11] <= 1 and (h[11] == 1) == (r in rare))
            check(det == 4*int(h[0])*int(h[1])*int(h[10])*int(h[11]))
        counts.append(int(np.count_nonzero(h)))
        if det:
            fourth.append(int(np.partition(h, -4)[-4]))
            lags.append(r)
            dets.append(det)
    check(dets and min(fourth) > 0)
    if rare is not None:
        check(set(lags) == rare)
    print(name, "positive", len(lags), "of", high-low+1, "pairs", min(counts),
          max(counts), "min positive det", min(dets), "at", lags[dets.index(min(dets))],
          "fourth range", min(fourth), max(fourth))


def main():
    check_growth()
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    n, low, high = 1_000_000, 100, 1_000
    digits = np.frombuffer(raw[:n], dtype=np.uint8)-48
    compare("pi", digits, low, high)
    # One marker per indicated binary power, so all positive differences differ.
    pos = [2**j for j in range(7, 20)]
    control = np.zeros(n, dtype=np.uint8)
    control[pos] = 1
    rare = {i-j for i in pos for j in pos if low <= i-j <= high}
    compare("powers of two", control, low, high, rare)


if __name__ == "__main__":
    main()
