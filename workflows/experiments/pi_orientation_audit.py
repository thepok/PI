"""Label: experiment. Internal rise and fall counts without wraparound.

Run with Python 3.10+ and NumPy from the PI repository root.
"""
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path

import numpy as np


def cycles():
    cases = 0
    for b, size in [(2, 13), (3, 9)]:
        for x in product(range(b), repeat=size):
            rises = [any(a < c for a, c in zip(x, x[r:])) for r in range(1, size)]
            falls = [any(a > c for a, c in zip(x, x[r:])) for r in range(1, size)]
            for r, up in enumerate(rises, 1):
                if up:
                    continue
                for s in range(1, size-r+1):
                    if not falls[s-1]:
                        g = gcd(r, s)
                        if x[:-g] != x[g:]:
                            raise ArithmeticError("cyclic comparison failed")
                        cases += 1
    print("Opposite missing directions with r+s <= block length:", cases)


def report(tag, data, root):
    # N=root^4, R=N^1/2, u=N^3/4, no rounding.
    n, R, u = root**4, root**2, root**3
    x = data[u:n]
    if len(x) != n-u:
        raise ValueError("insufficient data")
    up, down = [], []
    for r in range(1, R+1):
        up.append(int(np.count_nonzero(x[:-r] < x[r:])))
        down.append(int(np.count_nonzero(x[:-r] > x[r:])))
    print(tag, "N", n, "u", u, "R", R,
          "min rises and lag", min(up), up.index(min(up))+1,
          "min falls and lag", min(down), down.index(min(down))+1)


def run():
    cycles()
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != (
            "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ValueError("unexpected digits")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    control = np.ones_like(digits)
    control[1::2] += digits[:len(digits)//2] % 2
    for root in [10, 20, 32, 46]:
        report("pi", digits, root)
        report("11/12", control, root)


if __name__ == "__main__":
    run()
