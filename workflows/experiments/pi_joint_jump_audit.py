"""Finite calibration for simultaneous approximation of the squared-jump mask."""
from hashlib import sha256
from pathlib import Path

import numpy as np


K = 18
S = 10**K
M = 10**6


def audit(digits):
    B = 10**(K//2)
    if not (len(digits) >= K+1 and B**2 == S and 3*(S+B*M) < 2**63 and 81*M < S//1000):
        raise ArithmeticError("grid")
    d = list(map(int, digits[:K+1]))
    x = y = 0
    for a, b in zip(d, d[1:]):
        x = 10*x + a
        y = 10*y + (a-b)**2
    # Multiply the mask pair by 9 to eliminate the constant digit.
    x, y = 9*x % S, 9*y % S
    m = np.arange(1, M+1, dtype=np.int64)
    def residues(t):
        hi, lo = divmod(t, B)
        return (((m*hi) % B)*B + m*lo) % S

    u = residues(x)
    u = np.minimum(u, S-u)
    v = residues(y)
    # 0 <= true coordinate - truncated coordinate <= 9*m or 81*m units,
    # respectively, before reduction mod 1.
    inside = (u+9*m < S//1000) & (3*v > S) & (3*(v+81*m) < 2*S)
    possible = (u-9*m < S//1000) & (3*(v+81*m) > S) & (3*v < 2*S)
    v = np.minimum(v, S-v)
    lo = int(np.maximum(u-9*m, v-81*m).min())
    hi = int(np.maximum(u+9*m, v+81*m).min())
    return int(inside.sum()), int(possible.sum()), max(0, lo), hi


def main():
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not (raw.isdigit() and len(raw) == 4_700_000 and sha256(raw+b"\n").hexdigest()
            == "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ArithmeticError("input")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    packed = np.ones(len(digits), dtype=np.uint8)
    packed[1::2] += digits[1::2] % 2
    alternating = np.ones(len(digits), dtype=np.uint8)
    alternating[1::2] = 2*(digits[1::2] % 2)
    for name, stream in [("pi", digits), ("45", 4+digits % 2), ("11 or 12", packed),
                         ("10 or 12", alternating)]:
        rows = [audit(stream[100_000*j:]) for j in range(1, 47)]
        low, high, sep, near = zip(*rows)
        print(name, "windows", len(rows), "box min", min(low), "box max", max(high),
              "total box bounds", sum(low), sum(high), "R > 99/M", sum(r*M > 99*S for r in sep),
              "R <= 99/M", sum(r*M <= 99*S for r in near))


if __name__ == "__main__":
    main()
