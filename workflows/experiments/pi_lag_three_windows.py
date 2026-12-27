"""Finite decimal calibration of the three-pair certificate. Run from PI root."""
from hashlib import sha256
from math import isqrt
from pathlib import Path

import numpy as np

from pi_lag_audit import S, check, constants, cosine, rows, sums


def main():
    constants()
    check(S == 100_000)
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and len(raw) == 4_700_000)
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    values = rows(np.frombuffer(raw, dtype=np.uint8)-48, cosine())
    check(2*S*len(raw) < 2**63 and 2*S*64*10**9 < 2**63 and (4*S*64)**2 < 2**63)
    # An upper bound for the same score, at one common start.
    pos = 4_503_787
    scores = []
    for k in range(1, 27):
        w, u, v = (int(col[pos:pos+k].sum()) for col in values)
        scores.append((904_599_781*w + 10**9-1)//10**9 - isqrt(u*u + v*v) + 49*k)
    check(max(scores) <= 6_241)
    print("start", pos, "upper bound for lengths 1 to 26", max(scores), "units of 1/S")
    for k in (12, 16, 20, 24, 25, 26, 27, 28, 32, 64):
        w, u, v = (sums(col, k) for col in values)
        norm2 = u*u + v*v
        upper = np.sqrt(norm2).astype(np.int64) + 1
        check(upper.min() >= 0 and upper.max() < 4*S*64 and np.all(upper*upper >= norm2))
        score = 904_599_781*w//10**9 - upper - 49*k
        if k == 27:
            check(len(w) == 4_699_968 and score.min() >= 35_436)
        print(k, len(w), int(score.min()), int(np.count_nonzero(score <= 15_000)))


if __name__ == "__main__":
    main()
