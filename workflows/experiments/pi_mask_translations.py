"""Exact finite tests for the conditional translation estimate. Requires NumPy."""
from hashlib import sha256
from pathlib import Path

import numpy as np


DIGITS = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
DEPTH = 13
SCALE = 10**DEPTH
COUNT = 100_000
STARTS = (10, 40, 100, 1_000, 10_000, 100_000, 1_000_000, 4_600_000)
if COUNT * SCALE + 9 * COUNT >= 2**63:
    raise ArithmeticError("int64 range")
M = np.arange(1, COUNT+1, dtype=np.int64)


def tenths(coeffs, tail):
    """First digit after multiplying the series, with exact fallback."""
    head = 0
    for c in coeffs[:DEPTH]:
        head = (10*head + int(c)) % SCALE
    units = head*M % SCALE
    out = units // (SCALE//10)
    crosses = (units % (SCALE//10)) + M*tail >= SCALE//10
    for j in np.flatnonzero(crosses):
        m, partial, den = int(j)+1, head, SCALE
        for c in coeffs[DEPTH:]:
            partial, den = 10*partial+int(c), 10*den
            lo, hi = 10*m*partial//den, 10*m*(partial+tail)//den
            if lo == hi:
                out[j] = lo % 10
                break
        else:
            raise ArithmeticError(("unresolved digit", m, tail))
    return out


def cells(d, delay):
    x = tenths(d, 1)
    f = d[delay:]
    indicator = tenths((f != 0).astype(np.int64), 1)
    jump = tenths((f[:-1]-f[1:])**2, 9)
    return np.bincount(100*x+10*indicator+jump, minlength=1000).reshape(10, 10, 10)


def run(label, digits):
    tv = []
    hits = []
    for i in STARTS:
        d = digits[i:i+100]
        a = cells(d, 1)
        # Numerator for total variation, denominator 2*COUNT.
        tv.append([int(np.abs(a-np.roll(a, 10//p, axis=0)).sum()) for p in (2, 5)])
        joint = cells(d, 4)[:, [0, 9], :][:, :, [0, 9]].sum(axis=(1, 2))
        hits.extend(joint.tolist())
    print(label, "translation L1 ranges in counts", np.min(tv, axis=0),
          np.max(tv, axis=0), "delayed digit counts", (min(hits), max(hits)),
          "zeros", hits.count(0))
    return np.array(tv)


def main():
    raw = DIGITS.read_bytes().strip()
    if not (raw.isdigit() and len(raw) == 4_700_000
            and sha256(raw+b"\n").hexdigest() == CHECKSUM):
        raise ArithmeticError("input mismatch")
    d = np.frombuffer(raw, dtype=np.uint8).astype(np.int64)-48
    run("pi", d)
    # Fixed control words with no adjacent nonzero digits.
    bits = np.zeros_like(d)
    bits[1::2] = d[1::2] % 2
    for h, column in [(2, 0), (5, 1)]:
        tv = run(f"0/{h}", h*bits)
        if not (tv[:, column] == 2*COUNT).all():
            raise ArithmeticError("expected disjoint translated cells")


if __name__ == "__main__":
    main()
