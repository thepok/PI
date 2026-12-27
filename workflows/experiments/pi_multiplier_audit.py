"""Label: experiment. Short ranges of multipliers of pi and a control.

Run from the repository root with Python 3.10+ and NumPy. Uses integer
long multiplication with lower and upper carries so no guessed suffix
can affect an accepted sample. The theorem has no effective threshold.
"""
from pathlib import Path
from hashlib import sha256
import numpy as np


def bound_starts(digits, multipliers, starts, length):
    """Count length-k words, tracked right to left with unknown final carry."""
    modulus = 10**length
    kept = starts + length - 1
    upper = multipliers - 1
    lower = np.zeros_like(upper)
    for d in reversed(digits[kept:]):
        upper = (upper + int(d)*multipliers)//10
        lower = (lower + int(d)*multipliers)//10
    if not np.array_equal(lower, upper):
        raise ArithmeticError("need more guard digits")
    word = np.zeros_like(lower)
    counts = np.zeros((len(lower), modulus), dtype=np.int32)
    rows = np.arange(len(lower))
    for pos in reversed(range(kept)):
        total = lower + int(digits[pos])*multipliers
        lower, d = np.divmod(total, 10)
        word = word//10 + d*(modulus//10)
        if pos < starts:
            counts[rows, word] += 1
    if not np.all(counts.sum(axis=1) == starts):
        raise ArithmeticError("incorrect number of starts")
    return counts


def report(label, digits, offsets, n, k):
    counts = bound_starts(digits, offsets, n, k)
    mins = counts.min(axis=1)
    worst = np.abs(counts*(10**k)-n).max(axis=1)
    print(f"{label}: all {10**k} words for {(mins>0).sum()}/{len(mins)} multipliers,"
          f" maximum relative error <= 1/2 for {(2*worst<=n).sum()}/{len(mins)},"
          f" first multiplier sees {(counts[0]>0).sum()} words")


def main():
    raw = Path("workflows/experiments/data/pi_digits_1048596.txt").read_bytes().strip()
    if sha256(raw+b"\n").hexdigest() != "77eeccb0067283e14c460b33dc230de54ef15c2e825fc2a35c984fb6984bf684":
        raise ValueError("unexpected data")
    n, k = 12000, 2
    digits = np.frombuffer(raw, dtype=np.uint8)[:n+100]-48
    control = np.ones_like(digits)
    control[1::2] += digits[:len(digits)//2] % 2
    for start in [1, 10**10+1]:
        offsets = np.arange(start, start+2048, dtype=np.int64)
        print(f"Multipliers {start} through {offsets[-1]}, {n} starts")
        report("pi", digits, offsets, n, k)
        report("11/12", control, offsets, n, k)
    # Independent short exact check, including nonempty final carry.
    for a in range(1,21):
        ds = digits[:96]
        p = int("".join(str(d) for d in ds))
        first = str((a*p//10**72) % 10**24).zfill(24)
        expected = np.bincount([int(first[i:i+2]) for i in range(23)], minlength=100)
        if not np.array_equal(bound_starts(ds, np.array([a]),23,2)[0],expected):
            raise ArithmeticError("long multiplication mismatch")


if __name__ == "__main__":
    main()
