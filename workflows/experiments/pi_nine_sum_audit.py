"""Independent finite checks for the nine-sum test. Label: experiment.

Run from the repository root with Python 3.10+ and NumPy. The first
check enumerates input prefixes instead of dividing target prefixes.
The second tests nine consecutive starts, a subset of the allowed tuples.
"""
from hashlib import sha256
from pathlib import Path
import numpy as np


def legal(length, prefix=0, prev=0):
    if length == 0:
        yield prefix, prev
    else:
        for digit in range(10-prev):
            yield from legal(length-1, 10*prefix+digit, digit)


def holes(length):
    size = 10**length
    seen = set()
    for prefix, last in legal(length):
        # In units of one target cylinder, legal tails range from
        # 0 to (10-last)/11 with gaps <= 1/10. After multiplying
        # by h < 10 an open unit interval cannot fit in a gap.
        for h in range(1, 10):
            start = prefix*h
            stop = start + (h*(10-last)+10)//11
            for cell in range(start, stop):
                seen.add(cell % size)
                seen.add((-1-cell) % size)
    return sorted(set(range(size))-seen)


def target_counts(words):
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != (
            "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ValueError("unexpected digits")
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    precision = 14
    n = len(raw)-precision+1
    x = np.zeros(n, dtype=np.int64)
    for i in range(precision):
        x *= 10
        x += digits[i:i+n]
    combined = sum(x[i:i+n-8] for i in range(9)) % 10**precision
    word, residue = np.divmod(combined, 10**(precision-5))
    # Each unseen tail is in [0,1) units. Stay strictly inside the
    # same open cylinder even for a zero lower endpoint continuation.
    certain = (residue > 0) & (residue+9 <= 10**(precision-5))
    print("Consecutive nine-start windows:", len(combined),
          "with a certified open cylinder:", int(certain.sum()))
    for label, good in [("03148", word == 3148), ("any hole", np.isin(word, words))]:
        hits = np.flatnonzero(certain & good)
        print(label, "certified hits:", len(hits), "first/last zero-based starts:",
              int(hits[0]), int(hits[-1]))


def main():
    if holes(4):
        raise ArithmeticError("unexpected four-digit hole")
    words = holes(5)
    if len(words) != 134 or words[0] != 3148:
        raise ArithmeticError("unexpected five-digit holes")
    print("No four-digit hole. Five-digit holes:", len(words),
          "first:", f"{words[0]:05d}")
    target_counts(words)


if __name__ == "__main__":
    main()
