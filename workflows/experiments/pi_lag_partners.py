"""Common mixed-word witnesses on two remote lag progressions."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import numpy as np


def scan(digits, k):
    n = 2**k
    j = 8*k
    lag = (9*n+6, 18*n+8)
    codes = 10*digits[:-1]+digits[1:]
    assert len(codes) >= 8*n+lag[-1]+9*j+8
    size = 7*n
    a = digits[n:8*n]
    c = digits[n+1:8*n+1]
    best = (-1, 0, 0, 0, 0)
    for gap in range(1, size):
        x, y = a[:-gap], a[gap:]
        tail = c[:-gap]
        eligible = (x != y) & (tail == c[gap:])
        idx = np.flatnonzero(eligible)
        if not len(idx):
            continue
        # Nine columns of ordinary cumulative sums, one per residue.
        z = size-gap
        length = ((z+8)//9+j)*9
        counts = []
        for b in lag:
            row = codes[n+b:n+b+length+gap]
            eq = (row[:-gap] == row[gap:]).reshape(-1,9)
            pref = np.zeros((len(eq)+1,9), dtype=np.int32)
            np.cumsum(eq, axis=0, out=pref[1:])
            counts.append((pref[j:]-pref[:-j]).ravel()[idx])
        joint = np.minimum(*counts)
        t = int(joint.argmax())
        if int(joint[t]) > best[0]:
            i = int(idx[t])+n
            best = (int(joint[t]), i, i+gap, int(counts[0][t]), int(counts[1][t]))
    return best if best[0] >= 0 else (0, None, None, 0, 0)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-level", type=int, choices=range(7, 15), default=11)
    args = parser.parse_args()
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt")
    data = raw.read_bytes().strip()
    checksum = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
    if not data.isdigit() or sha256(data+b"\n").hexdigest() != checksum:
        raise ValueError("unexpected tracked digits")
    digits = np.frombuffer(data, dtype=np.uint8)-48
    control = digits % 2
    control[::2] = 0
    for k in range(7, args.max_level+1):
        print(k, 8*k, scan(digits, k), scan(control, k), flush=True)
