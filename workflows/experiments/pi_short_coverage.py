"""Exact finite multiplier word test for pi and two positive-entropy controls.

Run from the repository root with Python 3.10+ and NumPy. Use --full for k=6.
"""
import argparse
from hashlib import sha256
from itertools import count, product
from math import isqrt
from pathlib import Path

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view

DIGITS = Path(__file__).parent / "data" / "pi_digits_4700000.txt"
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
GUARD = 16


def read_digits(path):
    data = path.read_bytes().strip()
    if not data.isdigit() or sha256(data + b"\n").hexdigest() != CHECKSUM:
        raise ValueError("unexpected tracked pi digits")
    return data


def allowed_words(forbidden):
    for length in count(1):
        for letters in product(b"0123456789", repeat=length):
            word = bytes(letters)
            if forbidden not in word:
                yield word


def control(pi, r, length):
    """Delete each 9 that would close a run of r nines. Insert sparse words."""
    if r == 1:
        filtered = pi.replace(b"9", b"")
    elif r == 2:
        filtered = bytes(d for i, d in enumerate(pi)
                         if d != 57 or not i or pi[i-1] != 57)
    else:
        raise ValueError("expected r=1 or r=2")
    out = bytearray()
    consumed = 0
    for j, word in enumerate(allowed_words(b"9"*r)):
        stop = consumed + min(1 << j, length - len(out))
        if stop > len(filtered):
            raise ValueError("need a longer input")
        out.extend(filtered[consumed:stop])
        out.extend(b"0" + word + b"0")
        consumed = stop
        if len(out) >= length:
            break
    if b"9"*r in out:
        raise ArithmeticError("control does not avoid the prescribed word")
    return bytes(out[:length])


def windows(arr, width):
    weights = 10 ** np.arange(width-1, -1, -1, dtype=np.int64)
    return sliding_window_view(arr, width) @ weights


def sample(data, k):
    L = isqrt(k)
    K, M, G = 10**k, 10**L, 10**GUARD
    if not (3 <= k <= 6 and M*G < 2**63 and len(data) >= 2*K+k+GUARD):
        raise ValueError("parameters outside the certified arithmetic range")
    arr = np.frombuffer(data[K:2*K+k+GUARD], dtype=np.uint8)-48
    first = windows(arr, k)[:K]
    guard = windows(arr[k:], GUARD)[:K]
    A = np.unique(M*first + guard//(G//M)).size
    all_counts, selected = [], []
    for m in range(1, M+1):
        # The true guard tail is in [B/G,(B+1)/G), even for terminating input.
        prod = m*guard
        carry = prod//G
        if not np.array_equal(carry, (prod + (m-1))//G):
            raise ArithmeticError(("refine guard digits", k, m))
        words = (m*first+carry) % K
        for offset in (0, 1, K//2, K-1):
            start = K+offset
            p = int(data[start:start+k+GUARD])
            if int(words[offset]) != (m*p//G) % K:
                raise ArithmeticError("independent window check failed")
        occupied = int(np.count_nonzero(np.bincount(words)))
        if not 1 <= occupied <= min(2*A, K):
            raise ArithmeticError("prefix bound failed")
        all_counts.append(occupied)
        if m > 1 and m % 10:
            selected.append(occupied)
    surplus = 8*sum(selected) - 5*K*len(selected)
    return (k, L, A, sum(all_counts), len(selected), sum(selected),
            min(selected), max(selected), surplus)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also check k=6")
    parser.add_argument("--digits", type=Path, default=DIGITS)
    args = parser.parse_args()
    pi = read_digits(args.digits)
    end = 6 if args.full else 5
    length = 2*10**end + end + GUARD
    print("input k L A sum_all selected sum_selected minimum maximum surplus")
    for r, label in enumerate(("pi", "avoid9", "avoid99")):
        data = control(pi[:2*length], r, length) if r else pi
        for k in range(3, end+1):
            print(label, *sample(data, k), flush=True)


if __name__ == "__main__":
    main()
