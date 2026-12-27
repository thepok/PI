"""Finite affine-span audit. Label: experiment. Run from the PI repo root.

An odd maximal minor certifies full real rank of the integer window matrix.
A smaller rank modulo two alone would not prove deficient real rank.
This tests the tracked digits, not the asymptotic theorem or its inputs.
"""

from hashlib import sha256
from pathlib import Path


K = 128
SPAN = 1024
START = 2**15
STOP = 2**20
DATA = Path("workflows/experiments/data/pi_digits_1048596.txt")
DIGEST = "77eeccb0067283e14c460b33dc230de54ef15c2e825fc2a35c984fb6984bf684"


def rank_and_wait(digits, start):
    """Reduce rows (1,d_i,...,d_{i+K-1}) modulo two using packed integers."""
    basis = [0] * (K + 1)
    rank = window = 0
    lead = 1 << K
    for digit in digits[start:start + K - 1]:
        window = 2 * window + (digit % 2)
    for count in range(1, SPAN + 1):
        window = (2 * window + digits[start + K + count - 2] % 2) % lead
        row = lead + window
        while row:
            i = row.bit_length() - 1
            if not basis[i]:
                basis[i] = row
                rank += 1
                if rank == K + 1:
                    return rank, count
                break
            row ^= basis[i]
    return rank, None


def audit(name, digits):
    ends = []
    for start in range(START, STOP - SPAN - K + 2, SPAN):
        rank, wait = rank_and_wait(digits, start)
        if rank != K + 1:
            raise ArithmeticError(f"{name}, start {start}: rank {rank} mod 2")
        ends.append(wait)
    print(f"{name}: {len(ends)} disjoint intervals, rank {K+1} in all,"
          f" first full rank after {min(ends)} to {max(ends)} starts")


if __name__ == "__main__":
    raw = DATA.read_bytes().strip()
    if not raw.isdigit() or sha256(raw + b"\n").hexdigest() != DIGEST:
        raise ValueError("unexpected decimal data")
    pi = bytes(c - 48 for c in raw)
    audit("pi", pi)

    # Repeat 0^16 1. There are only 17 rows, so real rank is also at
    # most 17. The leading 17 digit columns contain a permutation matrix.
    periodic = (bytes(16) + bytes([1])) * (1 + (SPAN + K) // 17)
    if rank_and_wait(periodic, 0) != (17, None):
        raise ArithmeticError("periodic control failed")
    print("periodic control: rank 17")

    # Deterministic concatenation of 11 and 12. It can contain only
    # pairs 11, 12, 21, yet full affine rank can still be certified.
    control = bytearray([1]) * STOP
    control[1::2] = bytes(1 + d % 2 for d in pi[:STOP // 2])
    audit("three-pair control", control)
