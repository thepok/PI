"""Finite rank certificates. Label: experiment.

Run from the PI repository root with Python 3.10+ and NumPy. The input
is a finite prefix. It makes no assertion about future digits.
"""
from hashlib import sha256
from math import isqrt
from pathlib import Path

import numpy as np


def check(ok):
    if not ok:
        raise ArithmeticError("polynomial lift audit failed")


def rank_mod(x, p):
    """Exact Gaussian elimination over F_p. Dimensions below 2**10."""
    check(2 <= p <= 2000 and all(p % j for j in range(2, isqrt(p) + 1)))
    a = x % p
    r = 0
    for c in range(a.shape[1]):
        nz = np.flatnonzero(a[r:, c])
        if nz.size == 0:
            continue
        s = r + int(nz[0])
        if s != r:
            a[[s, r]] = a[[r, s]]
        a[r, c:] *= pow(int(a[r, c]), -1, p)
        a[r, c:] %= p
        a[r + 1:, c:] -= a[r + 1:, c:c + 1] * a[r, c:]
        a[r + 1:, c:] %= p
        r += 1
        if r == a.shape[0]:
            break
    return r


def certificate(x, upper):
    # A nonzero minor modulo p is a nonzero integer minor. The upper
    # bound comes from the dimensions or the three-pair identity.
    for p in (1009, 1013, 1019):
        rank = rank_mod(x, p)
        check(rank <= upper)
        if rank == upper:
            return rank, p
    raise ArithmeticError(f"unresolved rank, expected {upper}")


def audit(a, k, control=False):
    check(2 <= k <= 128 and a.dtype == np.int64)
    check(a.size >= 6 * k - 1 and a.min() >= 0 and a.max() <= 9)
    w = np.lib.stride_tricks.sliding_window_view(a, k)[k:5*k]
    check(w.shape == (4*k, k))
    # No signed 64-bit overflow. The largest entry of a polynomial
    # Gram matrix is at most (1 + 81*128)**3 < 2**41.
    gram = 1 + w @ w.T
    ranks = [certificate(gram[:d*k, :d*k] ** d, d*k) for d in (1, 2, 3)]
    affine = np.column_stack((np.ones(4*k, dtype=np.int64), w))
    local = np.column_stack((affine, w*w, w[:, :-1]*w[:, 1:]))
    check(local.shape == (4*k, 3*k))
    if control:
        check(np.array_equal(w*w, 3*w-2))
        check(np.array_equal(w[:, :-1]*w[:, 1:], w[:, :-1]+w[:, 1:]-1))
    ranks.append(certificate(affine, k+1))
    ranks.append(certificate(local, k+1 if control else 3*k))
    print(f"{'11/12' if control else 'pi':6} {k:4}",
          " ".join(f"{r:4}@{p}" for r, p in ranks))


def run():
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    check(raw.isdigit() and len(raw) == 4_700_000)
    check(sha256(raw+b"\n").hexdigest() ==
          "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
    digits = np.frombuffer(raw[:768], dtype=np.uint8).astype(np.int64)-48
    control = np.ones_like(digits)
    control[1::2] += digits[:384] % 2
    print("sample    k    H_1       H_2       H_3       affine    local  (rank@prime)")
    for k in (16, 32, 64, 128):
        audit(digits, k)
        audit(control, k, True)


if __name__ == "__main__":
    run()
