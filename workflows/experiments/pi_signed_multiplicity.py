"""Run from the repository root with NumPy. Counts include non-diagonal zero differences."""

from pathlib import Path
from math import isqrt
import numpy as np


def signed_test(raw, k):
    assert 9 <= k <= 15
    n, q = 2**k, 1
    g = 1+isqrt(4*k-1)
    while q*g*g < n*n:
        q *= 3
    classes = [[] for _ in range(g)]
    for i in range(n, 2*n):
        assert len(raw[i:i+30]) == 30 and raw[i:i+30].isdigit()
        x = int(raw[i:i+30])
        a = x*q*g//10**30
        assert (x+1)*q*g <= (a+1)*10**30
        p, b = divmod(a, g)
        classes[b].append(p)
    labels = np.array(max(classes, key=len), dtype=np.int64)
    counts = np.zeros(q, dtype=np.int32)
    for i in range(0, len(labels), 400):
        h, c = np.unique((labels[i:i+400,None]-labels[None,:]) % q,
                         return_counts=True)
        counts[h] += c.astype(np.int32)
    counts[0] -= len(labels)
    return len(labels), int(counts.max())


pi = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes()
rng = np.random.Generator(np.random.PCG64(20261228))
control = b"".join(b"11" if i == 0 else b"12"
                   for i in rng.integers(2, size=200000, dtype=np.int8).tolist())
for k in range(9,16):
    print(k, signed_test(pi,k), signed_test(control,k))
