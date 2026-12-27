"""Exact Hamming certificates for overlapping decimal words. Python + NumPy.

Run without arguments for the tracked digits and the four controls.
"""
from math import comb, isqrt, log
from pathlib import Path
from hashlib import sha256

import numpy as np


def hamming_histogram(d, k):
    """Ordered pairs, including the diagonal. Return counts by distance."""
    n = len(d)-k+1
    assert 1 <= n <= 4700000 and 1 <= k <= 6
    x = np.zeros(n, dtype=np.int32)
    for j in range(k):
        x *= 10
        x += d[j:j+n]
    f = np.bincount(x, minlength=10**k).astype(np.int64).reshape((10,)*k)
    # A[s] counts common assignments on all s-element position sets.
    # Each sum of squares is at most n**2.
    a = [0]*(k+1)
    for mask in range(1 << k):
        off = tuple(i for i in range(k) if not (mask >> i & 1))
        g = f.sum(axis=off).ravel()
        a[k-len(off)] += int(g@g)
    h = []
    for j in range(k+1):
        h.append(a[k-j]-sum(comb(k-i, k-j)*h[i] for i in range(j)))
    assert min(h) >= 0 and sum(h) == n*n
    return h


def scale(d, k):
    """Uniform-weight energy at exactly the scale of the conjecture."""
    r = int(k/log(k))
    n = 10**r
    assert 2*n+k-1 <= len(d) and n <= 100000
    z = d[n:2*n+k-1].astype(np.int32)

    def rec(x, i, left):
        if not left:
            g = np.bincount(x).astype(np.int64, copy=False)
            return int(g@g)
        a = 10*x
        return sum(rec(a+z[j:j+n], j+1, left-1)
                   for j in range(i, k-left+1))

    return rec(np.zeros(n, dtype=np.int32), 0, r), n*comb(k, r)


def kernel(k, r, h):
    return sum((-1)**j*comb(h, j)*9**(i-j)*comb(k-h, i-j)
               for i in range(r+1) for j in range(i+1))


def fourier_counts(N, k, h, m):
    """Uniform lower bound for all words of length m from distances."""
    L = k-m+1
    error = 0
    for j in range(1, m+1):
        B = sum(a*(kernel(k, j, i)-kernel(k, j-1, i))
                for i, a in enumerate(h))
        C = 9**j * sum(comb(max(0, m-abs(i-l)), j)
                       for i in range(L) for l in range(L))
        error += isqrt(B*C)+1
    return max(0, (L*N-error + L*10**m-1)//(L*10**m))


def no37(n, rng):
    """Doubly stochastic with only transition 37 forbidden."""
    z = np.empty(n, dtype=np.int8)
    z[0] = rng.integers(10)
    prev = int(z[0])
    for i, t in enumerate(rng.integers(81, size=n-1, dtype=np.int8).tolist(), 1):
        if prev != 3 and t >= 72:
            prev = 7
        else:
            y = t//(9 if prev == 3 else 8)
            prev = y+(y >= 7)
        z[i] = prev
    assert not np.any((z[:-1] == 3) & (z[1:] == 7))
    return z


def parity(n, rng):
    """Color marker 001 with odd bit parity. In particular 002 is absent."""
    c = rng.integers(5, size=n, dtype=np.int8)
    b = rng.integers(2, size=n, dtype=np.int8)
    i = np.flatnonzero((c[:-2] == 0) & (c[1:-1] == 0) & (c[2:] == 1))
    b[i+2] = 1 ^ b[i] ^ b[i+1]
    d = 2*c+b
    assert not np.any((d[:-2] == 0) & (d[1:-1] == 0) & (d[2:] == 2))
    return d


def controls(d):
    yield "pi", d
    rng = np.random.Generator(np.random.PCG64(20261227))
    yield "iid", rng.integers(10, size=len(d), dtype=np.int8)
    yield "no37", no37(len(d), rng)
    yield "no002", parity(len(d), rng)
    z = np.zeros(len(d), dtype=np.int8)
    j = np.arange(1, 1100)
    sites = 4*j*j
    z[sites[sites < len(d)]] = 1
    yield "sparse", z


def experiment(name, d):
    k, r = 6, 3
    small = d[:49]
    sub = np.lib.stride_tricks.sliding_window_view(small, k)
    brute = np.count_nonzero(sub[:, None, :] != sub[None, :, :], axis=2)
    assert hamming_histogram(small, k) == np.bincount(
        brute.ravel(), minlength=k+1).tolist()
    h = hamming_histogram(d, k)
    N = len(d)-k+1
    num = 10**r * sum(a*comb(k-i, r) for i, a in enumerate(h))
    den = comb(k, r)*N*N
    # For L=3 disjoint pair slots at offsets 0, 2, 4.
    # Hit fraction >= (1 - sqrt(99*(num/den-1)*5/3))/100.
    err = isqrt(99*5*(num-den)//(3*comb(k, r)))
    pair_lb = max(0, (N-err+99)//100)
    print(name, "H", *h)
    print(name, "collision numerator denominator each_pair", num, den, pair_lb)
    print(name, "Fourier each_pair each_triple",
          fourier_counts(N, k, h, 2), fourier_counts(N, k, h, 3))
    for k in (6, 12, 14):
        a, b = scale(d, k)
        print(name, "k", k, "C", a, "/", b, "=", a/b)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled for the histogram checks")
    raw = (Path(__file__).parent / "data" / "pi_digits_4700000.txt").read_bytes().strip()
    assert raw.isdigit() and len(raw) == 4700000
    print("SHA256 with LF", sha256(raw+b"\n").hexdigest())
    for name, d in controls(np.frombuffer(raw, dtype=np.uint8)-48):
        experiment(name, d)
