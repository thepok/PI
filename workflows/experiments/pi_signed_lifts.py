"""Signed lift tests at four separated positions. Python with NumPy."""
from math import isqrt
from pathlib import Path
import sys
import numpy as np


def fixed_points(d, places):
    a = np.zeros(len(d)-places+1, dtype=np.int64)
    for j in range(places):
        a *= 10
        a += d[j:j+len(a)]
    return a


def witness(z, k, places, power):
    N = 1 << k
    H = isqrt(k)
    q = 1
    while 3*q <= 2*k:
        q *= 3
    scale = 10**places
    eps = 10**(places-power*H)
    assert 20*q*scale < 2**63 and len(z) >= 2*N
    # Each active band has length 3N/16 and consecutive bands
    # leave a margin of N/16 between them.
    def band(i):
        return np.arange(N+i*N//4+N//32, N+i*N//4+7*N//32)

    idx = band(0)
    u = q*z[idx] % scale
    valid = (u >= 8*scale//100) & (u+q <= 12*scale//100)
    rows = idx[valid, None]
    for j, slope in enumerate((2, 3, 7), 1):
        if not len(rows):
            return None
        # Only the finite sweep k=9,...,23 is implemented here.
        assert 9 <= k <= 23
        a = 2**(j-1)
        modulus = q*scale
        values = (slope*q*z[rows[:, 0]] + a*scale) % modulus
        others = band(j)
        w = q*z[others]
        order = np.argsort(w)
        w = w[order]
        # Find a certified neighbor on the circle. Tail uncertainty
        # is at most (slope+1)*q in the scaled equation.
        pos = np.searchsorted(w, values)
        right, left = pos % len(w), (pos-1) % len(w)
        use = np.where((w[right]-values) % modulus <=
                       (values-w[left]) % modulus, right, left)
        delta = (w[use]-values+modulus//2) % modulus-modulus//2
        ok = np.abs(delta)+(slope+1)*q < eps
        rows = np.column_stack((rows[ok], others[order[use[ok]]]))
    return tuple(map(int, rows[0])) if len(rows) else None


def experiment(name, d):
    places = 15
    z = fixed_points(d, places)
    for k in (range(22, 24) if len(d) >= 2**24+30 else range(9, 22)):
        ans = witness(z, k, places, 1)
        if ans is not None:
            # Independently check this selection with longer integer prefixes.
            q = 27 if k >= 14 else 9
            N = 1 << k
            assert all(N*(33+8*i)//32 <= n < N*(39+8*i)//32
                       for i, n in enumerate(ans))
            scale = 10**30
            v = [q*int("".join(map(str, d[n:n+30]))) for n in ans]
            assert 8*scale//100 <= v[0] % scale <= 12*scale//100 - q
            for j, slope in enumerate((2, 3, 7), 1):
                rem = (v[j]-slope*v[0]-2**(j-1)*scale) % (q*scale)
                assert min(rem,q*scale-rem)+(slope+1)*q < 10**(30-isqrt(k))
        print(name, k, ans if ans is not None else "no certificate")


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes().strip()
    assert raw.isdigit() and len(raw) >= 2**22+30
    d = np.frombuffer(raw, dtype=np.uint8)-48
    experiment("pi", d)
    # Independent isolated digits. Adjacent pairs are 11, 12, 21.
    rng = np.random.Generator(np.random.PCG64(20261227))
    control = np.ones(len(d), dtype=np.int8)
    control[1::2] += rng.integers(2, size=len(d)//2, dtype=np.int8)
    experiment("isolated", control)
