"""Exact trace certificate for two families of shifted decimal columns.

Use NumPy. For the full run install gmpy2 >= 2.2 as well.
Run without arguments for the quick check or with --full for all scales.
"""
from math import isqrt
import numpy as np


def backend():
    try:
        from gmpy2 import mpz
        return lambda a, b: (mpz.from_bytes(a, "little") *
                             mpz.from_bytes(b, "little")).to_bytes(len(a)+len(b), "little")
    except ImportError:
        return lambda a, b: (int.from_bytes(a, "little") *
                             int.from_bytes(b, "little")).to_bytes(len(a)+len(b), "little")


multiply = backend()


def corr(a, b):
    """All full-overlap dot products of b against a, by packed multiplication."""
    m, n = len(b), len(a)
    assert 0 < m <= n
    u, v = int(np.abs(a).max())+1, int(np.abs(b).max())+1
    assert 4*n*u*v < 2**63
    c = multiply((a+u).astype("<u8").tobytes(), (b[::-1]+v).astype("<u8").tobytes())
    raw = np.frombuffer(c, dtype="<i8")[m-1:n]
    s = np.cumsum(a, dtype=np.int64)
    ans = raw - u*int((b+v).sum()) - v*s[m-1:]
    ans[1:] += v*s[:-m]
    return ans


def dot(u, v):
    return sum(a*b for a, b in zip(u.ravel().tolist(), v.ravel().tolist()))


def moments(d, k):
    w, n = k-1, 4*k
    assert 2 <= k <= 800000 and len(d) >= 6*k-1
    t = 2*d[k:6*k-1].astype(np.int64)-9
    z = np.stack((6*t[:-1], t[:-1]*t[1:]), axis=1)
    assert len(z) == n+w-1
    weight = np.arange(w, 0, -1, dtype=np.int64)[:, None]

    def H(v):
        return corr(z[:, 0], v[:, 0]) + corr(z[:, 1], v[:, 1])

    def column(j, side):
        x = z[j:j+n, side]
        return np.stack((corr(z[:, 0], x), corr(z[:, 1], x)), axis=1)

    a, b = np.zeros((w, 2), dtype=np.int64), np.zeros((w, 2), dtype=np.int64)
    a[1:] = z[n:]
    b[1:] = z[:w-1]
    T = dot(a, weight*a)-dot(b, weight*b)
    V = 2*dot(a, b)*dot(a, weight*b)
    for v, sign in ((a, 1), (b, -1)):
        V += 2*sign*dot(H(v), H(weight*v)) - dot(v, v)*dot(v, weight*v)
    for side in range(2):
        g = column(0, side)
        T += w*int(g[0, side])
        V += w*dot(g, g)+dot(g[1:], weight[1:]*g[1:])
        h = column(w-1, side)
        V -= dot(h, (weight-1)*h)

    if k <= 128:
        A = np.stack([z[j:j+w].ravel() for j in range(n)])
        G = A.T@A
        assert (T, V) == (int(np.trace(G)), dot(G, G))
    return T, V


def display(name, d, k):
    T, V = moments(d, k)
    r = (T*T+V-1)//V
    err = max(0, T-isqrt((k+1)*V))
    w = k-1
    up = lambda x, y: (x+y-1)//y
    edits = up(err, w*(108**2+2*162**2))
    e1 = up(err, 324**2*w)
    e2 = up(T-isqrt(3*up(w, 5)*V), 9477*5*w)
    omitted = max(0, min(e1, up(e2-3, 4)))
    print(name, k, T, V, r, edits, omitted, flush=True)


def control(length, run):
    z = np.zeros(length, dtype=np.int8)
    i = 3
    while 4*i*i < length:
        z[4*i*i:4*i*i+run] = 1
        i += 1
    return z


def two_digit_controls(length):
    rng = np.random.Generator(np.random.PCG64(20261227))
    yield "fair", 2+5*rng.integers(0, 2, length, dtype=np.int8)
    # Start at P. Each excursion is 7 or 722 with equal probabilities.
    steps = 1+2*rng.integers(0, 2, length, dtype=np.int8)
    starts = np.cumsum(steps)-steps
    digits = np.full(length, 2, dtype=np.int8)
    digits[starts[starts < length]] = 7
    yield "chain", digits


if __name__ == "__main__":
    from pathlib import Path
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("keep Python assertions enabled")
    if args.full:
        import gmpy2  # Avoid the slow built-in fallback at large sizes.
    raw = (Path(__file__).parent / "data" / "pi_digits_4700000.txt").read_bytes().strip()
    assert len(raw) == 4700000 and raw.isdigit()
    d = np.frombuffer(raw, dtype=np.uint8)-48
    powers = (3, 6, 8, 10, 12, 14, 16, 17, 18, 19) if args.full else (1, 3, 5, 6, 7, 8)
    controls = (6, 12, 16) if args.full else (6, 7)
    print("word k trace trace_square rank_at_least edits_at_least omitted_at_least")
    for j in powers:
        display("pi", d, 2**j)
    for r in (1, 2, 5):
        for j in controls:
            display("run"+str(r), control(6*2**j, r), 2**j)
    for name, digits in two_digit_controls(6*2**max(controls)):
        for j in controls:
            display(name, digits, 2**j)
