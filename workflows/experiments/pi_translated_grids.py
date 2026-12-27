"""Count distinct lifts in all translated grids. Python 3.10+ and NumPy."""
import argparse
from hashlib import sha256
from itertools import count
from pathlib import Path

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view

DIGITS = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
P = 10**9
D = P**2


def read_digits(path):
    data = path.read_bytes().strip()
    expected = {
        4_700_000: CHECKSUM,
        16_777_316: "88883b93aa8f21487bdb3877c4359a5f848fb8ed31385808e4bf41b3f4ca3510",
    }
    if not data.isdigit() or sha256(data + b"\n").hexdigest() != expected.get(len(data)):
        raise ValueError("unexpected tracked pi digits")
    return data


def control(r, length):
    """Permute every list of n-block words by j -> j + 30 j^2."""
    B = 9*10**(r-1)
    out = bytearray()
    for n in count(1):
        m = B**n
        for j in range(m):
            a = (j*(1+30*j)) % m
            w = bytearray()
            for _ in range(n):
                a, b = divmod(a, B)
                w[:0] = str(b).zfill(r).encode("ascii")
            out.extend(w)
            if len(out) >= length:
                if b"9"*r in out:
                    raise ArithmeticError("illegal control")
                return bytes(out[:length])


def windows(a, w):
    weights = 10**np.arange(w-1, -1, -1, dtype=np.int64)
    return sliding_window_view(a, w) @ weights


def event_order(data, q, G, u):
    N = q*G
    if not (G == 10**u and q <= 6561 and G <= 1000 and
            len(data) >= 2*N+u+36):
        raise ValueError("input outside certified range")
    a = np.frombuffer(data[N:2*N+u+36], dtype=np.uint8)-48
    whole = windows(a, u)[:N]
    hi = windows(a[u:], 9)[:N]
    lo = windows(a[u+9:], 9)[:N]
    # Split in 9-digit pieces to avoid the overflowing product q*D.
    low = q*windows(a[u+27:], 9)[:N]
    high = q*windows(a[u+18:], 9)[:N] + low//P
    g = (high % P)*P + low % P
    pl = q*lo + high//P
    ph = q*hi + pl//P
    j = q*whole+ph//P
    f = (ph % P)*P + pl % P
    for i in (0, 1, N//2, N-1):
        pair = divmod(q*int(data[N+i:N+i+u+36]), D**2)
        if pair != (int(j[i]), D*int(f[i])+int(g[i])):
            raise ArithmeticError("incorrect event")
    # N x_i in [j+(D*f+g)/D**2, j+(D*f+g+q)/D**2).
    order = np.lexsort((g, f))
    df, dg = np.diff(f[order]), np.diff(g[order])
    if (f[order[-1]] == D-1 and g[order[-1]] > D-q
            or np.any((df == 0) & (dg < q))
            or np.any((df == 1) & (dg < q-D))):
        raise ArithmeticError("increase guard precision")
    return j, j[order]


def scan(data, k):
    q, u = 3**k, (k+2)//3
    G = 10**u
    N = q*G
    cells, events = event_order(data, q, G, u)
    counts = np.bincount(cells, minlength=N).tolist()
    s = np.count_nonzero(np.reshape(counts, (q, G)), axis=0).tolist()
    hist = np.bincount(s, minlength=q+1).tolist()
    start = low = high = peak = max(s)
    for j in events.tolist():
        counts[j] -= 1
        if not counts[j]:
            b = j % G
            hist[s[b]] -= 1
            s[b] -= 1
            hist[s[b]] += 1
            if not hist[peak]:
                peak -= 1
        j -= 1
        if not counts[j]:
            b = j % G
            hist[s[b]] -= 1
            s[b] += 1
            hist[s[b]] += 1
            if s[b] > peak:
                peak = s[b]
        counts[j] += 1
        if peak < low:
            low = peak
        if peak > high:
            high = peak
    if peak != start or counts != np.bincount((cells-1) % N, minlength=N).tolist():
        raise ArithmeticError("incorrect sweep")
    margin = 8*low-5*q
    passes = k >= 4 and margin >= 0 and 3*margin**2 >= 64*q*u
    return k, N, q, G, start, low, high, margin, (int(passes) if k >= 4 else "-")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include level 7")
    parser.add_argument("--digits", type=Path, default=DIGITS)
    parser.add_argument("--extended", action="store_true", help="only level 8 with extended digits")
    args = parser.parse_args()
    pi = read_digits(args.digits)
    end = 8 if args.extended else (7 if args.full else 6)
    u = (end+2)//3
    length = 2*3**end*10**u + u+36
    if len(pi) < length:
        parser.error("generate extended digits first and pass --digits PATH")
    print("input k N q G unshifted minmax maxmax 8minmax-5q stronger")
    for r, label in enumerate(("pi", "avoid9", "avoid99")):
        data = control(r, length) if r else pi
        for k in range(8 if args.extended else 3, end+1):
            print(label, *scan(data, k), flush=True)


if __name__ == "__main__":
    main()
