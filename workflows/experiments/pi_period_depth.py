"""Integer enclosures of the best short-period return depth at small levels. Python 3.10+."""
from math import gcd, isqrt
from pathlib import Path
import sys


def depth(data, k, digits=19):
    n = 1 << k
    q = 1
    while 3 * q <= 2 * k:
        q *= 3
    ms = set()
    for t in range(1, isqrt(k) + 1):
        z = 10**t - 1
        ms.update(m for m in range(1, z+1) if z % m == 0 and gcd(m, 30) == 1)
    factors = sorted(q * m for m in ms)
    scale = 10**digits
    period = 3 * scale
    lo = int(data[n:n+digits])
    best = scale
    for i in range(n, 2*n):
        for a in factors:
            w = a * lo % period
            # Nearest integer congruent to 1 or 2 modulo 3.
            dist = min(abs(w-scale), abs(w-2*scale))
            if dist < best:
                best = dist
        lo = (10*lo+data[i+digits]-48) % scale
    lower = best - max(factors)
    upper = best + max(factors)
    h = 0
    while (10**(h+1))*upper < scale:
        h += 1
    if not (10**h * upper < scale <= 10**(h+1) * lower):
        raise ArithmeticError("increase enclosure precision")
    return h


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes().strip()
    if not (data.startswith(b"14159265") and data.isdigit() and len(data) >= 2**22+24):
        raise ValueError("expected at least 4194328 fractional digits")
    control = b"".join((b"12" if i.bit_count() % 2 else b"11")
                       for i in range(len(data)//2))
    for k in range(9, 22):
        print(k, depth(data, k), depth(control, k), flush=True)
