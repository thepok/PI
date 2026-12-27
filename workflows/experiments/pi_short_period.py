"""Count primitive returns for all short decimal periods at the tracked levels."""
from math import gcd, isqrt
from pathlib import Path


def multipliers(k):
    # For 9 <= k <= 21 the largest repunit tested is 9999.
    candidates = set()
    for t in range(1, isqrt(k) + 1):
        a = 10**t - 1
        candidates.update(m for m in range(1, a + 1)
                          if a % m == 0 and gcd(m, 30) == 1)
    return sorted(candidates)


def scan(data, k):
    n = 1 << k
    q = 1
    while 3*q <= 2*k:
        q *= 3
    factors = [q*m for m in multipliers(k)]
    digits = 21
    scale = 10**digits
    low = int(data[n:n+digits])
    counts = [0]*len(factors)
    # A shift removes an integer, multiplied here by a multiple of 3.
    # Check all integers within the test radius of the enclosure.
    for i in range(n, 2*n):
        for j, a in enumerate(factors):
            lo = low*a
            hi = lo+a
            v = lo//scale
            for p in (v, v+1):
                if p % 3 == 0:
                    continue
                left, right = lo-p*scale, hi-p*scale
                if max(-left, right)*n < scale:
                    counts[j] += 1
                elif max(left, -right)*n < scale:
                    raise ArithmeticError("increase enclosure precision")
        low = (10*low+data[i+digits]-48) % scale
    return q, counts


if __name__ == "__main__":
    path = Path(__file__).with_name("data") / "pi_digits_4700000.txt"
    data = path.read_bytes().strip()
    if not (data.startswith(b"14159265") and data.isdigit() and len(data) >= 2**22+21):
        raise ValueError("expected at least 4194325 fractional digits")
    control = b"".join((b"12" if i.bit_count() % 2 else b"11")
                       for i in range(len(data)//2))
    print("k q multipliers pi control")
    for k in range(9, 22):
        q, counts = scan(data, k)
        print(k, q, multipliers(k), counts, scan(control, k)[1], flush=True)
