"""Check the mixed word differences experiment with exact integers. Python 3.10+."""
from hashlib import sha256
from pathlib import Path

DIGITS = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"


def scan(raw, k):
    n = 2**k
    m = 0
    while 100 * 5**(m+1) <= n:
        m += 1
    q = 3**(3+(k-13)//2)
    lag = next(j for j in range(1, q//3+1)
               if (17*pow(10, j, 3*q)+1) % (3*q) == q)
    if len(raw) < 2*n+lag+m:
        raise ValueError("insufficient digits")
    scale = 10**m
    modulus = 10*scale
    power = 5**m

    def labels(i):
        s = int(raw[i:i+m+1])
        t = int(raw[i+lag:i+lag+m+1])
        return (53*s+t, s+17*t)

    anchor = labels(n)
    for j in range(n+1, 2*n):
        for name, value, base in zip("AB", labels(j), anchor):
            diff = value-base
            if diff % power or (diff//power) % 5 == 0:
                continue
            centered = (diff+modulus//2) % modulus-modulus//2
            if 2*abs(centered) < scale:
                return k, m, lag, j-n, name, centered
    return k, m, lag, None


if __name__ == "__main__":
    raw = DIGITS.read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != CHECKSUM:
        raise ValueError("unexpected tracked digits")
    print("k m L offset label centered_difference")
    for level in range(13, 22):
        print(*scan(raw, level))
