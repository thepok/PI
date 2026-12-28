"""First certified pair at each mixed modulus. Python 3.10+."""
from hashlib import sha256
from pathlib import Path

DIGITS = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
H = 10**24


def scan(raw, k):
    n = 2**k
    q = 3**(3+(k-13)//2)
    length = next(t for t in range(1, q//3+1)
                  if (pow(10, t, 3*q)+53) % (3*q) == q)
    if len(raw) < 2*n+length+24:
        raise ValueError("insufficient guard digits")
    a = int(raw[n:n+24])
    u = int(raw[n+length:n+length+24])
    for i in range(n+1, 2*n):
        gap = a-int(raw[i:i+24])
        if 375*(abs(gap)-1) >= 2*H:
            continue
        z = (53*gap+u-int(raw[i+length:i+length+24])) % H
        err = min(z, H-z)
        if err-54 >= 27*(abs(gap)+1):
            continue
        if 375*(abs(gap)+1) > 2*H or err+54 >= 27*(abs(gap)-1):
            raise ArithmeticError(("refine guard", k, i))
        return k, length, i-n, abs(gap), err
    return k, length, None


if __name__ == "__main__":
    raw = DIGITS.read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != CHECKSUM:
        raise ValueError("unexpected tracked digits")
    print("k L offset absolute_gap_scaled projected_norm_scaled")
    for level in range(11, 22):
        print(*scan(raw, level))
