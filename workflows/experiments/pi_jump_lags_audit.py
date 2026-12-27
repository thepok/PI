"""Finite sample for moving squared-jump lags. Run from the repository root."""
from hashlib import sha256
from pathlib import Path

import numpy as np


K = 10
S = 10**K
R = 1024
L = 128
M = 16


def grid(values):
    out = np.zeros(len(values)-K+1, dtype=np.int64)
    for j in range(K):
        out = 10*out + values[j:j+len(out)]
    return out


def audit(name, digits):
    x = grid(digits)
    lags = np.arange(1, R+1)
    fixed = []
    all_tests = []
    m = np.arange(1, M+1, dtype=np.int64)[:, None]
    h = np.r_[np.arange(1, 10), np.arange(-9, 0)][:, None]
    eps = 9*M*(9+2*9)
    if 11*9*M*(9+2*9)*S > 2**63-1:
        raise ArithmeticError("overflow")
    for r in lags:
        delta = digits[:-r]-digits[r:]
        y = grid(delta*delta)[:L]
        z = 9*(y-h*(x[:L]+x[r:r+L]))
        u = np.abs((m[:, None, :]*z[None, :, :]+S//2) % S-S//2).max(axis=-1)
        p, q = int(u[0, 0]), int(u.min())
        for value in (p, q):
            if 11*(value-eps) < S <= 11*(value+eps):
                raise ArithmeticError(("undecided", name, r))
        if 11*p >= S:
            fixed.append(r)
        if 11*q >= S:
            all_tests.append(r)
    print(name, "fixed", len(fixed), "simultaneous", len(all_tests))
    return fixed, all_tests


def valuation(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def main():
    for a in range(1, 10):
        for b in range(1, 10):
            if min(valuation(18*a*b, p) for p in (2, 5)) > 1:
                raise ArithmeticError(("determinant", a, b))
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not (raw.isdigit() and len(raw) == 4_700_000 and sha256(raw+b"\n").hexdigest()
            == "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ArithmeticError("input")
    d = np.frombuffer(raw, dtype=np.uint8)[1_000_000:1_000_000+L+K+R].astype(np.int64)-48
    fixed, many = audit("pi", d)
    if len(many) != R:
        raise ArithmeticError("pi count")
    control = np.ones_like(d)
    control[1::2] += d[1::2] % 2
    fixed, many = audit("11 or 12", control)
    if fixed != list(range(2, R+1, 2)) or fixed != many:
        raise ArithmeticError("parity")
    support = [2**j for j in range(2, 11)]
    sparse = np.zeros_like(d)
    sparse[support] = 1
    fixed, many = audit("powers of two", sparse)
    # A spike at L still contributes .18 one step before it.
    differences = {b-a for a in support if a <= L for b in support if a < b}
    if set(fixed) != differences or fixed != many:
        raise ArithmeticError("sparse differences")


if __name__ == "__main__":
    main()
