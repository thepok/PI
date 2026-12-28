"""Integer enclosures of the first-harmonic Gram off-diagonal."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys
import numpy as np


S = 10**8
ERR = 12
Q = 10**28
PI = 31415926535897932384626433832


def table(den):
    def row(j):
        if 2*j > den:
            j -= den
        t = 2*PI*j // den
        v, c, s = Q, Q, 0
        for ell in range(1, 41):
            v = v*t // (Q*ell)
            if ell % 2:
                s += (-1)**(ell//2)*v
            else:
                c += (-1)**(ell//2)*v
        return (S*c+Q//2)//Q, (S*s+Q//2)//Q
    return np.array([row(j) for j in range(10000)], dtype=np.int64).T


C, U = table(10**4)
D, V = table(10**8)


def phases(digits):
    a = digits.astype(np.int32)
    w = 1000*a[:-3] + 100*a[1:-2] + 10*a[2:-1] + a[3:]
    x, y = w[:-4], w[4:]
    u = (C[x]*D[y] - U[x]*V[y] + S//2)//S
    v = (U[x]*D[y] + C[x]*V[y] + S//2)//S
    return np.cumsum(u), np.cumsum(v)


def bound(x, y, n):
    t = isqrt(int(x)**2+int(y)**2)
    return max(0, (t-n*ERR)//(100*n)), (t+n*ERR)//(100*n)+1


def scan(name, digits):
    u, v = phases(digits)
    print(name, 'prefix (millionths)')
    for k in [9, 12, 15, 18, 21, 22]:
        n = 1 << k
        print(k, *bound(u[n-1], v[n-1], n))
    if name != "pi":
        return
    print('max prefix upper (millionths) from n=512')
    n = np.arange(512, len(u)+1, dtype=np.int64)
    x = u[511:]//n
    y = v[511:]//n
    print((isqrt(int(np.max(x*x+y*y)))+3+ERR)//100+1)
    u, v = np.r_[0, u], np.r_[0, v]
    print('sliding max upper (millionths), maximizing start on rounded data')
    for n in [256, 512, 768, 1024, 1536, 2048, 4096]:
        x = (u[n:]-u[:-n])//n
        y = (v[n:]-v[:-n])//n
        j = int(np.argmax(x*x+y*y))
        print(n, (isqrt(int(x[j])**2+int(y[j])**2)+3+ERR)//100+1, j)


def main():
    path = Path(sys.argv[1] if len(sys.argv)>1 else 'workflows/experiments/data/pi_digits_4700000.txt')
    raw = path.read_bytes().strip()
    assert sha256(raw+b"\n").hexdigest() == '0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93'
    digits = np.frombuffer(raw, dtype=np.uint8)-48
    scan("pi", digits)
    scan("05-parity", 5*(digits%2))
    t = np.zeros_like(digits)
    for k in range(1, 23):
        n = 1 << k
        count = (n*957962877+10**9)//(2*10**9)
        t[n+1:n+2*count:2] = 5
    scan("dyadic mix", t)


if __name__ == '__main__':
    main()
