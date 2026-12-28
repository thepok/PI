"""Sparse signed pairs in consecutive decimal tiles. Python 3.10+, no dependencies."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse

DEFAULT = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
GUARD = 10**30


def parameters(k):
    n, g = 2**k, 1 + isqrt(4*k-1)
    q = p = 1
    while q*g*g < n*n:
        q *= 3
    while p*p < q:
        p *= 3
    return n, g, q, p, q//p, len(str(p))-1


def labels(data, starts, g, q):
    scale = g*q
    for i in starts:
        x = int(data[i:i+30])
        j = x*scale//GUARD
        if (x+1)*scale > (j+1)*GUARD:
            raise ArithmeticError(("refine prefix", i))
        yield divmod(j, g)


def close_pairs(row, q, radius):
    """Ordered pairs of distinct indices, including repeated labels."""
    row.sort()
    small = wrap = 0
    count = 0
    for j, a in enumerate(row):
        while row[small] < a - radius:
            small += 1
        while row[wrap] <= a - (q-radius):
            wrap += 1
        count += j-small + wrap
    return 2*count


def sweep(data, k):
    n, g, q, p, radius, d = parameters(k)
    s = n//d
    classes = [[] for _ in range(g)]
    for a,b in labels(data, range(n,n+s*d,d),g,q):
        classes[b].append(a)
    c = sum(close_pairs(row,q,radius) for row in classes)
    num, den = c*g*q, s*(s-1)*(2*radius+1)
    return k, d, s, radius, c, f"{num/den:.6f}", int(k*num <= (k+1)*den)


def busiest(data, k):
    """Exact maximum for residues of norm at most radius on the original sample."""
    n,g,q,_,radius,_ = parameters(k)
    starts = range(n,2*n)
    sizes = [0]*g
    for _,b in labels(data,starts,g,q):
        sizes[b] += 1
    best = sizes.index(max(sizes))
    row = sorted(a for a,b in labels(data,starts,g,q) if b == best)
    hist = [0]*(radius+1)
    small = wrap = 0
    for j,a in enumerate(row):
        while row[small] < a-radius:
            small += 1
        while row[wrap] <= a-(q-radius):
            wrap += 1
        for i in range(small,j):
            h = a-row[i]
            hist[h] += 1 if h else 2
        for i in range(wrap):
            hist[q-a+row[i]] += 1
    return k, best, len(row), max(hist), hist.index(max(hist)), hist[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=Path, default=DEFAULT)
    parser.add_argument("--full", action="store_true", help="extend through k=21")
    parser.add_argument("--busiest", action="store_true", help="also check small residues in the original test for pi")
    args = parser.parse_args()
    pi = args.digits.read_bytes().strip()
    if not pi.isdigit() or sha256(pi+b"\n").hexdigest() != CHECKSUM:
        raise ValueError("unexpected tracked digits")
    print("input k d starts radius pairs score pass")
    end = 21 if args.full else 18
    for label, forbidden in [("pi", b""), ("avoid9", b"9"), ("avoid99", b"99")]:
        data = (pi.replace(forbidden, forbidden[:-1]+b"8") if forbidden else pi)
        if forbidden and forbidden in data:
            raise ArithmeticError("control construction")
        for k in range(9,end+1):
            print(label, *sweep(data,k), flush=True)
    if args.busiest:
        print("k busiest size restricted_max smallest_maximizer at_zero")
        for k in range(16,end+1):
            print(*busiest(pi,k), flush=True)


if __name__ == "__main__":
    main()
