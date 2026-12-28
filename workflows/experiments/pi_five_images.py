"""Exact projected exceptions, error bounds and packing for 17*10**L+1."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from sys import argv

digits = list(product((-1, 0, 1), repeat=2))


def projected(h):
    """Return all possible Y given integer x=h(Y+17U)."""
    def follow(x, path, p):
        if x in path:
            k = path.index(x)
            m = 10**(len(path)-k)
            prefix = (p+m//2)//m
            yield (prefix + F(p-m*prefix, m-1)) / 10**k
            return
        for y, u in digits:
            z = 10*x - h*(y+17*u)
            if abs(z) <= 2*h:
                yield from follow(z, path+[x], 10*p+y)
    table = {}
    for x in range(-2*h, 2*h+1):
        values = set(follow(x, [], 0))
        if values:
            table[x] = values
    return table


def bound(h, table):
    """Bound distance after the first failed transition."""
    all_y = set.union(*table.values())

    def check(x, p, q, w, targets):
        if abs(h*(p+17*q)-x*w) <= 2*h:
            assert w < 10000
            return max(check(x, 10*p+y, 10*q+u, 10*w, targets)
                       for y, u in digits)
        target = min(sorted(targets), key=lambda t: abs(F(p,w)-t))
        corners = [(F(9*p+y, 9*w), F(9*q+u, 9*w))
                   for y, u in product((-1,1), repeat=2)]
        return max(h*abs(Y-target)/abs(h*(Y+17*U)-x) for Y, U in corners)

    return max(check(x, y, u, 10, table.get(x, all_y))
               for x in range(2*h+1) for y, u in digits
               if 10*x-h*(y+17*u) not in table)


def main():
    all_E, all_Y = set(), set()
    for h in range(1,10):
        table = projected(h)
        Y = set.union(*table.values())
        E = {h*y for y in Y}
        all_E.update(E)
        all_Y.update(Y)
        C = bound(h, table)
        gap = min(abs(a+b-c) for a,b,c in product(E, repeat=3) if a+b != c)
        assert 3*C < 32768*gap
        positive = sorted(x for x in E if x>0)
        size = max(1+r for r in range(len(positive)+1)
                   for t in combinations(positive,r)
                   if all(b-a in E for a,b in combinations(t,2)))
        print(h, len(E), C, gap, size, " ".join(map(str,positive)))
    print("Combined sizes", len(all_Y), len(all_E))


def local_bound():
    assert min(9*abs(17*h*(100*a+10*b+c)-1000*x)-17*h
               for h in range(1,10) for x in range(1,2*h+1)
               if (h,x) != (9,17)
               for a,b,c in product((-1,0,1), repeat=3)) == 52


DEFAULT = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
H, B = 10**24, 32768


def scan(raw, k):
    n = 2**k
    q = 3**(3+(k-13)//2)
    length = next(t for t in range(1, q//3+1)
                  if (17*pow(10,t,3*q)+1) % (3*q) == q)
    if len(raw) < 2*n+length+24:
        raise ValueError("insufficient guard digits")
    rows = {}
    for i in range(n,2*n):
        a = int(raw[i:i+24])
        u = int(raw[i+length:i+length+24])
        # P X_i = X_i + 17 X_{i+L} mod 1.
        t = B*(a+17*u)
        j = t//H
        if t+18*B > (j+1)*H:
            raise ArithmeticError(("refine bin", k, i))
        row = rows.setdefault(j%B, [])
        for v,_ in row:
            diff = abs(a-v)
            if 256*(diff+1) <= H:
                break
            if 256*(diff-1) < H:
                raise ArithmeticError(("refine separation", k, i))
        else:
            row.append((a,i-n))
            if len(row) == 5:
                return k, length, j%B, *(offset for _,offset in row)
    return k, length, None


if __name__ == "__main__":
    raw = (Path(argv[1]) if len(argv)>1 else DEFAULT).read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != CHECKSUM:
        raise ValueError("unexpected tracked digits")
    local_bound()
    main()
    print("k L bin offsets")
    for k in range(13,22):
        print(*scan(raw,k))
