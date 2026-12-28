"""Whole-characteristic tests for decimal digit series. Python 3.10+."""
from fractions import Fraction
from math import floor, gcd


def digits(size):
    # Machin and alternating bounds. Check both endpoints at full precision.
    def atan(k, m):
        return sum(Fraction((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(m))

    m = 2*size
    lo = 16*atan(5, m) - 4*atan(239, m+1)
    hi = 16*atan(5, m+1) - 4*atan(239, m)
    q = floor(10**size*lo)
    if q != floor(10**size*hi):
        raise ArithmeticError("Increase the Machin precision")
    return [int(x) for x in str(q)[1:]]


def matrix(x, d):
    n = len(x)
    powers = [[1]+[0]*(n-1)]
    for _ in range(d):
        a = powers[-1]
        powers.append([sum(a[i]*x[r-i] for i in range(r+1)) for r in range(n)])
    columns = [[0]*i+a[:n-i] for a in powers for i in range(d+1)]
    return [list(row) for row in zip(*columns)]


def det(rows):
    # Fraction-free elimination. Sign is immaterial.
    a = [r[:] for r in rows]
    n = len(a)
    denominator = 1
    for i in range(n-1):
        p = next((k for k in range(i, n) if a[k][i]), None)
        if p is None:
            return 0
        a[p], a[i] = a[i], a[p]
        pivot = a[i][i]
        tail = a[i][i+1:]
        for row in a[i+1:]:
            t = row[i]
            row[i+1:] = [(pivot*v-t*w)//denominator
                         for v, w in zip(row[i+1:], tail)]
        denominator = pivot
    return abs(a[-1][-1])


def certify(x, d):
    a = matrix(x, d)
    size = (d+1)**2
    g = 0
    for start in range(len(x)-size+1):
        # The first d+1 rows are needed for the pure z powers.
        indices = list(range(d+1))+list(range(d+1+start, size+start))
        g = gcd(g, det([a[i] for i in indices]))
        if g == 1:
            return start+1
    return -g


def main():
    d = 9
    n = 128
    x = digits(n+1)
    rises = [int(a < b) for a, b in zip(x, x[1:])]
    print("order", n, "columns", (d+1)**2)
    for name, stream in [("pi", x[:n]), ("strict rise", rises)]:
        count = certify(stream, d)
        if count <= 0:
            raise ArithmeticError("No unit gcd found")
        print(name, "unit gcd after", count, "maximal minors")

    changes = [int(a != b) for a, b in zip(x, x[1:])]
    # If C(z) starts with 23 ones, (1-(1-z)C(z))**6 vanishes
    # to order at least 138, in every characteristic.
    if changes.index(0) != 23 or 6*changes.index(0) < n:
        raise ArithmeticError("Expected initial run of 23 changes")
    print("change indicator has a relation in every characteristic")
    # Thue-Morse t_(2m)=t_m, t_(2m+1)=1-t_m. Modulo two,
    # (1+z^2)T + (1+z)(1+z^2)T^2 + z vanishes.
    a = matrix([i.bit_count() % 2 for i in range(n)], d)
    j = d+1
    if any((row[1]+row[j]+row[j+2]+sum(row[2*j:2*j+4])) % 2 for row in a):
        raise ArithmeticError("Control should have a relation in characteristic 2")
    print("Thue-Morse relation mod 2 confirmed")


if __name__ == "__main__":
    main()
