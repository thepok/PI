"""Finite audit for a square of cubic markers. Python 3.10+."""
from math import gamma


def coefficients(n):
    cubes = []
    m = 1
    while m**3 <= n:
        cubes.append(m**3)
        m += 1
    a = [0]*(n+1)
    for x in cubes:
        for y in cubes:
            if x+y > n:
                break
            a[x+y] += 1
    return a


def nonzero(a, base, n, carry):
    count = 0
    for i in range(len(a)-1, 0, -1):
        carry, digit = divmod(a[i]+carry, base)
        if i <= n and digit:
            count += 1
        if i == n+1:
            boundary = carry
    return boundary, count


def main():
    c = gamma(4/3)**2 / (2*gamma(5/3))
    print("Predicted limit of the two ratios:", f"{c:.9f}")
    print("N        distinct_sums   ordered_pairs    base2     base10   ratio2   ratio10")
    for n in (10_000, 100_000, 1_000_000):
        stop = n+80
        a = coefficients(stop)
        if a[1729] != 4:
            raise ArithmeticError("Two unordered decompositions expected")
        counts = []
        for b in (2, 10):
            # For j>stop, a[j] <= j. In units at stop the remaining
            # positive tail is <= stop/(b-1) + b/(b-1)^2 <= stop+2.
            low = nonzero(a, b, n, 0)
            high = nonzero(a, b, n, stop+2)
            if low != high:
                raise ArithmeticError("Carry into the prefix not certified")
            counts.append(low[1])
        used = sum(t != 0 for t in a[:n+1])
        total = sum(a[:n+1])
        print(f"{n:<8} {used:>13} {total:>15} {counts[0]:>8} {counts[1]:>10}",
              *(f"{v/n**(2/3):.6f}" for v in counts))


if __name__ == "__main__":
    main()
