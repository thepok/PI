"""Integer tangent certificates for the weighted no-11 block norms."""
from itertools import product


H = 10**6


def check(r, weights, unit, numerator, denominator):
    def root(a):
        """Round (a / unit)^(1/r) up to denominator H."""
        lo, hi = 0, 2 * H
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if unit * mid**r >= a * H**r:
                hi = mid
            else:
                lo = mid
        if unit * hi**r < a * H**r:
            raise ArithmeticError('root upper bound failed')
        return hi

    m = len(weights)
    roots = [(root(a), root(sum(weights) - a)) for a in weights]
    counts = [0, 0, 0, 0]

    def cover(lo, s, depth):
        counts[0] += 1
        counts[3] = max(counts[3], depth)
        if sum(x**r for x in lo) > 4 * s**r:
            return
        t = 2*s
        c = [2*x+1 for x in lo]
        C = sum(x**r for x in c)
        D = C + t**r
        v = numerator * H**r
        for k in (0, 1):
            base = (r-1)*v*(D**(r-1) - C**(r-1) - k*t**r*D**(r-2))
            slope = r*v*((r-1)*(D**(r-2)-C**(r-2)) - k*(r-2)*t**r*D**(r-3))
            saves = []
            for x, (a, b) in zip(c, roots):
                costs = []
                for z in ((x-1)**(r-1), (x+1)**(r-1)):
                    g = slope*x*(z-x**(r-1))
                    costs.append(g - (r-1)*denominator*(a*t**(r-1)+b*z)**r)
                base += min(costs)
                saves.append(slope*x*((x-1)**(r-1)-x**(r-1))-min(costs))
            if base + k*max(saves) > 0:
                counts[k+1] += 1
                return
        if depth == 24:
            raise ArithmeticError((lo, s))
        for bits in product((0, 1), repeat=m):
            cover([2*x+bit for x,bit in zip(lo,bits)], 2*s, depth+1)

    for lo in product((0, 1), repeat=m):
        cover(lo, 1, 0)
    print(r, weights, numerator, denominator, counts)


if __name__ == "__main__":
    check(4, (3, 3, 2), 3, 289, 100)
    check(4, (3, 2), 3, 289, 150)
    check(7, (831, 500), 831, 831, 500)
    check(5, (347, 200), 347, 347, 200)
    check(5, (1, 1), 1, 21251, 10000)
