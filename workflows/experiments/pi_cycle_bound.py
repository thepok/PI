"""Integer box certificate for the five-adic sieve. Standard Python 3."""
from fractions import Fraction


def certificate(r, bound, a=Fraction(1)):
    """Prove sum (x_i^(r-1) + a*x_{i+1}^(r-1))^r <= bound*(sum x_i^r)^(r-1)."""
    q = r - 1
    num, den = a.numerator, a.denominator
    mult = bound.denominator
    count = 0

    def covers(lo, hi, depth):
        # x_0 = 1. Scale all x values by 2^(depth+1).
        scale = 2 << depth
        center = [x+y for x, y in zip(lo, hi)]
        C = scale**r + sum(x**r for x in center)
        coeff = bound.numerator * den**r * C**(r-2)
        # Minimize supporting plane minus edge contributions at the corners.
        values = [scale**q]
        costs = [coeff * (r*scale**r - q*C)]
        for x, y, z in zip(lo, hi, center):
            ends = [(2*x)**q, (2*y)**q]
            costs = [r*coeff*z*t + min(cost - mult*(den*v+num*t)**r
                                       for cost, v in zip(costs, values))
                     for t in ends]
            values = ends
        return all(cost >= mult*(den*v+num*scale**q)**r
                   for cost, v in zip(costs, values))

    def visit(lo, hi, depth):
        nonlocal count
        count += 1
        if covers(lo, hi, depth):
            return
        if depth > 64:
            raise ArithmeticError("unresolved box")
        i = max(range(4), key=lambda j: (hi[j]-lo[j])**2 * hi[j]**(r-2))
        if (hi[i]-lo[i]) % 2:
            lo, hi = [2*x for x in lo], [2*x for x in hi]
            depth += 1
        mid = (hi[i]+lo[i])//2
        left, right = list(hi), list(lo)
        left[i] = right[i] = mid
        visit(lo, left, depth)
        visit(right, hi, depth)

    visit([0]*4, [1]*4, 0)
    print("r", r, "bound", bound, "boxes", count, flush=True)


if __name__ == "__main__":
    certificate(5, Fraction("2.125002"))
