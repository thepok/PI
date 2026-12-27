"""Integer certificate for the decimal Fourier mask missing one digit.

Write m_d(t) = |sum_{0<=a<=9, a!=d} exp(2 pi i a t)| / 9 and
    (L_d f)(x) = sum_{j=0}^9 m_d((x+j)/10) f((x+j)/10).
For each d we exhibit a strictly positive step function f on [0,1)
for which L_d f <= (9/4) f. Thus ||L_d^n 1||_infinity <= C (9/4)^n
for every n. Reflection d -> 9-d leaves m_d unchanged.

The calculation uses only integers and rational arithmetic. It checks a
finite inequality, not the slicing argument or any statement about pi's
decimal digits. Run with Python 3.10+ and no third-party packages.
"""

from fractions import Fraction
from math import factorial, isqrt


N = 2000                     # number of equal cells for f
M = 10 * N                   # number of subcells for the mask
SCALE = 10**8
PI_NUM, PI_DEN = 3141592653589, 10**12


def check(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def atan_sum(q, count):
    return sum(Fraction((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(count))


def cosine_upper_table():
    """Entry j bounds SCALE^2 cos(pi j/M) from above, 0 <= j <= M."""
    # Machin's identity and alternating series. Cosine decreases on [0,pi].
    lower = 16*atan_sum(5, 12) - 4*atan_sum(239, 5)
    upper = 16*atan_sum(5, 13) - 4*atan_sum(239, 4)
    check(Fraction(PI_NUM, PI_DEN) <= lower and upper < Fraction(22, 7))
    # The degree-20 cosine polynomial is an upper bound on this interval:
    # the remaining alternating terms start negative and decrease in size.
    b = M*PI_DEN
    den = factorial(20)*b**20
    coeff = [(-1)**i * (factorial(20)//factorial(2*i)) * b**(20-2*i)
             for i in range(10, -1, -1)]
    result = []
    for j in range(M+1):
        x2 = (j*PI_NUM)**2
        value = 0
        for t in coeff:
            value = value*x2 + t
        result.append(-((-value*SCALE**2)//den))
    return result


def upper_mask(d, cos_table):
    """Bound SCALE*m_d on each closed interval [r/M,(r+1)/M]."""
    # Rephase by -4.5 before applying the triangle inequality. The sum of
    # |a-4.5| over all ten digits is 25. At distance <= 1/(2M) from the
    # centre the change in normalized modulus is <= 25*pi/(9M) < 9/M.
    error = (9*SCALE + M-1)//M
    multiplicity = [sum(a != d and a+h != d for a in range(10-h))
                    for h in range(1, 10)]
    bounds = []
    for r in range(M):
        # Expand the squared magnitude at the centre into cosines.
        square = 9*SCALE**2
        for h, count in enumerate(multiplicity, 1):
            j = (h*(2*r+1)) % (2*M)
            square += 2*count*cos_table[min(j, 2*M-j)]
        check(square >= 0)
        bounds.append((isqrt(square)+9)//9 + error)
    return bounds


def transfer(mask, f):
    # x in cell i maps under branch j into subcell r=i+jN and cell r//10.
    return [sum(mask[r]*f[r//10] for r in range(i, M, N)) for i in range(N)]


def certify():
    cos_table = cosine_upper_table()
    for d in range(5):
        mask = upper_mask(d, cos_table)
        # Build a witness by power iteration. Only the last test is needed.
        f = [SCALE]*N
        for _ in range(12):
            f = [1 + (4*t)//(9*SCALE) for t in transfer(mask, f)]
        g = transfer(mask, f)
        slack = min(9*SCALE*v - 4*u for u, v in zip(g, f))
        check(min(f) > 0 and slack > 0)
        print(f"omitted {d} or {9-d}: min witness {min(f)}, min slack {slack}")
    check(9**1000 < 4**1000 * 10**353)
    print("All ten masks certified with 9/4 < 10^(353/1000).")


if __name__ == "__main__":
    certify()
