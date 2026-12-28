"""Exact finite Salikhov denominator sieve. Python 3.10+, standard library.

Here Q=10^L, L=floor(293n/50), A=D u, D=lcm(1,...,4n), u=q_n/Phi_n.
We test the entire grid 4^n r/A, so every s|u is included by replacing
r by r u/s. A hit means distance at most 10^(-293n/50) from the CLOSED
decimal prefix interval [X/Q,(X+1)/Q]. No rounding or factoring of u.

Fix the integer part and k leading fractional digits to those of pi, then
allow every word over two decimal digits a,c without consecutive copies
of c. Empty use of a letter is allowed. All 90 ordered menus are tested.
The default n=9, k=3 takes seconds. This is a meet-in-the-middle search,
with time and memory exponential in half the tested suffix length.
This is a finite separator only. In particular no asymptotic precision at
a fixed small index is taken for granted.
"""
import argparse
from bisect import bisect_left
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, lcm, prod


def data(n):
    # Coefficient in (w-1)^(2n) (25(w-1)^4+6(w-1)^2+1)^(2n)/(2-w)^(3n+1)
    # as in 20260906-salikhov-mod5-support.md. The factor 2^(1-floor(5n/2))
    # converts (-1)^n times this coefficient to q_n.
    f = (-32, 144, -268, 256, -125, 25)
    v = [1]
    for _ in range(2*n):
        y = [0]*min(len(v)+5, 3*n+1)
        for i, x in enumerate(v):
            for j, c in enumerate(f[:len(y)-i]):
                y[i+j] += c*x
        v = y
    num = (-1)**n * sum(x*comb(6*n-k, 3*n)*2**k for k, x in enumerate(v))
    q, rem = divmod(num, 2**(6*n+5*n//2))
    assert q > 0 and not rem
    # Zeilberger and Zudilin, arXiv:1912.06345v2, Lemmas 2 and 3.
    phi = prod(p for p in range(6, 2*n+1) if p*p > 3*n
               and all(p % j for j in range(2, isqrt(p)+1))
               and 2*(n % p) >= p and 3*(n % p) < 2*p)
    assert q % phi == 0
    return lcm(*range(1, 4*n+1)), q, phi, q//phi


def pi_bounds(n):
    def atan(k, m):
        return sum(Fraction((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(m))
    m = 6*n + 8
    return (16*atan(5, m) - 4*atan(239, m+1),
            16*atan(5, m+1) - 4*atan(239, m))


def floor_delta(A, n):
    """floor(A * 10^(-293n/50)), exactly."""
    y = A**50 // 10**(293*n)
    lo, hi = 0, A+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**50 <= y:
            lo = mid
        else:
            hi = mid
    return lo


def words(r):
    """All integers with r padded binary decimal digits and no adjacent ones."""
    if r == 0:
        return [0]
    prev, cur = [0], [0, 1]
    for i in range(2, r+1):
        p = 10**(i-1)
        prev, cur = cur, cur + [p+x for x in prev]
    return cur


def hits(n, L, prefix, k, A):
    """Integer prefix includes the leading 3 followed by k fractional digits."""
    Q, M = 10**L, 4**n * 10**L
    R = floor_delta(A*Q, n)
    # Fraction 4^n r/A is close iff -R <= r M - A X <= A+R.
    # Split the variable suffix and meet in this modular interval.
    assert 0 < A+2*R < M
    width = L-k
    left, right = width//2, (width+1)//2
    B = 10**right
    low = words(right)
    high = words(left)
    assert len(high)*len(low) > 0
    for gap in range(-9, 10):
        if not gap:
            continue
        p = (A*gap) % M
        g = gcd(p, M)
        assert M//g >= B
        inv = pow(p//g, -1, M//g)
        right_res = sorted((p*x) % M for x in low)
        shifts = [(x, (p*B*x) % M) for x in high]
        for a in range(max(0, -gap), min(10, 10-gap)):
            fixed = prefix*10**width + a*((10**width-1)//9)
            base = (-A*fixed-A-R) % M
            stop = A+2*R
            for x, shift in shifts:
                start = base-shift
                if start < 0:
                    start += M
                j = bisect_left(right_res, start)
                while j < 2*len(low):
                    z = right_res[j] if j < len(low) else M+right_res[j-len(low)]
                    if z > start+stop:
                        break
                    y = (z % M)//g * inv % (M//g)
                    if not (x % 10 == 1 and y >= B//10):
                        X = fixed + gap*(B*x+y)
                        r = (A*X+A+R)//M
                        assert -R <= r*M-A*X <= A+R
                        yield a, a+gap, X, r
                    j += 1


def audit():
    """Direct full-word enumeration checks the split and the cyclic interval."""
    for n, k in [(1, 0), (1, 1), (2, 6)]:
        D, _, _, u = data(n)
        A, L = D*u, 293*n//50
        prefix = int(pi_bounds(n)[0]*10**k)
        direct = []
        Q, M = 10**L, 4**n * 10**L
        for a, c in product(range(10), repeat=2):
            if a == c:
                continue
            for digits in product((a, c), repeat=L-k):
                if any(x == y == c for x, y in zip(digits, digits[1:])):
                    continue
                X = prefix
                for x in digits:
                    X = 10*X+x
                r = (A*(2*X+1)+M)//(2*M)
                gap = max(0, A*X-r*M, r*M-A*(X+1))
                if gap**50 * 10**(293*n) <= (A*Q)**50:
                    direct.append((a, c, X, r))
        assert sorted(direct) == sorted(hits(n, L, prefix, k, A))


def two_digit_control(D, u):
    """After 3.14 one 8/4 menu actually passes, even with an irrational tail."""
    n = 9
    r = 2051390417960271026537344868871637133427
    X = 31484848848484884888888488484888848884848488484888884
    assert str(X).startswith("314") and len(str(X)) == 53
    suffix = str(X)[3:] + "8"
    assert set(suffix) == {"4", "8"} and "44" not in suffix
    assert gcd(u, r) == 1 and u > 9**n  # hence u > exp(2n)
    y = Fraction(4**n*r, D*u)
    # Every continuation following the displayed extra 8 is close enough.
    for z in [8, 9]:
        endpoint = Fraction(10*X+z, 10**53)
        assert abs(endpoint-y)**50 * 10**(293*n) <= 1
    # For instance append 4 at square positions >= 4 and 8 elsewhere.
    print(f"control prefix=3.14 loop=8 isolated=4 X={X} then 8 r={r} s=u")


def main(n, k):
    D, q, phi, u = data(n)
    A = D*u
    L = 293*n//50
    assert 0 <= k < L
    lo, hi = pi_bounds(n)
    prefix = int(lo*10**k)
    assert prefix == int(hi*10**k)
    r = round(lo*A/4**n)
    assert r == round(hi*A/4**n)
    y = Fraction(4**n*r, A)
    error = max(abs(lo-y), abs(hi-y))
    s = u//gcd(u, r)
    meets = error**50 * 10**(293*n) <= 1
    if not meets:
        assert (lo-y)*(hi-y) > 0
        assert min(abs(lo-y), abs(hi-y))**50 * 10**(293*n) > 1
    print(f"n={n} D={D} q={q} Phi={phi} u={u}")
    print(f"prefix={prefix}/10^{k} L={L} nearest_r={r} s={s} pi_pass={meets}", flush=True)
    if n == 9:
        assert meets and s > 9**n
        two_digit_control(D, u)
    total = 0
    for a, c, X, r in hits(n, L, prefix, k, A):
        s = u//gcd(u, r)
        total += 1
        if total <= 10:
            print(f"hit loop={a} isolated={c} X={X} r={r} s={s}")
    print("menu_hits", total)


if __name__ == "__main__":
    audit()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=9)
    parser.add_argument("--k", type=int, default=3)
    args = parser.parse_args()
    main(args.n, args.k)
