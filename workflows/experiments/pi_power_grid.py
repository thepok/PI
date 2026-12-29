"""Experiment on decimal ninth powers. Python 3.10+, standard library.

Run alongside pi_grid_rigidity.py. X is pi or a sparse rational control.
Put x=X/div, P(1/10)=9x and D=(9/div)^9, so P(1/10)^9=D X^9.
At start n, D 10^n X^9 = Z_n + T_n with integer prefix Z_n.
If 3 does not divide Z_n and |T_n|<1/1000, the first three digits
agree with the grid point (Z_n mod D)/D. D is a power of three, so
the distance from that grid point to a cell boundary is >=1/(1000 D).
"""

from pi_grid_rigidity import machin

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def coefficients(d):
    # d[0] is the integer part and d[1:] are fractional digits.
    return [9*d[0]+d[1]] + [b-a for a, b in zip(d[1:], d[2:])]


def residues(d, div, f, n):
    """f[i] is [z^i] P^9. Check Frobenius and the orbit steps."""
    D = (9//div)**9
    z = 0
    for i in range(n):
        z = (10*z + f.get(i, 0)) % D
        assert z % 3 == d[i//9+1] % 3
        yield z


def small(lo, hi, scale):
    """Classify a tail known to lie in [lo,hi]/scale."""
    if -scale < 1000*lo and 1000*hi < scale:
        return True
    assert 1000*lo >= scale or 1000*hi <= -scale
    return False


def dense_power(p):
    # Integer packing with centered base B digits. Every coefficient
    # has absolute value < B/2. Reduce modulo B^len(p) at every step.
    bits = 1 + (sum(map(abs, p))**9).bit_length()
    B = 1 << bits
    mask = (1 << (bits*len(p))) - 1
    x = sum(c << (bits*i) for i, c in enumerate(p)) & mask
    v = x
    for _ in range(3):
        v = (v*v) & mask
    v = (v*x) & mask
    f = {}
    for i in range(len(p)):
        f[i] = (v+B//2) % B - B//2
        v = (v-f[i]) >> bits
    return f


def actual(n=2048):
    precision = n+48
    lo, hi = machin(10**precision)
    scale = 10**(n+24)
    den = 10**(9*precision-n-24)
    Y = lo**9 // den
    assert Y == hi**9 // den  # floor(scale * pi^9)
    for div in (1, 3):
        den_x = div * 10**48
        assert lo//den_x == hi//den_x
        d = list(map(int, str(lo//den_x)))
        assert len(d) == n+1
        f = dense_power(coefficients(d))
        D = (9//div)**9
        q, lower = scale, D*Y
        units = certified = matches = 0
        for i, z in enumerate(residues(d, div, f, n)):
            # [lower, lower+D]/q encloses T_i at every step.
            lower -= f[i]*q
            ok = small(lower, lower+D, q)
            true_word = (1000*Y//q) % 1000
            same = true_word == 1000*z//D
            if z % 3:
                units += 1
                certified += ok
                matches += same
                assert not ok or same
            q //= 10
        print("pi /", div, "starts, units, certified, unit matches",
              n, units, certified, matches)


def sparse_power(p):
    terms = [(i, c) for i, c in enumerate(p) if c]
    f = {0: 1}
    for _ in range(9):
        nxt = {}
        for i, a in f.items():
            for j, b in terms:
                nxt[i+j] = nxt.get(i+j, 0) + a*b
        f = nxt
    return f


def control(a, c, div, n=24000):
    # X has integer part 3, background digit a forever and digit c
    # at five isolated positions. For a=3,6 division by 3 produces
    # three possible long-run digits as the remainder changes.
    markers = {4, 27, 118, 16000, 35000}
    integer, rem = divmod(3, div)
    d = [integer]
    for j in range(1, max(markers)+2):
        digit, rem = divmod(10*rem + (c if j in markers else a), div)
        d.append(digit)
    assert (10*rem+a) == div*d[-1]+rem  # constant tail thereafter
    p = coefficients(d)
    assert min(p) < 0 < max(p[1:])
    f = sparse_power(p)
    D = (9//div)**9

    # Exact finite polynomial, including the digit beyond the sample.
    # Enclose T_{i-1}=(f_i+T_i)/10 by outward integer rounding.
    Q = 10**36
    lo = hi = 0
    good = set()
    signs = set()
    for i in range(max(f), -1, -1):
        if i < n and small(lo, hi, Q):
            good.add(i)
            if lo > 0:
                signs.add(1)
            if hi < 0:
                signs.add(-1)
        w = Q*f.get(i, 0)
        lo, hi = (w+lo)//10, (w+hi+9)//10
    if c < a:
        assert signs == {-1, 1}

    Z = list(residues(d, div, f, n))
    units = {i for i, z in enumerate(Z) if z % 3}
    block = range(1100, 1100+(2187 if div == 3 else 14500))
    assert all(i in good and i in units and f.get(i, 0) == 0 for i in block)
    assert len({Z[i] for i in block}) == len(block)
    if div == 3:
        assert Z[block.stop] == Z[block.start]
    words = {1000*Z[i]//D for i in block}
    assert words == set(range(1000))  # includes 000 to 099
    print("control", (a, c, div), "starts, units, certified, block, words",
          n, len(units), len(units & good), len(block), len(words))


if __name__ == "__main__":
    actual()
    for case in [(1, 9, 1), (8, 0, 1), (3, 1, 3), (6, 8, 3)]:
        control(*case)
