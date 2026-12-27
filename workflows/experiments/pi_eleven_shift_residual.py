"""Eleven shifts, residual interval test. Label — experiment. Python 3.10+."""
from functools import lru_cache


def check(ok):
    if not ok:
        raise ArithmeticError("Unexpected survivor")


def step(state, h, d):
    a, r = state
    b, t = divmod(10*r+d, h)
    return (b, t) if a+b <= 9 else None


def stable():
    for h in range(1, 10):
        for d in (0, 9):
            for a in range(10):
                for r in range(h):
                    state = a, r
                    for _ in range(7):
                        if state is None:
                            break
                        state = step(state, h, d)
                    check(state is None or step(state, h, d) == state)


def possible(a, lo, hi, q):
    # Previous digit a, remaining quotient tail in [lo, hi]/q.
    for _ in range(40):
        b, lo = divmod(10*lo, q)
        c, hi = divmod(10*hi, q)
        if a+b > 9:
            return False
        if b != c:
            return True
        a = b
    return True


@lru_cache(None)
def branches(k, n, prefix):
    # After k prefix digits and n-k zeros, or their complements.
    states = []
    word = str(prefix).zfill(k) + "0"*(n-k)
    for sign in (1, -1):
        for h in range(1, 10):
            for r in range(h):
                state = 0, r
                for d in map(int, word):
                    state = step(state, h, d if sign == 1 else 9-d)
                    if state is None:
                        break
                else:
                    a, rem = state
                    states.append((sign, h, a, rem))
    return states


def words(k, total):
    if k == 0:
        if total == 0:
            yield 0
        return
    for d in range(min(total, 9)+1):
        for j in words(k-1, total-d):
            yield 10*j+d


def tests(c, b, k, n):
    # d=0 uses only (c+z)/10^l. Otherwise one copy uses (b+z)/10^l
    # for d=10^(k-l). When b=0 allow relative error 2*10^-7 in it.
    p = 10**k
    for total in ((11,) if b is None else (11, 10)):
        for j in words(k, total):
            w = str(j).zfill(k)
            if not any(int(a)+int(t) >= 10 for a, t in zip(w, w[1:])):
                continue
            for d in ([0] if total == 11 else [10**i for i in range(k)]):
                prefix = (c*j+(b or 0)*d) % p
                L = (j+d)*10**7
                E = 2*d if b == 0 else 0
                if L-E > 0 and L+E < p*10**7:
                    yield branches(k, n, prefix), L-E, L+E


def excludes(test, i, m, p):
    states, low, high = test
    q = p*10**7*m
    lower, upper = low*i, high*(i+1)
    for sign, h, a, rem in states:
        l, u = (lower, upper) if sign == 1 else (q-upper, q-lower)
        if possible(a, rem*q+l, rem*q+u, h*q):
            return False
    return True


def residual(c, b=None):
    k = 5 if b is None else 6
    p = 10**k
    depths = []
    for n in range(k, k+8):
        choices = sorted(tests(c,b,k,n), key=lambda t: len(t[0]))
        m, cells = 10, list(range(1,10))
        for depth in range(1, 8):
            cells = [i for i in cells if not any(excludes(t,i,m,p) for t in choices)]
            if not cells:
                depths.append(depth)
                break
            m *= 10
            cells = [10*i+d for i in cells for d in range(10)]
        else:
            raise ArithmeticError((c,b,n,len(cells),cells[:10]))
    print(c, b, max(depths))


if __name__ == "__main__":
    stable()
    for c in (1,2,-2,-3,-6):
        residual(c)
    for c in (3,6):
        for b in [0]+[c*10**j for j in range(1,6)]:
            residual(c,b)
    for b in (66000,660000):
        residual(6,b)
