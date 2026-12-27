"""Experiment. Integer tests for twenty positive shifts. Python 3.10+ and NumPy."""
from functools import lru_cache
from math import gcd
import numpy as np
from pi_positive_shift_audit import legal, excluded


def check(ok):
    if not ok:
        raise ArithmeticError("Unexpected survivor")


@lru_cache(None)
def heads(e):
    # Bit j records the e-digit head j of the output after multiplication.
    # The index of the mask is the first digit of the divided tail.
    size = 10**e
    legal_heads = [w for w in range(size)
             if all(int(a)+int(b) <= 9 for a, b in zip(str(w), str(w)[1:]))]
    masks = {}
    for h in range(1, 10):
        for r in range(h):
            for sign in (1, -1):
                bits = [0]*10
                for w in legal_heads:
                    j = (h*w+r) % size
                    bits[9-w % 10] |= 1 << (j if sign == 1 else size-1-j)
                for d in reversed(range(9)):
                    bits[d] |= bits[d+1]
                masks[h, r, sign] = np.array(bits, dtype=object)
    return masks


def fiber_step(v, m, e, length):
    p = 10**length
    t = 10**e // m
    check(t*m == 10**e)
    need = np.array([sum(1 << (t*j+s) for j in range(m))
                     for s in range(t)], dtype=object)
    w = v % p
    available = np.zeros(len(v), dtype=object)
    for (h, r, sign), bits in heads(e).items():
        a, rem = np.divmod((w if sign == 1 else p-1-w)+r*p, h)
        ok = 11*rem < h*(10-a % 10)
        for _ in range(length-1):
            b = a//10
            ok &= (a % 10 + b % 10 <= 9)
            a = b
        available[ok] |= bits[a[ok]]
    target = need[v//p]
    return v[(available & target) == target]


def fibers(m, e, depth):
    v = np.arange(10**e // m, dtype=np.int64)
    for length in range(1, depth+1):
        children = (10*v[:, None]+np.arange(10)).ravel()
        v = np.concatenate([fiber_step(x, m, e, length) for x in
                            np.array_split(children, 1+len(children)//120000)])
        yield length, v


def cross_check(targets):
    allowed = np.ones(10**7, dtype=bool)
    allowed[targets] = False
    for m, e in [(100, 2), (40, 3), (80, 4), (250, 3), (125, 3)]:
        direct = np.flatnonzero(allowed.reshape(m, -1).all(axis=0))
        compressed = list(fibers(m, e, 7-e))[-1][1]
        check(np.array_equal(direct, compressed))
        print("Seven-digit fibers", m, len(direct))


def long_initial_run():
    # All jump profiles starting with at least four 2s or four 5s.
    # Reserve one of the twenty shifts. Test the other nineteen.
    size = 10**7
    targets = excluded(7, legal(7))
    check(len(targets) == 623196)
    cross_check(targets)
    cases = 0
    for prime in (2, 5):
        for run in range(4, 19//(prime-1)+1):
            levels, rem = divmod(19-run*(prime-1), 9)
            m = prime**run * 10**levels
            for d in (1, 3):
                factor = gcd(m, size//10)
                period = size//factor
                start = np.zeros(period, dtype=bool)
                start[(targets*(m//factor)) % period] = True
                reached = start.copy()
                for i in range(1, rem+1):
                    reached |= np.roll(start, -i*d*(period//10))
                pos = np.flatnonzero(reached)
                check(np.diff(np.r_[pos, pos[0]+period]).max()*factor <= m)
                cases += 1
    # Covers a longer initial run of 2s once all 19 slots have been
    # used. For five initial 5s only three slots are left after level 4.
    for d in (1, 2):
        m = 625
        period = size//m
        check(period % 5 == 0)
        mask = np.zeros(period, dtype=bool)
        mask[targets % period] = True
        check(np.logical_or.reduce([np.roll(mask, -i*d*(period//5))
                                    for i in range(4)]).all())
        cases += 1
    print("Long initial runs, cases", cases)


def rectangle_tests():
    for m, e, length, partial in [(40, 3, 4, 7), (80, 4, 4, 6),
                                  (250, 3, 4, 1), (125, 3, 6, 6)]:
        v = list(fibers(m, e, length))[-1][1]
        p = 10**(e+length)//m
        check(p % 1000 == 0)
        for d in (1, 3):
            a = v
            for i in range(1, partial+1):
                a = np.intersect1d(a, (v-i*d*(p//10)) % p, assume_unique=True)
            a = np.unique(np.r_[a, (a+1) % p])
            mask = np.zeros(p, dtype=bool)
            mask[a] = True

            def bases(x, y):
                return a[mask[(a+x) % p] & mask[(a+y) % p] & mask[(a+x+y) % p]]

            def compatible(x, y):
                mid = bases(x, y)
                if not len(mid):
                    return False
                first, second = bases(x, x), bases(y, y)
                if not len(first) or not len(second):
                    return False
                ok = np.zeros(p, dtype=bool)
                ok[second] = True
                for z in np.array_split(mid, 1+len(mid)*len(first)//50000):
                    for j in (-1, 0, 1):
                        if ok[(2*z[:, None]-first[None, :]+j) % p].any():
                            return True
                return False

            chains = [(d*(p//10),)]
            counts = []
            for _ in (2, 3):
                new = []
                for chain in chains:
                    for j in range(10):
                        check(chain[-1] % 10 == 0)
                        x = chain[-1]//10+j*(p//10)
                        if all(compatible(x, y) for y in chain):
                            new.append(chain+(x,))
                chains = new
                counts.append(len(chains))
            print("Rectangles", m, d, len(a), counts)
            check(not chains)


def short_run_candidates(n, length, offset, h, e):
    p = 10**length
    dist = np.full(p, 2*p, dtype=np.int32)
    dist[e] = e
    dist[-1] = min(dist[-1], int(e[0])+p)
    dist = np.minimum.accumulate(dist[::-1])[::-1]-np.arange(p, dtype=np.int32)

    def good(n, a, r=0, t=1):
        # z in [n,n+1]/(100p). Test (a*z + t*offset + h*r)/(t*h).
        u = n*a + 100*p*(offset*t+h*r)
        lo = (u-1)//(100*t*h)
        hi = (u+a)//(100*t*h)
        return dist[lo % p] <= hi-lo

    # Maximum numerator below 6*10^17 for length <= 7,
    # predecessor depth <= 4 and mixed forward powers <= 1000.
    for j in range(5):
        for i in range(j+1):
            n = n[good(n, 99+h*(10**j+10**i))]
    if not len(n):
        return n, []
    row = np.repeat(np.arange(len(n)), 10)
    code = np.tile(np.arange(10, dtype=np.int64), len(n))
    for j in range(1, 5):
        if j > 1:
            code = np.repeat(code, 10)+np.tile(np.arange(10), len(code))*10**(j-1)
            row = np.repeat(row, 10)
        keep = (code+offset) % h == 0
        row, code = row[keep], code[keep]
        for i in range(4):
            keep = good(n[row], (99+h*10**i)*10**j+h, code, 10**j)
            row, code = row[keep], code[keep]
        for i in range(1, j+1):
            keep = good(n[row], 99*10**j+h*(1+10**(j-i)),
                        code+10**(j-i)*(code % 10**i), 10**j)
            row, code = row[keep], code[keep]
        mask = np.zeros(len(n), dtype=np.int32)
        np.bitwise_or.at(mask, row, 1 << (code % 10))
        keep = np.zeros(len(n), dtype=bool)
        for gap in range(1, 10):
            if gcd(gap, 10) == h:
                keep |= (mask & (mask >> gap)) != 0
        row, code = row[keep[row]], code[keep[row]]
    if length < 7:
        return n[np.unique(row)], []
    paths = []
    for ix in np.unique(row):
        branches = code[row == ix]
        for j, a in enumerate(branches):
            for b in branches[:j]:
                if gcd(int(a-b), 100) != h:
                    continue
                ok = True
                for u in range(1, 5):
                    for v in range(1, 5):
                        t = 10**max(u, v)
                        au, bv = t//10**u, t//10**v
                        ok &= good(n[ix], 99*t+h*(au+bv),
                                   au*(a % 10**u)+bv*(b % 10**v), t)
                if ok:
                    paths.append((int(n[ix]), int(a), int(b)))
    return n[np.unique(row)], paths


def short_runs():
    levels = dict(fibers(100, 2, 7))
    final = []
    for h in (1, 2, 5):
        for offset in range(h):
            n = np.arange(10**6, dtype=np.int64)
            counts = []
            for length in range(4, 8):
                n, paths = short_run_candidates(n, length, offset, h, levels[length])
                counts.append(len(n))
                if not len(n):
                    break
                n = (10*n[:, None]+np.arange(10)).ravel()
            print("Short runs", h, offset, counts, len(paths))
            for index, a, b in paths:
                check(h == 1 and offset == 0)
                if index == 10**9-1:
                    a, b = 9999-a, 9999-b
                else:
                    check(index == 0)
                check(81 in (a, b) or 9919 in (a, b))
                final.append((index, a, b))
    check(len(final) == 20)
    v = excluded(6, legal(6))
    check(np.isin([118499, 118500, 881499, 881500], v).all())
    print("Terminal certificates", len(final))


if __name__ == "__main__":
    short_runs()
    rectangle_tests()
    long_initial_run()
