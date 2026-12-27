"""Integer tests for the twelve-shift classification. Label — experiment."""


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


def possible(lo, hi, q):
    # A branch of D may intersect the closed interval [lo, hi]/q.
    a = 0
    for _ in range(40):
        b, lo = divmod(10*lo, q)
        c, hi = divmod(10*hi, q)
        if a+b > 9:
            return False
        if b != c:
            return True
        a = b
    return True


def excluded(j, s, n, i):
    # w = j/10^6, delta in [i,i+1]/1000.
    m = 1000*10**n
    q = 10**6*m
    a = j*(m+s*i)
    b = a+s*j
    lo, hi = min(a, b), max(a, b)
    for x, y in ((lo, hi), (q-hi, q-lo)):
        for h in range(1, 10):
            for r in range(h):
                if possible(r*q+x, r*q+y, h*q):
                    return False
    return True


def residual():
    choices = (6411, 1191, 471, 20028, 1056, 228, 37011, 255, 9111, 1119)
    for j in choices:
        check(0 < j < 10**6 and sum(map(int, str(j))) == 12)
    cases = 0
    for n in range(6, 14):
        for s in (-1, 1):
            for i in range(100, 1000):
                check(any(excluded(j, s, n, i) for j in choices))
                cases += 1
    print("Residual intervals checked", cases)


def prefix():
    alive = set()
    for sign, v in ((1, 19*10**13), (-1, 10**20-1-19*10**13)):
        for h in range(1, 10):
            for r in range(h):
                state = 0, r
                for d in map(int, str(v).zfill(20)):
                    state = step(state, h, d)
                    if state is None:
                        break
                else:
                    alive.add(sign*h)
    check(alive == {3, 9, -9})
    print("Surviving signed multipliers", sorted(alive))


if __name__ == "__main__":
    stable()
    residual()
    prefix()
