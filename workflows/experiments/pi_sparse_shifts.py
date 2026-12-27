"""Integer tests for the ten- and eleven-shift sparse controls. Label — experiment."""
from collections import defaultdict


def check_initial():
    found = defaultdict(set)
    P = 10**20
    for c, w in enumerate([19,19,55,37,19,64,55,73,55], 1):
        n = c*w*10**10
        for sign, v in [(1, n), (-1, P-1-n)]:
            for h in range(1, 10):
                for r in range(h):
                    digits = str((v+r*P)//h).zfill(20)
                    if all(int(a)+int(b) <= 9 for a, b in zip(digits, digits[1:])):
                        found[c].add((sign*h, r))
    signs = {c: {h for h, _ in cases} for c, cases in found.items()}
    if signs != {1: {3, 9, -9}, 2: {6, 9, -9}, 3: {4, 5, 8, -9}, 6: {-3}}:
        raise ArithmeticError(found)
    if found[6] != {(-3, 0)} or {r for h, r in found[2] if h == 6} != {0, 3}:
        raise ArithmeticError(found)
    print("Initial survivors by coefficient", signs)


def legal(n, m):
    seen = set()
    a = 0
    while (n, a) not in seen:
        seen.add((n, a))
        d, n = divmod(10*n, m)
        if a + d > 9:
            return False
        a = d
    return True


def inside(n, m):
    return any(legal((s*n) % m + r*m, h*m)
               for s in (1, -1) for h in range(1, 10) for r in range(h))


def check_periodic():
    for q in (10, 11):
        pending = {(t, c) for t in range(1, 99) for c in range(1, 10)}
        for w in range(1, 227):
            a, b, d = map(int, f"{w:03d}")
            for j in range(b, q+1-a-d):
                pending = {(t, c) for t, c in pending
                           if inside((q+9*j)*t*10**6 + 99*c*w, 99*10**6)}
        if pending:
            raise ArithmeticError(pending)
    print("All 1764 periodic backgrounds and counts passed")


if __name__ == "__main__":
    check_initial()
    check_periodic()
