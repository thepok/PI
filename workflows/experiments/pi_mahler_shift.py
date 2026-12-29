"""Finite menu and carry checks for the fixed sparse decimal translate."""

from itertools import product, combinations

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def menus(l):
    W = list(product(range(2), repeat=l))
    for n in range(3, len(W) + 1):
        for m in combinations(W, n):
            E = {(w[:-1], w[1:]) for w in m}
            V = {v for edge in E for v in edge}
            if n <= len(V):
                continue
            for k in V:
                E |= {(x, y) for x in V for y in V if (x, k) in E and (k, y) in E}
            if len(E) == len(V) ** 2:
                yield m


M = list(menus(3))


def check(g):
    F = []
    for t in range(9):

        def f(i, j):
            return t + g * i if t + g <= 9 else t + (g - 10) * i + j

        def pair(u):
            i, j, k = u
            return 10 * f(i, j) + f(j, k)

        F.append({frozenset(map(pair, m)) for m in M})
    P = [set().union(*s) for s in F]
    for e in range(100):
        A = [s for s in P if e in s]
        assert len(A) <= 2
        if len(A) == 2:
            assert sum(v // 10 == e % 10 for v in A[0] & A[1]) <= 1
    # Retain only labels still available to the remaining phases.
    T = {frozenset(): 0}
    for t in range(9):
        future = set().union(*P[t + 1 :])
        Q = {}
        for A, d in T.items():
            for B in F[t]:
                C = A | B
                key = C & future
                Q[key] = min(Q.get(key, 100), d + len(C - future))
        T = Q
    return min(T.values())


assert [check(g) for g in range(1, 10)] == [23, 24, 26, 26, 23, 29, 29, 30, 28]
for a in (0, 1):
    M = [m for m in menus(3) if not any(w[:2] == (a, a) for w in m)]
    assert [check(g) for g in range(1, 10)] == [27, 28, 29, 30, 27, 32, 33, 34, 28]


def ok(A, B):
    for t in range(9):
        E = [0] * 4
        for x in A:
            for d in (0, 1):
                c, z = divmod(x + t + d, 10)
                if z in B:
                    E[2 * c + d] += 1
        if E[0] >= 2 or E[3] >= 2:
            continue
        if E[1] and E[2] and sum(E) >= 3:
            continue
        return False
    return True


assert not any(
    ok(A, B) for A in combinations(range(10), 3) for B in combinations(range(10), 5)
)
assert ok((0, 2, 7), (0, 1, 2, 4, 6, 8))
assert ok((0, 3, 5, 8), (0, 3, 6, 9))

print("PASS: nine phase tables and both directions of the digit tradeoff")
