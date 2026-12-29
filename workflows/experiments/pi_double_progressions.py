"""Verify finite projected-word trims and their surviving components."""

from functools import lru_cache


def masks(w, k):
    l = len(w)
    c = {i: [[], [], [], []] for i in range(-k, l - 1 + k)}
    for s in range(-k, k + 1):
        for i in range(max(0, -s), l - 1 - max(0, s)):
            x = w[i : i + 2]
            y = w[i + s : i + s + 2]
            if x != y:
                for j in {"00", "01", "10", "11"} - {x, y}:
                    c[i - s][int(j, 2)].append(s + k)
    out = set()

    @lru_cache(None)
    def visit(t, M, v):
        if any((w & M) == w for w in out):
            return
        if t == l - 1 + k:
            out.add(M)
            return
        for y in succ.get(v, []):
            z = (v + y)[-l + 1 :]
            m = M
            for s in c[t][int(v[-1] + y, 2)]:
                if m >> s & 1:
                    break
                m |= 1 << s
            else:
                visit(t + 1, m, z)

    for v in prefixes:
        visit(-k, 0, v)
    return out


def works(w, k):
    A = masks(w, k)
    if not A:
        return False
    B = masks(w[::-1], k)
    return any(not (a & b) for a in A for b in B)


V = {"0", "1"}
for l in range(2, 15):
    V = {w + c for w in V for c in "01" if w[1:] + c in V}
    for k in [min(l - 2, 7)]:
        while True:
            prefixes = {w[0] for w in V}
            succ = {w[:i]: set() for w in V for i in range(1, l)}
            for w in V:
                for i in range(1, l):
                    succ[w[:i]].add(w[i])
            U = {
                w
                for w in V
                if any(j + w[:-1] in V for j in "01")
                and any(w[1:] + j in V for j in "01")
                and works(w, k)
            }
            if U == V:
                break
            V = U
    assert len(V) == (4, 8, 16, 32, 62, 78, 84, 70, 86, 110, 104, 90, 56)[l - 2]
    print(l, len(V), flush=True)


def typ(w):
    if all(
        y - x >= 12 for x in range(14) for y in range(x + 1, 14) if w[x] == w[y] == "1"
    ):
        return 0
    if all(
        y - x >= 12 for x in range(14) for y in range(x + 1, 14) if w[x] == w[y] == "0"
    ):
        return 1
    if any(w[k:] == w[:-k] for k in (2, 3, 4)):
        return 2
    raise AssertionError(w)


assert all(typ(x) == typ(y) for x in V for y in V if x[1:] == y[:-1])
print([sum(typ(x) == t for x in V) for t in range(3)])

assert [sum(typ(x) == t for x in V) for t in range(3)] == [18, 18, 20]
