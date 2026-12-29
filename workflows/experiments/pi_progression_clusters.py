"""Check isolated reflection centers in the binary pair-progression graphs."""

from itertools import product

from pi_pair_progressions import graph, reachable


def defect(i, h):
    return int(abs(i) >= h and (abs(i)-h) % 3 == 0)


def classify():
    kind = {}
    for block in map("".join, product("01", repeat=6)):
        edges = graph(block)
        reach = {u: reachable(edges, u) for u in edges}
        branching = {v for u in edges if sum(u in reach[w] for w in edges[u]) > 1
                     for v in reach[u] if u in reach[v]}
        indices = {i for i in range(1, 10) if all(y[0] == y[i] for y in branching)}
        assert not branching or indices in (set(), {2}, {4}, {6}, {8})
        kind[block] = "fixed" if not branching else next(iter(indices), "blind")
        if block in ("010100", "100010"):
            forbidden = (("11", "101", "0000") if block == "010100"
                         else ("11", "000", "101010101"))
            assert all(w not in y[1:] for w in forbidden for y in branching)
            assert kind[block] == 4
    return kind


def extensions(kind, radius):
    # The seed starts at -1. Extend with blind words or a mark at zero.
    words = {b for b in kind if kind[b] in (2, "blind")}
    for i in range(1, radius+1):
        words = {x+w for w in words for x in "01" if kind[x+w[:5]] in ("blind", 2+2*i)}
        words = {w+y for w in words for y in "01" if kind[w[-5:]+y] == "blind"}
    return {w for w in words if any(kind[w[radius-i:radius-i+6]] != "blind"
                                     for i in range(4))}


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    kind = classify()
    words = extensions(kind, 200)
    expected = {"".join(str(defect(i, h) ^ s) for i in range(-100, 101))
                for h in (1, 2) for s in (0, 1)}
    assert {w[101:302] for w in words} == expected
    print("Six-bit words:", len(kind), "blind:", list(kind.values()).count("blind"))
    print("Admissible extensions:", len(words), "central patterns:", len(expected))


if __name__ == "__main__":
    check()
