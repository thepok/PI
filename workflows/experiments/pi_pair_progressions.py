"""Binary projection checks for adjacent pairs in arithmetic progression."""

from itertools import product


def graph(block):
    graph = {}
    for x in product("01", repeat=12):
        a, b = x[:2]
        w = "".join(x[2:])
        if all(len({b+a, block[t:t+2], w[2*t:2*t+2]}) <= 2 for t in range(5)):
            u, v = a+w[:-1], b+w[1:]
            graph.setdefault(u, set()).add(v)
            graph.setdefault(v, set())
    return graph


def reachable(graph, start):
    seen = {start}
    pending = [start]
    while pending:
        for v in graph[pending.pop()]:
            if v not in seen:
                pending.append(v)
                seen.add(v)
    return seen


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    special = {"000010": (449, 416, 8),
               "000011": (490, 416, 4),
               "101010": (496, 448, 14)}
    blind = set()
    for block in map("".join, product("01", repeat=6)):
        edges = graph(block)
        reach = {u: reachable(edges, u) for u in edges}
        cyclic = {u: {v for v in edges[u] if u in reach[v]} for u in edges}

        if block in special:
            counts = len(edges), sum(map(len, edges.values())), sum(map(len, cyclic.values()))
            print(block, "vertices, edges, cyclic edges", counts)
            assert special[block] == counts
            assert all(len(targets) <= 1 for targets in cyclic.values())
            step = {u: next(iter(targets)) for u, targets in cyclic.items() if targets}
            assert all(step[step[step[step[u]]]] == u for u in step)

        # A vertex in a branching component can reach and return
        # from a vertex with two internal outgoing edges.
        branching = {v for u in edges if len(cyclic[u]) >= 2
                     for v in reach[u] if u in reach[v]}
        if not any(all(v[0] == v[j] for v in branching) for j in range(1, 10)):
            blind.add(block)

    print("Words without a common reflection index", len(blind))
    assert len(blind) == 18
    for _ in range(64):
        blind = {b for b in blind if any(c[1:] == b[:-1] for c in blind)
                 and any(c[:-1] == b[1:] for c in blind)}
    print("Surviving central words", sorted(blind))
    assert len(blind) == 8 and all(b[3:] == b[:3] for b in blind)


if __name__ == "__main__":
    check()
