"""Label: experiment. Independent path checks by unit-capacity max flow.

For each nonempty lag set in [1,12], test endpoint gaps L, L+g and
L+g max(A), with L and g from the strict-comparison proof sketch.
Paths are edge-disjoint, so any digit assignment with a strict increase
from the first endpoint to the last has at least ceil(|A|/4) increasing
edges. This finite check makes no inference about arbitrary inputs.
"""
from collections import deque
from math import gcd


def check_paths(A, extra=0):
    a, M = len(A), max(A)
    g = gcd(*A)
    D = (4*M+a-1)//a
    j = (2*D*M)//g+extra
    steps = [s//g for s in A]
    # Divide all lags by g, then augment a flow in the residual graph.
    previous = [[] for _ in range(j+1)]
    used = set()
    for _ in range((a+3)//4):
        parent = [-1]*(j+1)
        parent[0] = 0
        queue = deque([0])
        while queue and parent[j] == -1:
            i = queue.popleft()
            for s in steps:
                k = i+s
                if k <= j and parent[k] == -1 and (i, k) not in used:
                    queue.append(k)
                    parent[k] = i
            for k in previous[i]:
                if parent[k] == -1:
                    queue.append(k)
                    parent[k] = i
        if parent[j] == -1:
            raise ArithmeticError((A, j))
        v = j
        while v:
            u = parent[v]
            if u < v:
                used.add((u, v))
                previous[v].append(u)
            else:
                used.remove((v, u))
                previous[u].remove(v)
            v = u


def run():
    n = 0
    for mask in range(1, 1 << 12):
        A = [i+1 for i in range(mask.bit_length()) if (mask >> i) & 1]
        for extra in [0, 1, max(A)]:
            check_paths(A, extra)
            n += 1
    print(n, "path checks passed")


if __name__ == "__main__":
    run()
