"""Finite decimal check of one stage of the joint powers construction."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random


N = 120_000
U = 314159265358979323846
S = 10**20
Z2, Z3 = 91, 11  # thousandths, including nine pairs at N+2


def plant(rng):
    sites = []
    for k, z in ((2, Z2), (3, Z3)):
        for i, count in enumerate(map(int, f"{z:03d}"), 1):
            for _ in range(count):
                group = [N//k + rng.randrange(-3900, 3901) for _ in range(k-1)]
                group.append(N+i-sum(group))
                sites.extend(group)
    return sorted(sites)


def near(sites, k):
    return Counter(s-N for t in combinations_with_replacement(sites, k)
                   if abs((s := sum(t))-N) < 80)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(299)
    for trial in range(1, 10001):
        sites = plant(rng)
        if min(b-a for a, b in zip(sites, sites[1:])) < 12:
            continue
        if not (near(sites, 2) == {2: 9, 3: 1}
                and near(sites, 3) == {2: 1, 3: 1}):
            continue
        counts = Counter(a+b for a, b in combinations(sites, 2))
        if max(counts.values()) == 9:
            break
    else:
        raise AssertionError("No stage found")

    # Exact terminating x, followed by direct integer powers.
    m = max(sites)
    v = U*10**(m-20) + sum(10**(m-a) for a in sites)
    expected = {2: 2*Z2*S, 3: 6*(Z2*U + Z3*S)}
    print("trial", trial, "markers", len(sites), "largest pair count", max(counts.values()))
    for r in (2, 3):
        value = v**r // 10**(r*m-N-12) % 10**12
        predicted = expected[r]*10**9 // S % 10**12
        assert value == predicted
        print(f"power {r}, digits {N+1} to {N+12}: {value:012d}")


if __name__ == "__main__":
    check()
