"""Finite certificate for a family of 45 binary choices of decimal shifts.

Run from the PI root. Arithmetic uses the stored fractional digits only.
"""
from hashlib import sha256
from pathlib import Path


def main():
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != (
            "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ValueError("Unexpected digits")
    n, k = 2_000_000, 5
    scale = 10**14
    m = 10**k-1
    # Greedy matching, reset independently for each bin. Keep the
    # anchors disjoint even before an option is selected.
    bins = {}
    for i in range(n+k, 2*n):
        t = int(raw[i:i+14])
        a = m*t//scale
        if not (a*scale < m*t and m*(t+1) <= (a+1)*scale):
            continue
        pending, pairs, last = bins.setdefault(a, [[], [], n])
        if i-last < k:
            continue
        bins[a][2] = i
        for j in pending:
            if (raw[i-1]-raw[j-1]) % 10 in (1, 3, 7, 9):
                pending.remove(j)
                pairs.append((j, i))
                break
        else:
            pending.append(i)
        if len(pairs) == 9:
            break
    else:
        raise ArithmeticError("No matching bin")

    anchors = sorted(p for pair in pairs for p in pair)
    assert anchors[0] >= n+k and anchors[-1] < 2*n
    assert min(y-x for x, y in zip(anchors, anchors[1:])) >= k
    for i in anchors:
        t = int(raw[i:i+14])
        assert a*scale < m*t and m*(t+1) <= (a+1)*scale
    print("bin", a, "anchor pairs", pairs)

    # Reachable integer residues after multiplying by 10**k.
    reachable = {a}
    for level in range(1, k+1):
        for i, j in pairs:
            values = [10**(k-level)*int(raw[t-level:t]) for t in (i, j)]
            reachable = {(x+y) % (m+1) for x in reachable for y in values}
        assert len(reachable) == 10**level
        print("level", level, "distinct residues", len(reachable))
    assert reachable == set(range(10**k))


if __name__ == "__main__":
    main()
