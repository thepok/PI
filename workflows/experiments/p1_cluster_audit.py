"""Finite audit of the one-forbidden-word Fourier argument. Label: experiment.

Run with Python 3.10+ and the standard library. Compare *coefficients* of
the signed cluster expansion with direct word avoidance before taking any
Fourier transform. Exercise incoming/terminal constraints and prescribed
digits, including empty free runs. Check decimal majorants over rationals.
These tests do not verify the infinite slicing or dimension argument.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial


def check(condition):
    if not condition:
        raise ArithmeticError("cluster audit failed")


def words(alphabet, n):
    return map("".join, product(alphabet, repeat=n))


def majorants():
    # log 10 < 2.31 by a positive partial sum of exp(2.31).
    L = Q(231, 100)
    check(sum(L**j / factorial(j) for j in range(12)) > 10)
    z = Q(5, 14)
    D = 1 + 3*z/(1-z) + L*z/(1-z)**2
    C2 = z**2/(1-z)
    C3plus = z**3/(1-z/(1-z))
    check(D < Q(467, 100))
    check(C2 < Q(199, 1000) and C3plus < Q(103, 1000))
    check(D * max(C2, C3plus) < 1)
    lower = Q(989, 100)
    check(10 - 1/lower > lower)
    check((28/lower)**1000 < 10**453)


def clusters(w, limit):
    """Signed multiplicities of all nonempty chains of overlapping marks."""
    m = len(w)
    table = Counter()
    stack = [(w, -1)]
    while stack:
        text, sign = stack.pop()
        if len(text) > limit:
            continue
        table[text] += sign
        for h in range(1, m):
            if text.endswith(w[:m-h]):
                stack.append((text + w[m-h:], -sign))
    return table


def internal_coefficient(x, table):
    # Either the next digit is free or a cluster begins here. End of a
    # cluster may be immediately followed by a new cluster, with gap zero.
    n = len(x)
    coeff = [1] * (n + 1)
    for i in reversed(range(n)):
        coeff[i] = coeff[i+1] + sum(
            mult * coeff[i+len(t)] for t, mult in table.items()
            if x.startswith(t, i)
        )
    return coeff[0]


def direct(w, state, x):
    """Terminal state from literal avoidance, with -1 for a forbidden path."""
    if state < 0:
        return -1
    text = w[:state] + x
    if w in text:
        return -1
    return max(v for v in range(len(w)) if text.endswith(w[:v]))


def clipped(w, state, x, internal):
    """Indicators obtained by clipping initial and final strings."""
    m = len(w)
    if len(x) < m:  # exactly the bounded-length exception of the argument
        return direct(w, state, x)
    allowed = internal
    for a in range(1, state+1):
        if w[:state].endswith(w[:a]):
            allowed *= 1 - int(x.startswith(w[a:]))
    terminal = -1
    for v in range(m):
        coeff = allowed * int(x.endswith(w[:v]))
        for u in range(v+1, m):
            coeff *= 1 - int(x.endswith(w[:u]))
        check(coeff in (0, 1))
        if coeff:
            check(terminal == -1)
            terminal = v
    return terminal


def audit(alphabet, m, limit, split_at):
    counts = Counter()
    for w in words(alphabet, m):
        table = clusters(w, limit)
        transitions = {}
        for n in range(limit+1):
            for x in words(alphabet, n):
                inside = internal_coefficient(x, table)
                check(inside == int(w not in x))
                counts["internal"] += 1
                for state in range(m):
                    target = direct(w, state, x)
                    check(clipped(w, state, x, inside) == target)
                    counts["endpoints"] += 1
                    if n <= split_at:
                        transitions[state, x] = target
        # A given string contributes only to the assignment agreeing with
        # it at every prescribed digit. Check every such assignment by
        # enumerating the strings and all subsets of prescribed positions.
        n = split_at
        for mask in range(1 << n):
            cuts = [i for i in range(n) if mask & (1 << i)]
            for x in words(alphabet, n):
                for source in range(m):
                    state, left = source, 0
                    for i in cuts:
                        state = transitions[state, x[left:i]]
                        state = direct(w, state, x[i])
                        if state < 0:
                            break
                        left = i+1
                    if state >= 0:
                        state = transitions[state, x[left:]]
                    check(state == transitions[source, x])
                    counts["splits"] += 1
    return counts


if __name__ == "__main__":
    majorants()
    counts = Counter()
    for m in range(2, 6):
        counts.update(audit("01", m, 9, 6))
    for m in range(2, 4):
        counts.update(audit("012", m, 6, 5))
    print("Decimal majorants verified. Exact coefficient comparisons:")
    for name in ("internal", "endpoints", "splits"):
        print(f"{name}: {counts[name]}")
