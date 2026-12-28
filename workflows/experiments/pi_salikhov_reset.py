"""Modulo-five resets for the modified Salikhov integrals. Python 3.10+.

Run python workflows/experiments/pi_salikhov_reset.py. The sibling
pi_salikhov_gcd.py supplies its certified recurrence and exact R_n.

Read base-five digits from the least significant end. A universal reset
kills all six input monomials across V_0,V_1,V_2. A carry-specific reset
need only kill the whole V_c at the current carry c. Greedy earliest
finishes maximize the disjoint count, also with a required spacer: any
prefix before a reset is harmless by invariance of the V_c, and one may
replace the first interval of any packing by the earliest finish.

The two finite graph certificates apply at every word length. For iid
uniform digits and Z resets by time L, the potential identities checked
below make den*Z+potential[state]-num*L a bounded-increment martingale.
Hence Z/L tends to num/den with exponential tails for fixed deviations.
The assertions comparing valuations with counts are finite tests only.
"""

from collections import Counter
from functools import cache
from itertools import product

from pi_salikhov_gcd import coefficients, multiply, numerators


def powers(poly, n):
    result = [1]
    for _ in range(n):
        result = multiply(result, poly)
    return result


# Low to high powers. 32+56w+25w^2 reduces to 2+w over F_5.
WEIGHT = [multiply(powers([1, 1], d+2), powers([2, 1], 2*d))
          for d in range(5)]


@cache
def section(state, digit):
    c, v = state
    assert len(v) == c+1 and 0 <= c <= 2
    new_c, e = divmod(3*digit+c, 5)
    new_v = tuple(x % 5 for x in multiply(v, WEIGHT[digit])[e::5])
    assert len(new_v) == new_c+1 and 0 <= new_c <= 2
    return new_c, new_v


def basis(c):
    return tuple((c, tuple(int(i == j) for j in range(c+1)))
                 for i in range(c+1))


ALL = basis(0) + basis(1) + basis(2)


def advance(vectors, d):
    return tuple(section(v, d) for v in vectors)


def killed(vectors):
    return all(not any(v) for _, v in vectors)


# The universal machine starts at 0. State 5 denotes annihilation.
UNIVERSAL = ((1, 2, 2, 3, 3),
             (1, 1, 4, 5, 3),
             (1, 1, 2, 3, 3),
             (1, 2, 5, 3, 3),
             (1, 5, 1, 3, 3),
             (5, 5, 5, 5, 5))

# The carry-specific machine starts at c. Entry 6+c' means a reset,
# with new carry c'. The transition then resumes in state c'.
CARRY = ((0, 0, 3, 7, 4),
         (0, 0, 1, 4, 4),
         (0, 1, 1, 4, 4),
         (0, 6, 5, 4, 4),
         (0, 1, 7, 4, 4),
         (0, 0, 3, 8, 4))


def verify_language():
    assert len(ALL) == 6 and killed(advance(advance(ALL, 0), 3))
    # Exhaust simultaneous images of all six input monomials.
    queue = [(ALL, 0)]
    seen = set(queue)
    for vectors, state in queue:
        assert killed(vectors) == (state == 5)
        for d, j in enumerate(UNIVERSAL[state]):
            pair = (advance(vectors, d), j)
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    assert len(seen) == 277
    print("Universal reachable tuples:", len(seen))

    # Check every output bit of the second machine against direct
    # annihilation on the current input space, restoring it after a hit.
    queue = [(basis(c), c) for c in range(3)]
    seen = set(queue)
    for vectors, state in queue:
        for d, j in enumerate(CARRY[state]):
            image = advance(vectors, d)
            assert killed(image) == (j >= 6)
            if j >= 6:
                assert all(c == j-6 for c, _ in image)
                pair = (basis(j-6), j-6)
            else:
                pair = (image, j)
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    assert len(seen) == 391
    print("Carry-specific reachable tuples:", len(seen))

    minimal = []
    for length in range(1, 6):
        result = []
        for digits in product(range(5), repeat=length):
            word = "".join(map(str, digits))
            state = 0
            for d in digits:
                state = UNIVERSAL[state][d]
            if state == 5 and not any(w in word for w in minimal):
                result.append(word)
        minimal.extend(result)
        print(f"Minimal universal resets of length {length}:", *result)
    assert minimal[:3] == ["03", "32", "42"]


def machine(carry, spacer):
    table = CARRY if carry else UNIVERSAL[:5]
    size = len(table)
    rows = []
    for row in table:
        rows.append(tuple((j if j < size or spacer else j-size, int(j >= size))
                          for j in row))
    if spacer:
        # Consume the next digit without scoring, keeping the actual carry.
        for c in range(3 if carry else 1):
            rows.append(tuple((((3*d+c)//5 if carry else 0), 0)
                              for d in range(5)))
    return rows


def verify_rates():
    for carry, spacer, num, den, potential in [
        (False, False, 88, 625, (0, 150, 25, 120, 145)),
        (False, True, 88, 713, (0, 150, 25, 120, 145, -88)),
        (True, False, 2152, 14400, (0, -3125, -3750, 355, -870, -125)),
        (True, True, 88, 648, (0, -125, -150, -5, -30, -5, -168, -173, -198)),
    ]:
        rows = machine(carry, spacer)
        assert len(rows) == len(potential)
        for i, row in enumerate(rows):
            assert sum(den*r + potential[j] for j, r in row) == 5*(num+potential[i])
        print(f"{carry=} {spacer=} limiting disjoint density {num}/{den}")


def disjoint(n, rows):
    count = state = 0
    while n:
        n, d = divmod(n, 5)
        state, hit = rows[state][d]
        count += hit
    return count


def multipliers(limit):
    """4 b_n is integral. v_5(4 b_n) = v_5(b_n)."""
    vals = [1, 4*1196, 4*18662336]
    for n in range(1, limit+1):
        if n <= 2:
            yield vals[n]
        else:
            p = coefficients(n-3)
            v, rem = divmod(-sum(a*b for a, b in zip(vals, p)), p[3])
            assert rem == 0 and v > 0
            vals = [vals[1], vals[2], v]
            yield v


def valuation(n):
    assert n > 0
    k = 0
    while n % 5 == 0:
        n //= 5
        k += 1
    return k


def experiment():
    limit = 5**5 - 1
    # R_n = -D_n a_n / (Phi_n 2^(2n+floor(5n/2)-2)), where
    # 5 does not divide Phi_n and v_5(D_n)=floor(log_5(4n)).
    level = exponent = 0
    stats = []
    machines = [machine(c, s) for c in (False, True) for s in (False, True)]
    failures = [[] for _ in machines]
    for n, (R, B) in enumerate(zip(numerators(limit), multipliers(limit), strict=True), 1):
        if n == 5**level:
            level += 1
            stats.append((Counter(), Counter(), Counter(), Counter()))
        while 5**(exponent+1) <= 4*n:
            exponent += 1
        va, vb = valuation(R)-exponent, valuation(B)
        counts = [disjoint(n, m) for m in machines]
        assert 2*vb >= max(counts), (n, va, vb, counts)
        assert vb >= max(counts[1], counts[3]), (n, va, vb, counts)
        for v, f in zip(counts, failures):
            if vb < v:
                f.append(n)
        for table, v in zip(stats[-1], (vb, vb-va, counts[0], counts[2])):
            table[v] += 1
    assert n == limit
    print("Base-five length, histograms (valuation or count -> population)")
    for level, record in enumerate(stats, 1):
        for label, table in zip(("v5(b)", "v5(b)-v5(a)", "universal", "carry"), record):
            assert table.total() == 4*5**(level-1)
            print(level, label, dict(sorted(table.items())))
    print("Verified 2 v5(b_n) >= disjoint for 1 <= n <=", limit)
    print("Verified v5(b_n) >= disjoint with one spacer over the same range")
    print("Indices failing v5(b_n) >= disjoint, in machine order:", failures)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    verify_language()
    verify_rates()
    experiment()
