"""Exact coefficient and signal checks for the 35/36 and 70/71 digit thresholds."""

from fractions import Fraction as Q
from math import gcd, lcm, prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def poly(x):
    return 108 * x**3 - 2359989 * x**2 + 138304 * x - 2048


# omega = (1/2) log10(108 Lambda^3/2048).
assert poly(21851) < 0 < poly(21852)
assert 10**11740 < Q(108 * 21851**3, 2048) ** 1000
assert Q(108 * 21852**3, 2048) ** 1000 < 10**11742
lo, hi = Q(5870, 1000), Q(5871, 1000)

P = [
    884736,
    -1305581020416,
    486816128076103415,
    -952981005952091720,
    486816128076103415,
    -1305581020416,
    884736,
]


def power(m):
    v = [1]
    for _ in range(m):
        w = [0] * (len(v) + 6)
        for j, c in enumerate(v):
            for i, b in enumerate(P):
                w[i + j] += b * c
        v = w
    return v


def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v


def check(m, B, r, coef_lower, mass_lower, signal):
    V = power(m)
    t = len(V)
    delta = [int(j * lo) for j in range(t)]
    assert delta == [int(j * hi) for j in range(t)] and delta[-1] == B
    assert min(1 + u - j * hi for j, u in enumerate(delta)) >= mass_lower
    scale = [10**u for u in delta]
    L = lcm(*(q // gcd(q, v) for q, v in zip(scale, V)))
    H = [v * L // q for q, v in zip(scale, V)]
    assert all(v * L == h * q for h, q, v in zip(H, scale, V))
    assert gcd(*H) == 1 and v5(H[0]) == B and v5(V[0]) == 0
    assert all(v5(h) <= B for h in H)
    M = 10 ** (B + 1)
    K = L * sum(V)
    assert K == sum(h * q for h, q in zip(H, scale))
    # |sinc(pi h/M)| >= (7/11) dist(h,M Z)/|h|.
    c = prod(Q(7 * min(h % M, (-h) % M), 11 * abs(h)) for h in H)
    assert c > coef_lower
    assert 4 * Q(2, M) ** t < Q(1, 100)
    loss = Q(44 * abs(K), 7 * 10**r)
    assert Q(98, 100) * mass_lower * c - loss > signal
    print(
        f"{m=}, {B=}, {r=}, {L=}, {K=}, coefficient > {float(coef_lower):g}, signal > {float(signal):g}"
    )


check(1, 35, 60, Q(78, 10**11), Q(129, 1000), Q(9, 10**11))
check(2, 70, 140, Q(15, 10**32), Q(3, 100), Q(4, 10**33))
