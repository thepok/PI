"""Longer reference tests for the seven-digit alternatives. Requires gmpy2."""

import gmpy2 as g, re

N = 8000000
B = g.mpz(10) ** (N + 16)


def rounded(mode):
    with g.context(precision=B.bit_length() + 120, round=mode):
        return g.mpz(g.floor(B * g.const_pi()))


a = rounded(g.RoundDown)
assert a == rounded(g.RoundUp)


def ref(h, p):
    def exact(x):
        return (18 * h * x + p * B) // (9 * 10**16)

    u = exact(a)
    assert u == exact(a + 1)
    return (u % (B // 10**16)).digits(10).zfill(N)


sets = {
    0: ["259", "269", "369"],
    1: ["036", "037", "047"],
    4: ["037", "158"],
    7: ["036", "148"],
}
least = N
for h in (3, -3):
    for p, ls in sets.items():
        w = ref(h, p)
        counts = [sum(1 for _ in re.finditer("[" + s + "][0-7]", w)) for s in ls]
        print(h, p, counts, flush=True)
        least = min(least, *counts)
assert least == 1476042
for h in (8, -8):
    w = ref(h, 0)
    print(h, w.count("31"), flush=True)
    assert w.count("31") == (80031 if h == 8 else 80351)
