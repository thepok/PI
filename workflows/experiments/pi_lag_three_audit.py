"""Rational upper certificate and a lower example for three recurrent pairs."""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import factorial


K = 12
S = 10**12
C = 95_400_219_000             # .095400219 S
Q = 21_000_000_000             # .021 S
THETA = (5400, 10900, 16100, 21000, 25300, 28500, 29300, 24374, 9100)


def check_constants():
    def atan(k, n):
        return sum(Fraction((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n))
    lo = 16*atan(5, 14)-4*atan(239, 5)
    hi = 16*atan(5, 13)-4*atan(239, 4)
    p = Fraction(314159265358979, 10**14)
    if not (p < lo < hi and hi-p+hi**26/factorial(26) < Fraction(1, S)):
        raise ArithmeticError("polynomial error")
    if not (100*(1-hi**2/600)**2 > 96 and 95*Q > 2*S-C):
        raise ArithmeticError("small weights")


@lru_cache(None)
def polynomial(modulus):
    p, q = 2*314159265358979, 10**14*modulus
    den = factorial(24)*q**24
    coef = [(-1)**(k+1)*(factorial(24)//factorial(2*k))*p**(2*k)*q**(24-2*k)
            for k in range(1, 13)]

    @lru_cache(None)
    def lower(j):
        x = j*j
        y = 0
        for a in reversed(coef):
            y = (y+a)*x
        return S*y//den

    return lower


def bounds(left, right, modulus):
    """Bounds for S*(1-cos(2*pi*t)) with left <= modulus*t <= right."""
    center = abs((left+right+modulus) % (2*modulus) - modulus)
    radius = right-left
    lo, hi = max(0, center-radius), min(modulus, center+radius)
    lower = polynomial(2*modulus)
    return lower(lo), lower(hi)+2, 50*hi <= modulus


def certify(gap, angle, words):
    modulus = 99*10**K
    theta = angle*(modulus//10**6)
    edges = []
    for word in words:
        left = int(word)*99*gap
        right = left+10*gap
        wl, wh, small = bounds(99*left, 99*right, modulus)
        next_lo = bounds(990*left, 990*right, modulus)[0]
        f = bounds(10*left-theta, 10*right-theta, modulus)[1]-C+Q
        upper = f*(wh if f >= 0 else wl) - Q*next_lo
        if small:
            upper = min(0, upper)
        edges.append((word[:-1], word[1:], upper))

    label = {w[:-1]: 0 for w in words}
    for depth in range(64):
        update = label.copy()
        for a, b, weight in edges:
            update[a] = max(update[a], weight + label[b])
        if update == label:
            break
        label = update
    if any(label[a] < weight + label[b] for a, b, weight in edges):
        raise ArithmeticError(("edge inequality", gap))
    high = max(label.values())
    if 20*(high + 2*Q*S) > 3*S*S:
        raise ArithmeticError(("endpoint loss", gap))
    return depth, high


def check_cycle(word, lower, min_d=0):
    modulus = 10**len(word)-1
    xs = [int(word[j:]+word[:j]) for j in range(len(word))]
    weights = [bounds(99*x, 99*x, modulus) for x in xs]
    d_hi = sum(hi for _, hi, _ in weights)
    difference = sum(weights[i][0]*weights[j][0]*bounds(10*(x-y), 10*(x-y), modulus)[0]
                     for i, x in enumerate(xs) for j, y in enumerate(xs))
    if (sum(lo for lo, _, _ in weights) <= min_d or
            S*difference <= lower*(2*S-lower)*d_hi**2):
        raise ArithmeticError("periodic control")
    print(word, "control ratio above", lower, "units of 1/S")


def main():
    check_constants()
    words = ["".join(w) for w in product("01", repeat=K) if "11" not in "".join(w)]
    results = [certify(h, angle, words) for h, angle in enumerate(THETA, 1)]
    print("edges per gap", len(words), "vertices", len({w[:-1] for w in words}))
    print("max depth", max(d for d, _ in results), "largest label", max(v for _, v in results))
    check_cycle("0"*12 + "80"*5 + "8", 95_400_218_000)
    check_cycle("120102", 170_000_000_000, 830_000_000_000)


if __name__ == "__main__":
    main()
