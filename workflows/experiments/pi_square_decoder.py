"""Exact finite checks for the decimal square decoder and marker counts."""

from collections import Counter
from itertools import product


PLACES = 240
SCALE = 10**PLACES
SIGNED_GAPS = tuple(i for i in range(-9, 10) if i)


def pi_lower():
    """Return floor(SCALE*pi) certified by integer Machin bounds."""
    guard = 10**12

    def atan(d):
        x, i, v = 0, 0, (SCALE * guard) // d
        while v:
            x += (-1)**i * (v // (2*i+1))
            v //= d*d
            i += 1
        return x, i+1

    a, ea = atan(5)
    b, eb = atan(239)
    z, error = 16*a - 4*b, 16*ea + 4*eb
    c = (z - error) // guard
    assert c == (z + error) // guard
    assert 3*SCALE < c < 4*SCALE
    return c


C = pi_lower()


def decoder_depth(g, h, j, joint=True):
    p, q = 2*g*C, h*SCALE
    states = {(j*SCALE, 0, 0)}
    for i in range(1, 9 if joint else 34):
        states = {
            (s, a, b)
            for r, u, v in states
            for a, b in product((-1, 0, 1), repeat=2)
            if i > 1 or a or (joint and b)
            if not joint or (a*u <= 0 and b*v <= 0)
            if 8*abs(s := 10*r - p*a + q*b) <= p+q
        }
        if not states:
            return i
    raise AssertionError((g, h, j, states))


def marker_depth(g, h, parity):
    # parity is the parity of n. A diagonal pair requires i == n mod 2.
    p, q, c = 2*g*C, -h*SCALE, g*g*SCALE
    lo = 9*(min(0, p) + min(0, q)) - SCALE//1000
    hi = 9*(max(0, p) + max(0, q) + 4*c) + SCALE//1000
    states = {(j*SCALE, 0, 0, 0)
              for j in range(lo//SCALE, hi//SCALE + 1)}
    steps = {}
    for eligible, u, v, last in product(range(2), repeat=4):
        steps[eligible, u, v, last] = [
            (81*(p*a + q*b + c*s), a, b, s % 2 if eligible else last)
            for a in range(2-u)
            for b in range(2-v)
            for s in range(5)
            if s % 2 == 0 or (eligible and not last)
        ]
    for i in range(1, 211):
        eligible = int(i % 2 == parity)
        states = {
            (next_r, a, b, new_last)
            for r, u, v, last in states
            for step, a, b, new_last in steps[eligible, u, v, last]
            if (i > 1 or a == 1) and lo <= (next_r := 10*r - step) <= hi
        }
        if not states:
            return i
    raise AssertionError((g, h, parity, len(states)))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter(decoder_depth(g, h, j)
                     for g, h, j in product(range(1, 10), range(1, 10), range(9)))
    assert sum(counts.values()) == 729
    assert [counts[k] for k in range(1, 9)] == [514, 129, 47, 24, 6, 5, 3, 1]
    print("Decoder cases by first empty level", sorted(counts.items()))
    relaxed = [decoder_depth(g, h, j, joint=False)
               for g, h, j in product(range(1, 10), range(1, 10), range(9))]
    assert max(relaxed) == 33
    print("Two digits per stream, decoding pi only, max depth", max(relaxed))
    for g in range(1, 10):
        depths = [marker_depth(sg, h, parity)
                  for sg, h, parity in product((g, -g), SIGNED_GAPS, range(2))]
        assert len(depths) == 72
        assert max(depths) == (130, 151, 134, 136, 82, 170, 164, 210, 201)[g-1]
        print("Marker gap magnitude", g, "max depth", max(depths))


if __name__ == "__main__":
    main()
