"""Exact phase tests in two separated intervals. Requires NumPy."""
import numpy as np
from pi_sidon_square import P, ERROR, SCALE

def steps(a, length, t, h, factor):
    D = 2*h*h*factor
    m = np.arange(D, dtype=np.int64)
    first = m*0
    y = -100*t*(D//h)
    c, e = y*P, abs(y)*ERROR
    for i in range(a, a+length):
        den = SCALE//10**i
        z = (c-e)//den
        assert z == (c+e)//den
        pair = (z%(100*D) + 100*m)%(100*D)//D
        hit = (pair >= 91) & (pair <= 98)
        first = np.where((first == 0) & hit, i+1, first)
        keep = (~hit) | (i+1-first < 3)
        if not np.any(keep):
            return i-a+1
        m, first = (10*m[keep])%D, first[keep]
    raise AssertionError("surviving phase")

if __name__ == "__main__":
    for factors, expected in (((2997, 81), [174, 176]), ((891, 891), [179, 187])):
        results = [max(steps(a, length, t, h, factor)
                       for t, factor in zip((1, 111), factors)
                       for h in range(-9, 10) if h)
                   for a, length in ((0, 180), (8190, 190))]
        print(results)
        assert results == expected
