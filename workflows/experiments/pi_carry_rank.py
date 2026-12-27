"""Verify projective rank of carry-labelled decimal shifts with exact minors."""
import argparse
from pathlib import Path

P = 1009


def determinant(a):
    a = [[x % P for x in row] for row in a]
    det = 1
    for j in range(len(a)):
        pivot = next((r for r in range(j, len(a)) if a[r][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            det = -det
        det = det * a[j][j] % P
        inv = pow(a[j][j], -1, P)
        for r in range(j + 1, len(a)):
            m = a[r][j] * inv % P
            if m:
                for t in range(j + 1, len(a)):
                    a[r][t] = (a[r][t] - m * a[j][t]) % P
    return det


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def linear(poly, root):
    return [(x - root * y) % P for x, y in zip([0] + poly, poly + [0])]


def gcd(a, b):
    while b:
        r = a[:]
        while len(r) >= len(b):
            c = r[-1] * pow(b[-1], -1, P) % P
            offset = len(r) - len(b)
            for j, x in enumerate(b):
                r[offset + j] = (r[offset + j] - c * x) % P
            trim(r)
        a, b = b, r
    if not a:
        return []
    inv = pow(a[-1], -1, P)
    return [x * inv % P for x in a]


def minor(d, carry, k, row):
    """Interpolate via successive divided differences at 0,...,k."""
    out = [0] * (k + 1)
    factor = [1]
    denom = 1
    for h in range(k + 1):
        if h:
            denom = denom * h % P
        v = [d[t] - h * carry[t] for t in range(row, row + 2 * k)]
        det = determinant([[1] + v[t:t+k] for t in range(k + 1)])
        old = sum(a * pow(h, j, P) for j, a in enumerate(out))
        c = (det - old) * pow(denom, -1, P) % P
        for j, a in enumerate(factor):
            out[j] = (out[j] + c * a) % P
        factor = linear(factor, h)
    return trim(out)


def test(digits, k, gap=None):
    length = 20 * k
    i = length
    d = digits[i:i + length + k + 1]
    carry = []
    for t, digit in enumerate(d):
        tail = next(x for x in digits[i+t+1:] if x != digit)
        carry.append(int(tail < digit))
    exceptional = []
    for shift in range(9):
        wrap = [int(x - y + shift >= 9) for x, y in zip(d, carry)]
        dd = [x + shift - 10 * b + c for x, b, c in zip(d, wrap, wrap[1:])]
        cc = [x - b + c for x, b, c in zip(carry, wrap, wrap[1:])]
        if min(dd) < 0 or max(dd) > 9 or not set(cc) <= {0, 1}:
            raise ArithmeticError("bad lift")
        known = gap is not None and (d[0] - gap * carry[0] + shift) % 9 + gap <= 9
        g = []
        full = False
        for row in range(0, length - k, k + 1):
            poly = minor(dd, cc, k, row)
            full = full or len(poly) == k + 1
            g = gcd(g, poly)
            if full and (known or g == [1]):
                break
        if known:
            expected = [1]
            for _ in range(k):
                expected = linear(expected, gap)
            if len({x - gap * y for x, y in zip(dd, cc)}) != 1 or g != expected:
                raise ArithmeticError(("unexpected gap", k, shift, g))
            exceptional.append(shift)
        if not full or (not known and g != [1]):
            raise ArithmeticError(("inconclusive certificate", k, shift, g))
    return exceptional


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", nargs="?", type=Path,
                        default=Path("workflows/experiments/data/pi_digits_4700000.txt"))
    text = parser.parse_args().digits.read_bytes()[:10000]
    digits = [int(chr(x)) for x in text]
    examples = [("pi", digits, None)]
    for a, gap in ((1, 1), (1, 6), (0, 9)):
        control = [a + gap * (n % 2) * (digits[n // 2] % 2) for n in range(10000)]
        examples.append((f"{a}{a}/{a}{a+gap}", control, gap))
    for label, sequence, gap in examples:
        for k in (4, 8, 16, 32):
            print(label, k, "exceptional translates", test(sequence, k, gap))


if __name__ == "__main__":
    main()
