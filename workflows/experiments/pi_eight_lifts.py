"""Integer audit for eight equally spaced decimal shifts. Python 3.8+."""
from hashlib import sha256
from pathlib import Path


SCALE = 10**12
MOD = 9 * 2520


def coprime_part(h):
    h = abs(h)
    for p in (2, 5):
        while h % p == 0:
            h //= p
    return h


LABELS = [(a, b-a, j) for a in range(10) for b in range(10) if a != b
          for j in range(coprime_part(b-a))]


def check_digits(raw, whole, levels):
    """Test the tracked prefix using scaled endpoints for each signed lift."""
    results = []
    residue, n = whole % MOD, 0
    for level in levels:
        start, gap = 2**level, 2**(level-4)
        offsets = [start + i*gap for i in range(8)]
        if offsets[-1] + gap + 12 > len(raw):
            raise ValueError("Too few digits")
        # A = sum of the eight powers of ten, including the first offset.
        a_mod = sum(pow(10, i, MOD) for i in offsets) % MOD
        value = 0
        for offset in offsets:
            for digit in raw[n:offset]:
                residue = (10 * residue + digit-48) % MOD
            n = offset
            value += SCALE * residue + int(raw[offset:offset+12])
        left = set(LABELS)
        if len(left) != 186:
            raise ArithmeticError(len(left))
        for t in range(gap):
            for a, h, j in list(left):
                # Nine times the lifted numerator lies within 72 scaled
                # units of its lower bound. Reverse the enclosure for h<0.
                lo = 9 * value + (9*j-a) * a_mod * SCALE
                if h < 0:
                    lo = -lo - 72
                modulus = 9 * abs(h) * SCALE
                lo %= modulus
                if 100*lo > 85*modulus and 100*(lo+72) < 99*modulus:
                    left.remove((a, h, j))
                elif not (100*(lo+72) <= 85*modulus or 100*lo >= 99*modulus):
                    raise ArithmeticError(("refine enclosure", level, t, a, h, j))
            if not left:
                break
            value = (10*value + sum(raw[i+t+12]-48 for i in offsets)) % (MOD*SCALE)
            a_mod = (10 * a_mod) % MOD
        results.append((level, t+1, sorted(left)))
    return results


def main():
    raw = Path("workflows/experiments/data/pi_digits_4700000.txt").read_bytes().strip()
    if not raw.isdigit() or sha256(raw+b"\n").hexdigest() != (
            "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"):
        raise ValueError("Unexpected digits")
    for level, count, left in check_digits(raw, 3, range(9, 22)):
        if left != ([(7, -6, 1)] if level == 9 else []):
            raise ArithmeticError((level, left))
        print(level, count, "misses", len(left), left[:6])
    # Isolated 8s in a background of 1s, with increasing square gaps.
    digits = bytearray(b"1" * 10000)
    for r in range(2, 100):
        digits[r*r-1] = 56
    for level, _, left in check_digits(digits, 3, (10, 11, 12)):
        if (1, 7, 4) not in left:
            raise ArithmeticError((level, left))
        print("control", level, "misses", len(left), "including (1, 7, 4)")


if __name__ == "__main__":
    main()
