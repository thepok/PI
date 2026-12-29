"""Decimal square experiment for shifted copies of 2*h*pi, Python 3.10+.

Use the directory containing pi_grid_rigidity.py on the import path.
All positions used in the proof are one-based after the decimal point.
"""

from pi_grid_rigidity import machin

K = 10000
GUARD = 12
SCALE = 10**(K+GUARD+20)


def digits(lo, hi, h, j):
    """Certify K digits of 2*h*pi+j/81 and a lower margin at every start."""
    den = 81*(SCALE // 10**(K+GUARD))
    a, b = [(162*h*p+j*SCALE)//den for p in (lo, hi)]
    assert a == b and a % 10**GUARD != 0
    a //= 10**GUARD
    # Extract the last K digits even for negative values. Small chunks
    # avoid dependence on the interpreter's integer-to-string limit.
    chunks = []
    for _ in range((K+511)//512):
        a, t = divmod(a, 10**512)
        chunks.append(f"{t:0512d}")
    return "".join(reversed(chunks))[-K:]


def disjoint(text):
    """Choose intervals greedily, separately for each decimal target."""
    count = [0]*10
    free = [0]*10
    for i in range(K-4):
        d = ord(text[i])-48
        if i < free[d]:
            continue
        u = text[i+1:i+3]
        if u < "65":
            length = 3
        elif u < "96":
            length = 4
        elif text[i+1:i+4] < "996":
            length = 5
        else:
            continue
        count[d] += 1
        free[d] = i+length
    return count


def sidon(text, h):
    cap = {1: "77", 2: "11", 5: "44"}[abs(h)]
    count = [0]*10
    for i, a in enumerate(text[:-2]):
        if text[i+1:i+3] < cap:
            count[int(a)] += 1
    return count


def check():
    lo, hi = machin(SCALE)
    least = (K, 0, 0, 0)
    special = {}
    for h in range(-9, 10):
        if not h:
            continue
        for j in range(81):
            if j % 9 not in (0, 1, 4, 7):
                continue
            text = digits(lo, hi, h, j)
            count = disjoint(text)
            least = min(least, (min(count), h, j, count.index(min(count))))
            if not j and abs(h) in (1, 2, 5):
                special[h] = min(sidon(text, h))
    assert least[0] == 720
    assert special == {-5: 415, -2: 93, -1: 719, 1: 721, 2: 97, 5: 409}
    print("6480 tests. Minimum (count, h, j, digit)", least)
    print("Sidon cases, minimum count by h", special)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check()
