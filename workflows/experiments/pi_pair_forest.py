"""Verify the finite rank test on pi and three controls, using integer arithmetic."""

import argparse
from collections import Counter
from pathlib import Path


def branch_rank(digits, start, stop, depth):
    """Count forest edges in all ten predecessor graphs."""
    roots = list(range(100))
    ranks = 0

    def root(label):
        while roots[label] != label:
            roots[label] = roots[roots[label]]
            label = roots[label]
        return label

    previous = {}
    for pos in range(start, stop):
        key = digits[pos + 1 : pos + depth + 1]
        label = 10 * digits[pos] + digits[pos + 1]
        other = previous.setdefault(key, label)
        p, q = root(label), root(other)
        if p != q:
            roots[p] = q
            ranks += 1
    labels = set(zip(digits[start:stop], digits[start + 1 : stop + 1]))
    upper = len(labels) - len({second for _, second in labels})
    if not ranks <= upper <= 90:
        raise ArithmeticError((start, stop, ranks, upper))
    return ranks, len(labels)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "digits", nargs="?", type=Path,
        default=Path("workflows/experiments/data/pi_digits_4700000.txt"),
    )
    args = parser.parse_args()
    text = args.digits.read_bytes().strip()
    if len(text) != 4_700_000 or not text.isdigit():
        raise ValueError("Expected the tracked 4700000 fractional digits")
    digits = bytes(x - 48 for x in text)
    bits = bytes(1 + x % 2 for x in digits)
    isolated = bytearray(b"\x01" * len(bits))
    isolated[1::2] = bits[1::2]
    doubled = bytearray(b"\x01" * len(bits))
    doubled[2::4] = doubled[3::4] = bits[2::4]
    sources = {"pi": digits, "binary": bits, "11/12": bytes(isolated),
               "1111/1122": bytes(doubled)}
    width = 32_000
    lo, hi = 640_000, 3_400_000
    starts = range(lo, hi + hi // 8 - width + 1, width)
    print("tiles", len(starts), "first start", starts[0], "last end", starts[-1] + width)
    for i in range(lo, hi + 1):
        length = i // 8
        left, right = i + length // 5, i + length
        k = (left + width - 1) // width * width
        cutoff = i // 640_000
        if k not in starts or k + width > right or not 1 <= cutoff <= 10:
            raise ArithmeticError((i, k, cutoff))
    for label, source in sources.items():
        hist = Counter(branch_rank(source, j, j + width, 5) for j in starts)
        print(label, "depth 5, (rank, pair count)", sorted(hist.items()))
    stress = Counter(branch_rank(digits, j, j + width, 6)[0] for j in starts)
    print("pi depth 6 rank", sorted(stress.items()))


if __name__ == "__main__":
    main()
