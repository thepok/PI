"""Exact finite checks for geometric multipliers. Python 3.10+."""
from itertools import product


def transition_matrix():
    # A previous column with k plus and k minus signs. Permuting
    # its rows cannot affect the counts of allowed next columns.
    rows = []
    for k in range(5):
        old = [1] * k + [-1] * k + [0] * (8 - 2*k)
        row = [0] * 5
        for new in product((-1, 0, 1), repeat=8):
            if sum(new) == 0 and not any(
                x != 0 and x == y for x, y in zip(old, new)
            ):
                row[new.count(1)] += 1
        rows.append(row)
    return rows


def main():
    rows = transition_matrix()
    weights = (100, 53, 29, 16, 10)
    for row, w in zip(rows, weights):
        value = sum(c*t for c, t in zip(row, weights))
        print(row, value, "<", 250*w)
        if value >= 250*w:
            raise ArithmeticError("Eighth moment bound failed")
    if sum(rows[0]) != 1107:
        raise ArithmeticError("Unrestricted column count failed")
    # Prove 10 E / lambda^9 < 9/10 for each digit rule,
    # using the exact lower bound 239/169 < sqrt(2).
    if not (239**2 < 2*169**2
            and 100*250*169**9 < 9*408**9
            and 100*1107 < 9*3**9):
        raise ArithmeticError("Fourier contraction failed")
    # (log10(10/9)/2 - 1/500)/8 > 1/500.
    if not 10**250 > 10**9 * 9**250:
        raise ArithmeticError("Exponential saving failed")
    print("Both eighth moments and the contraction estimates pass.")


if __name__ == "__main__":
    main()
