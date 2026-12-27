"""Checks for the fixed-gap lower bound at eleven terms. Label — experiment."""
from fractions import Fraction


def legal(x, length):
    """The rational has a constant tail of zeros or threes past length+1."""
    r, den = x.numerator, x.denominator
    previous = 0
    for _ in range(length+1):
        a, r = divmod(10*r, den)
        if a + previous > 9:
            return False
        previous = a
    if r != 0 and 3*r != den:
        raise ArithmeticError("Unexpected tail")
    return r == 0 or previous + 3 <= 9


def words():
    for a in range(1, 10):
        for b in range(1, 10):
            if a+b not in (10, 11):
                continue
            block = str(a)+str(b)
            yield block
            if a+b == 10:
                for gap in range(4):
                    yield block+'0'*gap+'1'
                    yield '1'+'0'*gap+block


def main():
    for c, branches in ((3, (-3, 5, 6, 1, 2)), (6, (-6, -3, 2))):
        count = 0
        for word in words():
            length = len(word)+3
            u = Fraction(int(word), 10**length)
            options = [(Fraction(1, 3) if h < 0 else 0) + c*u/h for h in branches]
            if c == 3:
                options.append(Fraction(1, 3) + u/2)
            if not any(legal(x, length) for x in options):
                raise ArithmeticError((c, word))
            count += 1
        print("Coefficient", c, "successful tests", count)


if __name__ == "__main__":
    main()
