"""Common interval obstruction for positive decimal shifts. Label — experiment.

Run with Python 3 and NumPy. All arithmetic is integral.
"""
import numpy as np

P = 10**6
Q = 11 * P
GAP = (1303400, 1303600)


def outer_intervals():
    v = np.array([0], dtype=np.int64)
    for _ in range(6):
        v = np.concatenate([10*v[v % 10 + d <= 9] + d for d in range(10)])
    marked = np.zeros(Q + 1, dtype=bool)
    for h in range(1, 10):
        left = 11*h*v % Q
        width = h*(10 - v % 10)
        right = (left + width) % Q
        marked[left] = marked[Q-left] = True
        marked[right] = marked[Q-right] = True
        # Both endpoints of each interval belong to U. Its interior
        # overestimates U. Check the claimed gap even under this overestimate.
        low, high = GAP
        for a, b in ((low, high), (Q-high, Q-low)):
            for offset in (0, Q):
                if ((left < b+offset) & (left+width > a+offset)).any():
                    raise ArithmeticError("Gap intersects an outer interval")
    marks = np.flatnonzero(marked)
    if len(marks) != 1460717 or not all(marked[list(GAP)]):
        raise ArithmeticError("Unexpected marks")
    return marks[:-1], marks[1:]


def grid_ok(low, high, rotation, step, count, truncate):
    """Test inverse images on the six-digit grid, optionally rounding down."""
    h = abs(step)
    a, b = 9*low - Q*rotation, 9*high - Q*rotation
    if step < 0:
        a, b = -b, -a
    den = 9*Q*h
    prefix = COUNTS[count]

    def cumulative(i):
        return (i // P)*prefix[P] + prefix[i % P]

    ok = False
    for j in range(h):
        start = ((a+9*Q*j)*P + (0 if truncate else den-1)) // den
        stop = ((b+9*Q*j)*P + den-1) // den
        ok = ok | (cumulative(stop) > cumulative(start))
    return ok


def sieve(endpoints, count, stride, max_step, expected):
    low, high = endpoints
    sizes = []
    for h in range(1, max_step+1):
        for rotation in range(0, 9, stride):
            for step in (h, -h):
                keep = grid_ok(low, high, rotation, step, count, True)
                low, high = low[keep], high[keep]
        sizes.append(len(low))
    if sizes != expected:
        raise ArithmeticError((count, sizes))
    print("Budget", count, "intervals left after each absolute step", sizes)


def attain():
    for a in range(10):
        for b in range(10):
            if a == b:
                continue
            def hit(n):
                return grid_ok(*GAP, n*a % 9, b-a, n, False)
            if not hit(27) or not any(hit(n) for n in range(1, 23)):
                raise ArithmeticError((a, b))
    print("All 90 controls attain both bounds at", GAP, "over", Q)


if __name__ == "__main__":
    index = np.arange(P, dtype=np.int64)
    cost = sum(index // 10**j % 10 for j in range(6))
    COUNTS = {n: np.r_[0, np.cumsum(cost <= n)] for n in range(1, 28)}
    intervals = outer_intervals()
    sieve(intervals, 21, 9, 2, [32, 0])
    sieve(intervals, 24, 3, 2, [4, 0])
    sieve(intervals, 26, 1, 1, [0])
    attain()
