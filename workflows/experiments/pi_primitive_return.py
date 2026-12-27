"""Smooth near-integers for a decimal word test. All bounds use integer arithmetic."""
from pathlib import Path
import sys

def scan(digits, k, whole):
    N = 1 << k
    q = 1
    while (3*q <= 2*k if whole else q*q < k**3):
        q *= 3
    D = 10**15
    a = int(digits[N:N+15])
    sure = maybe = 0
    best = None
    for i in range(N, 2*N):
        lo = q*a
        hi = lo+q
        r = (lo+D//2)//D
        if r%3:
            d = max(abs(lo-r*D),abs(hi-r*D))
            if best is None or d < best[0]:
                best = (d,i)
            sure += int(d*N < k*D)
            maybe += int((d-q)*N < k*D)
        a = (10*a+digits[i+15]-48)%D
    if maybe != sure or q*4 >= D:
        raise ArithmeticError('refine decimal brackets')
    return q, sure, best

if __name__ == '__main__':
    path = (Path(sys.argv[1]) if len(sys.argv)>1 else
            Path("workflows/experiments/data/pi_digits_4700000.txt"))
    digits = path.read_bytes().strip()
    if not (digits.startswith(b"14159265") and digits.isdigit() and len(digits) >= 2**22+16):
        raise ValueError('expected fractional pi digits through position 4194320')
    control = b''.join((b'12' if i.bit_count()%2 else b'11')
                       for i in range(len(digits)//2))
    for whole in (False, True):
        print('full period' if whole else 'short part of period')
        print("k q actual control best_error_in_1e-15_units start")
        for k in range(4,22):
            q, n, best = scan(digits,k,whole)
            print(k,q,n,scan(control,k,whole)[1],*best)
