"""First offset and count for both mixed-modulus tests. Python 3.10+."""
from hashlib import sha256
from pathlib import Path
from sys import argv

DEFAULT = Path("workflows/experiments/data/pi_digits_4700000.txt")
CHECKSUM = "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93"
H = 10**24


def main_test(raw, k):
    n = 2**k
    a = 3+(k-13)//2
    length = next(t for t in range(1, 3**(a-1)+1)
                  if (8*pow(10,t,3**(a+1))+1) % 3**(a+1) == 3**a)
    if len(raw) < 2*n+length+24:
        raise ValueError("insufficient guard digits")
    # 10 == 1 mod 3, so the length-L prefix mod 3 is its digit sum mod 3.
    lead = cur = int(raw[n:n+length]) % 3
    y0 = int(raw[n:n+24])
    u0 = int(raw[n+length:n+length+24])
    first = hits = 0
    for j in range(n+1, 2*n):
        cur = (cur + raw[j-1+length] - raw[j-1]) % 3
        y = y0-int(raw[j:j+24])
        u = u0-int(raw[j+length:j+length+24])
        # P*Y = 8*(prefix difference) + Y + 8*U.
        z = y+8*u
        t = (z+H//2)//H
        err = abs(z-t*H)
        if 10*(abs(y)+1) <= H or 445*(err-9) >= abs(y)+1:
            continue
        # Here err+9 < H/2, so t is the only possible correction.
        if (8*(lead-cur)+t) % 3 == 0:
            continue
        if 10*(abs(y)-1) < H or 445*(err+9) >= abs(y)-1:
            raise ArithmeticError(("refine guard",k,j))
        hits += 1
        if not first:
            first = j-n
    return k, length, first, hits


def sublattice_test(raw, k):
    n = 2**k
    a = 2+(k-15)//2
    length = next(t for t in range(2, 2*3**(a+1)+1, 2)
                  if pow(10,t,3**(a+3)) == 3**(a+2)-8)
    if len(raw) < 2*n+length+24:
        raise ValueError("insufficient guard digits")
    shift = pow(10,length,7560)
    lead = cur = int(raw[n:n+length]) % 7560
    y0 = int(raw[n:n+24])
    u0 = int(raw[n+length:n+length+24])
    first = hits = 0
    for j in range(n+1, 2*n):
        cur = (10*cur - shift*(raw[j-1]-48) + raw[j-1+length]-48) % 7560
        # 9P times the difference is lead-cur + 8Y + U modulo 7560.
        # The admissible targets are 2520 and -2520 modulo 7560.
        r = (lead-cur) % 7560
        if abs(r-2520) <= 9:
            r -= 2520
        elif abs(r-5040) <= 9:
            r -= 5040
        else:
            continue
        y = y0-int(raw[j:j+24])
        u = u0-int(raw[j+length:j+length+24])
        err = abs(r*H+8*y+u)
        if 10*(abs(y)+1) <= H or 10*(err-9) >= 9*(abs(y)+1):
            continue
        if 10*(abs(y)-1) < H or 10*(err+9) >= 9*(abs(y)-1):
            raise ArithmeticError(("refine guard",k,j))
        hits += 1
        if not first:
            first = j-n
    return k, length, first, hits


from itertools import product
from fractions import Fraction

def intervals(first):
    for r,s,t in product(first,(-1,0,1),(-1,0,1)):
        if r*s == 1 or s*t == 1:
            continue
        x = 99*(100*r+10*s+t)
        yield (x-10+9*(t == -1), x+10-9*(t == 1))



def check_rectangles():
    for h in range(1,10):
        values = []
        for y,u in product(intervals([1]),intervals([-1,0,1])):
            a = h*(y[0]+8*u[0])//99000
            assert 99000*a < h*(y[0]+8*u[0])
            assert h*(y[1]+8*u[1]) < 99000*(a+1)
            for r,s in product(y,u):
                v = h*(r+8*s)-99000*a
                values.append(Fraction(min(v,99000-v),h*r))
        print(h,min(values))


if __name__ == "__main__":
    check_rectangles()
    data = (Path(argv[1]) if len(argv)>1 else DEFAULT).read_bytes().strip()
    if not data.isdigit() or sha256(data+b"\n").hexdigest() != CHECKSUM:
        raise ValueError("unexpected tracked digits")
    print("main 1/445")
    print("k L first count")
    for level in range(13,22):
        print(*main_test(data,level))
    print("sublattice 1/10")
    print("k L first count")
    for level in range(15,22):
        print(*sublattice_test(data,level))
