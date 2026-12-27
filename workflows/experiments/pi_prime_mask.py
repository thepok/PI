"""Prime dilation and low empirical entropy. Python 3.8+."""
from fractions import Fraction as F
from math import floor, isqrt

def atan(d, m):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(m))

LO = 16*atan(5, 48) - 4*atan(239, 15)
HI = 16*atan(5, 49) - 4*atan(239, 14)

def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x)+1))

def test(n):
    D = 2**(n//10)
    M = 10**n//D
    R = (101**n)//(100**n)
    H = (26**n)//(25**n)
    T = (103**n)//(50**n)
    primes = [p for p in range((T+1)//2, T+1) if prime(p)]
    if not (R == H == 1 and n < 100 and min(primes)>H):
        raise ValueError(n)
    # Here the empirical conditional entropy test has order zero.
    l = (50*n)**n
    bound = 101**n
    pw = [c**c for c in range(n+1)]
    def permitted(Q):
        s = str(Q).zfill(n)
        if len(set(s)) <= 2:
            return True
        prod = 1
        for c in set(s):
            prod *= pw[s.count(c)]
        return prod*bound >= l
    def residue(k):
        a = floor(M*k*LO)
        if a != floor(M*k*HI):
            raise ArithmeticError
        return a%M
    def hit(b,m):
        # For a residue b, enumerate every lift Q using 0 <= c < m.
        for r in range(m):
            q = (b+r*M)//m
            if any(permitted(q+j*M) for j in range(D)):
                return True
        return False
    def audit(base):
        total = count = off = 0
        for m in primes:
            hits = [u for u in (-1,0,1) if hit(base(m*D+u),m)]
            total += len(hits)
            count += bool(hits)
            off += sum(u!=0 for u in hits)
        return total,count,off
    actual = audit(residue)
    # The control 3 + sum_{j>=1}10^(-2^j), with rigorous tail bound.
    x = 3+sum(F(1,10**(2**j)) for j in range(1,7))
    for p in primes:
        a=M*p*D
        if floor(a*x)!=floor(a*(x+F(2,10**128))) or not hit(floor(a*x)%M,p):
            raise ArithmeticError
    print(n,D,T,len(primes),int(hit(residue(D),1)),*actual,flush=True)

if __name__ == '__main__':
    for n in range(3,12):
        test(n)
