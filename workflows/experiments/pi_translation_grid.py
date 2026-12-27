"""Exact finite checks for periodic rational translations. Requires Python 3.8."""
from math import gcd


def verify(ok):
    if not ok:
        raise ArithmeticError("grid check failed")


S = 10**1200


def arctan(v):
    # Floor each absolute Taylor term. The omitted alternating tail
    # starts at a term strictly below 1/S.
    P, i, u = v, 0, 0
    while True:
        term = S // (P*(2*i+1))
        if not term:
            return u-i-1, u+i+1
        u += (-1)**i * term
        P *= v*v
        i += 1


def pi_bounds():
    a,b = arctan(5)
    c,d = arctan(239)
    return 16*a-4*d, 16*b-4*c


def labels(length):
    for a in range(10):
        for b in range(10):
            if a == b or (length == 1 and a > b):
                continue
            h = b-a
            g = abs(h)
            while gcd(g,10) > 1:
                g //= gcd(g,10)
            for j in range(g):
                yield a,h,j


def ceil_ratio(a,b):
    return -((-a)//b)


def audit(label, length, p, start, depth, bounds):
    # Integral bracket for (x - a/9 + j)/h, then rotate.
    a,h,j = label
    lo,hi = sorted((9*t+(9*j-a)*S)*(1 if h>0 else -1) for t in bounds)
    D = 9*abs(h)*S
    M = 10**length
    q = 10**p - 1
    U = pow(10,start)
    lo,hi = lo*U,hi*U
    inv = pow(10, -start, q)
    inv10 = pow(10, -1, q)
    remaining = set(range(q))
    threshold = (7+length)**p
    first = None

    def endpoints(num):
        return (ceil_ratio(q*((M-1)*D-M*num),M*D),
                ceil_ratio(q*(D-num),D))

    for i in range(1, depth+1):
        # Work modulo q after taking the integral endpoints. For an
        # exact lift theta the tested residues are the integers in
        # [q*(1-1/M-theta), q*(1-theta)) modulo q.
        l,r = endpoints(lo)
        verify((l,r) == endpoints(hi))
        hits = {(s*inv) % q for s in range(l,r)}
        if p <= 2 and i <= 3:
            brute = {u for u in range(q)
                     if M*((q*lo+D*pow(10,start+i-1,q)*u) % (q*D))
                     >= (M-1)*q*D}
            verify(hits == brute)
        remaining.difference_update(hits)
        if first is None and len(remaining) < threshold:
            first = i
        inv = (inv*inv10) % q
        base = lo // D
        lo,hi = 10*(lo-base*D),10*(hi-base*D)
    return first, len(remaining)


if __name__ == "__main__":
    pi = pi_bounds()
    # Irrational control 3 + sum_{j>=1}10^(-2^j).
    f = 3*S + sum(S//10**(2**j) for j in range(1,11))
    control = f, f+1
    for length in (1,2):
        ll = list(labels(length))
        verify(len(ll) == 93*length)
        for p in (2,3,4):
            for start in (0,500):
                values = [audit(t,length,p,start,128,pi) for t in ll]
                verify(all(d is not None for d,n in values))
                stop,remain = audit((0,1,0),length,p,start,128,control)
                verify(stop is None and remain >= (7+length)**p)
                print(length,p,start,max(d for d,n in values),
                      max(n for d,n in values),remain,flush=True)
