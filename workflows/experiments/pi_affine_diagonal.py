"""All integer dilations in the rational affine test. Python 3.8+, standard library."""
from bisect import bisect_left
from fractions import Fraction as F
import sys

def atan(d, m):
    return sum(F((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(m))

LO = 16*atan(5, 48) - 4*atan(239, 15)
HI = 16*atan(5, 49) - 4*atan(239, 14)

def floors(T,M,lo,hi):
    P = [u*M*lo.numerator//lo.denominator for u in range(T+1)]
    if not all(p == u*M*hi.numerator//hi.denominator for u,p in enumerate(P)):
        raise ArithmeticError
    return P

def binarywords(j):
    W=[0]
    for _ in range(j):
        W=[10*w+d for w in W for d in (0,1)]
    return W

def sweep(T,lo=LO,hi=HI,*,precision=None):
    j = len(str(T**2-1))
    n = len(str(T**5-1)) if precision is None else precision
    if n < j:
        raise ValueError("precision must include the first-pass digits")
    J,M = 10**j,10**n
    W=binarywords(j)
    A,P=floors(T,J,lo,hi),floors(T,M,lo,hi)
    small=sorted((A[u]%J,u) for u in range(1,T+1))
    residues=[z for z,u in small]
    # Duplicate to allow an interval crossing zero.
    residues += [z+J for z in residues]
    small *= 2
    hits=set()
    candidates=0
    for v in range(1,T+1):
        for Q in W:
            b=v*Q
            r=b%J
            i=bisect_left(residues,r)
            while i<len(residues) and residues[i]<r+v:
                candidates+=1
                u=small[i][1]
                w=(A[u]-b-(residues[i]-r))//J
                q=(P[u]-M*w)//v
                if 0<=q<M and not set(str(q))-{'0','1'}:
                    hits.add((u,v,w))
                i+=1
    if T<=64:
        brute=set()
        for u in range(1,T+1):
            for v in range(1,T+1):
                for w in range(P[u]//M-v+1,P[u]//M+1):
                    q=(P[u]-M*w)//v
                    if not set(str(q))-{'0','1'}:
                        brute.add((u,v,w))
        if hits!=brute:
            raise ArithmeticError("brute force disagrees")
    return n,candidates,hits

def main(N):
    small=3+sum(F(1,10**(2**j)) for j in range(1,7))
    for k in range(1,N+1):
        T=2**k
        n,candidates,hits=sweep(T)
        if T<=64:
            _,_,control=sweep(T,small,small+F(2,10**128))
            if not all((u,u,3*u) in control for u in range(1,T+1)):
                raise ArithmeticError("control")
        print(T,n,candidates,len(hits),sorted(hits)[:2],flush=True)

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 14)
