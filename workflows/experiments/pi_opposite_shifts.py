"""Verify the integer table, extremal words, and short Machin checks. Python 3."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("opposite-shift verification failed")


def verify_weights():
    path = Path(__file__).parent / "data" / "pi_opposite_weights.txt"
    expected = {"".join(A) for k in (2,3) for A in combinations("0123456789", k)}
    checked = 0
    for row in path.read_text(encoding="ascii").splitlines():
        A,D,W,Z,P = row.split()
        expected.remove(A)
        check((len(W),len(Z),len(P)) == (10,10,12))
        A = tuple(map(int,A))
        D = int(D)
        W,Z,P = [tuple(map(int,s)) for s in (W,Z,P)]
        check(D in (1,2) and min(W+Z+P) >= 0 and max(P) <= 2*D)
        check(sum(W+Z) <= (2*len(A)+3)*D)
        for i,d in enumerate((0,3,7)):
            for a in A:
                for g in range(4):
                    c,u = divmod(a+d+g//2,10)
                    b,v = divmod(a+9-d+g%2,10)
                    h = 2*c+b
                    check(W[u]+Z[v]+P[4*i+h]-P[4*((i+1)%3)+g] >= D)
                    checked += 1
    check(not expected)
    print("165 input alphabets,",checked,"allowed edges")


def decimal(n,d,length):
    # First fractional digits, with leading zeros.
    r = n%d
    out = []
    for _ in range(length):
        x,r = divmod(10*r,d)
        out.append(str(x))
    return "".join(out)


def verify_sharp():
    for k,w in [(2,"009999909090990090099"),(3,"022222222211111111000100000")]:
        R = 10**len(w)-1
        check(R%27 == 0 and len(set(w)) == k)
        streams=[]
        for sign in (1,-1):
            z = (int(w)+sign*(R//27))%R
            check(0 < z < R)
            streams.append(decimal(z,R,len(w)))
        M = max(max(Counter(s).values()) for s in streams)
        check(M*(2*k+3) == len(w))
        print("sharp",k,w,*streams)


def atan(v,S):
    # Truncate each absolute Taylor term to an integral multiple of 1/S.
    # The alternating remainder starts at a term smaller than 1/S.
    p,i,z = v,0,0
    while True:
        term = S//((2*i+1)*p)
        if not term:
            return z-i-1,z+i+1
        z += (-1)**i * term
        i += 1
        p *= v*v


def verify_pi():
    length = 8192
    S = 10**(length+50)
    a,b = atan(5,S)
    c,d = atan(239,S)
    lo,hi = 16*a-4*d,16*b-4*c
    streams = []
    for sign in (1,-1):
        left,right = 27*lo+sign*S,27*hi+sign*S
        check(left*10**length//(27*S) == right*10**length//(27*S))
        streams.append(decimal(left,27*S,length))
    for start,size in [(0,128),(0,512),(0,2048),(0,4096),(4096,4096),(0,8192)]:
        counts = [max(Counter(z[start:start+size]).values()) for z in streams]
        M = max(counts)
        # ceil((size - (2*k+3)*M - 2)/3) equals floor((size - (2*k+3)*M)/3).
        print(start,size,*counts,*(max(0,(size-(2*k+3)*M)//3) for k in (2,3)))
    for size in (512,1024,2048,4096):
        maxima = []
        for z in streams:
            c = Counter(z[:size])
            best = max(c.values())
            for i in range(size,length):
                c[z[i-size]]-=1
                c[z[i]]+=1
                best=max(best,c[z[i]])
            maxima.append(best)
        print("sliding",size,*maxima)


if __name__ == "__main__":
    verify_weights()
    verify_sharp()
    verify_pi()
