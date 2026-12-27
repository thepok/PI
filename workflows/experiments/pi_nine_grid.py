"""Exact prefix and residue clusters, conditional on the tracked decimal file.
Run with Python 3 and NumPy from the PI repository or pass a digit file.
"""
from hashlib import sha256
from pathlib import Path
import sys
import numpy as np


def check(ok):
    if not ok:
        raise ArithmeticError("grid audit failed")


path = Path(sys.argv[1] if len(sys.argv)>1 else
            "workflows/experiments/data/pi_digits_4700000.txt")
raw = path.read_bytes().strip()
check(len(raw) == 4_700_000 and raw.isdigit())
check(sha256(raw+b"\n").hexdigest() ==
      "0a14c71c5e0f093b25707c907bf416edc553153ff7c57c89bff31513889c0a93")
digits = np.frombuffer(raw, dtype=np.uint8)-48
Q, DEPTH, WIDTH = 27, 6, 17
check(Q*10**WIDTH < 2**63)
groups = [sum(1 << r for r in range(b,Q,3)) for b in range(3)]
ALL = (1 << Q)-1


def audit(k):
    N = 1 << k
    check(2*N+WIDTH <= len(raw))
    # x_n in [w/10^WIDTH,(w+1)/10^WIDTH), n in [N,2N).
    w = np.zeros(N,dtype=np.int64)
    for j in range(WIDTH):
        w *= 10
        w += digits[N+j:2*N+j]
    d = 10**(WIDTH-DEPTH)
    code = (Q*w)//d
    check(np.all(code == (Q*(w+1)-1)//d))
    residue,prefix = divmod(code,10**DEPTH)
    masks = np.zeros(10**DEPTH,dtype=np.uint32)
    np.bitwise_or.at(masks,prefix,np.uint32(1) << residue.astype(np.uint32))
    for u in range(DEPTH,-1,-1):
        hits = []
        for b,g in enumerate(groups):
            ids = np.flatnonzero(((masks & g)==g) & ((masks & (ALL^g))!=0))
            if len(ids):
                hits.append((int(ids[0]),b,len(ids)))
        if hits:
            # Failure at u+1 rules out every higher precision by nesting.
            check(u < DEPTH)
            p,b,_ = min(hits)
            extra = next(r for r in range(Q) if r%3 != b and int(masks[p])&(1<<r))
            rs = list(range(b,Q,3))+[extra]
            loc = np.flatnonzero(prefix//10**(DEPTH-u)==p)
            starts = [N+int(loc[np.flatnonzero(residue[loc]==r)[0]]) for r in rs]
            check(len(set(starts))==10)
            for n,r in zip(starts,rs):
                check(N <= n < 2*N)
                a = int(raw[n:n+WIDTH])
                h = 10**(WIDTH-u)
                check(Q*a//h == (Q*(a+1)-1)//h == r*10**u+p)
            print(k,u,str(p).zfill(u),b,extra,sum(v for _,_,v in hits),*starts,flush=True)
            return
        masks = np.bitwise_or.reduce(masks.reshape(-1,10),axis=1)
    raise ArithmeticError("no cluster")


print("k u prefix b extra qualifying_prefix_class_pairs starts_in_order")
for k in range(14,22):
    audit(k)
