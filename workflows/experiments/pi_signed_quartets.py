"""Exact four-row signed comparison, counting the two panels independently."""
from itertools import combinations
from pathlib import Path
import numpy as np


def masks(digits, n, length, base, target):
    rows = []
    for i in range(n, 8*n):
        codes = (digits[i+base:i+base+9*length:9].astype(np.int16)-target) % 10
        assert len(codes) == length
        rows.append(tuple(int.from_bytes(np.packbits(v).tobytes(), "little")
                          for v in (codes >= 6, codes == 0)))
    return rows


def score(panel, length, a, b, c, d):
    p, e = panel[a]
    q, f = panel[b]
    r, g = panel[c]
    s, h = panel[d]
    odd = p ^ q ^ r ^ s
    sign = e ^ f ^ g ^ h ^ (p & q) ^ (r & s)
    return length - odd.bit_count() - 2*(sign & ~odd).bit_count()


def scan(digits, k, target=0):
    n, length = 2**k, 64*k*k
    panels = [masks(digits,n,length,b,target) for b in (9*n+6,18*n+9*length+8)]
    groups = [[] for _ in range(100)]
    for i in range(n,8*n):
        groups[10*int(digits[i])+int(digits[i+1])].append(i-n)
    best = (-length-1,)
    total = 0
    for code, rows in enumerate(groups):
        anchors = [i for x in range(code % 10,100,10) if x != code for i in groups[x]]
        for b,c,d in combinations(rows,3):
            for a in anchors:
                total += 1
                first = score(panels[0],length,a,b,c,d)
                if first <= best[0]:
                    continue
                second = score(panels[1],length,a,b,c,d)
                if second > best[0]:
                    best = (min(first,second), first, second, a+n,b+n,c+n,d+n)
    return total, best


if __name__ == "__main__":
    raw = Path(__file__).resolve().parent / "data" / "pi_digits_4700000.txt"
    digits = np.frombuffer(raw.read_bytes().strip(), dtype=np.uint8)-48
    control = 3+5*(digits % 2)
    control[::2] = 3
    for k in range(4,8):
        scans = [scan(digits,k,w) for w in range(10)]
        print(k,64*k*k,scans[0][0],[best[0] for _,best in scans], flush=True)
    # One explicit failure witness avoids enumerating the dense control.
    for k in range(4,8):
        n, length = 2**k, 64*k*k
        a = next(i for i in range(7*n) if control[n+i]==8)
        b,c,d = [i for i in range(7*n) if control[n+i]==control[n+i+1]==3][:3]
        print(k, "control", a+n,b+n,c+n,d+n,
              [score(masks(control,n,length,x,0),length,a,b,c,d)
               for x in (9*n+6,18*n+9*length+8)])
