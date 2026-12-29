"""Three phases and three omitted digits.  Standalone except for the
two existing finite-check modules in workflows/experiments. Python 3.10+."""
from decimal import Decimal, localcontext, Inexact
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from pi_marker_alphabets import digits, transitions, forced, WIDTH, LENGTH

# First use the existing six-digit proof's two strict tests.
def early(h, banned):
    keep = tuple(d for d in range(10) if d not in banned)
    edges = transitions(h, keep)
    empty = [0]*3
    majority = 0
    for start in range(0,LENGTH,WIDTH):
        masks = []
        for t, seq in enumerate(short(h)):
            z = forced(seq[start:start+WIDTH], edges)
            if z is None:
                empty[t] += 1
                if empty[t] == 2:
                    return True
                z = -1
            masks.append(z)
        a,b,c = masks
        if (a&b)|(b&c)|(c&a):
            majority += 1
            if majority == 7:
                return True
    return False

@lru_cache(None)
def short(h):
    return [digits(2*h,r,LENGTH) for r in (9,36,63)]

def anchor_five(banned):
    # At offset zero the pair involving the two anchors is present.
    forced_masks = []
    for p in (1,4,7):
        states = {c:0 for c in range((p+50)//9+1)}
        for j in range(5,-6,-1):
            new = {}
            for c,mask in states.items():
                for u in range(int(j==0),2):
                    q,y = divmod(p+50*u+c,10)
                    if y not in banned:
                        new[q] = new.get(q,-1) & (mask | (u << (j+5)))
            states = new
        if not states:
            return True
        mask = -1
        for z in states.values():
            mask &= z
        forced_masks.append(mask & ~(1<<5))
    a,b,c = forced_masks
    return bool((a&b)|(a&c)|(b&c))

def monotone_four(banned):
    for p in (1,4,7):
        for i,j in [(0,1),(1,0)]:
            if all((p+32*i+(p+32*j+c)//10)%10 in banned
                   for c in range((p+32)//9+1)):
                return p,i,j
    raise AssertionError(banned)

# Exact integer binary splitting for atan(1/q) with an alternating tail.
def pi_integer(n):
    def atan(q,r):
        def split(lo,hi):
            if hi-lo == 1:
                P = Decimal(2*lo+1)
                Q = Decimal((2*lo+3)*q*q)
                return P,Q,Q
            mid = (lo+hi)//2
            p,Q,t = split(lo,mid)
            a,B,u = split(mid,hi)
            return p*a,Q*B,t*B+(-p*u if (mid-lo)%2 else p*u)
        p,Q,t = split(0,r)
        return (t*Decimal(10)**(n+16))//(Q*q)
    with localcontext() as ctx:
        ctx.Emax = 100000000
        ctx.Emin = -100000000
        ctx.prec = 24*(n+32)
        ctx.traps[Inexact] = True
        u = atan(5,n+20)
        v = atan(239,n//4+20)
        return 16*u-4*v

def four_words(n):
    with localcontext() as ctx:
        ctx.prec = n+100
        ctx.Emax = 100000000
        ctx.Emin = -100000000
        ctx.traps[Inexact] = True
        scale = Decimal(10)**(n+16)
        p = pi_integer(n)
        for h in (4,-4):
            seqs = []
            for t in (1,4,7):
                x = 18*h*p + (t+999)*scale
                den = 9*10**16
                # 40 units cover rounding and both omitted tails.
                lo,hi = [(x+e)//den for e in (-72*40,72*40)]
                assert lo == hi
                s = str(lo)[-n:]
                assert len(s)==n and s.isdigit()
                seqs.append([int(s[i:i+4]) for i in range(n-3)])
            yield h,list(zip(*seqs))

def pair_certificates(triples,banned):
    # For each of six offset pairs, store two masks of pairs:
    # at least one forced event, and at least two forced events.
    pairs = list(combinations(range(4),2))
    cache = {}
    def restrictions(d):
        if d in cache:
            return cache[d]
        at_least_one = at_least_two = 63
        for add,m1,m2 in codes:
            for c in range(5):
                if allowed[(d+add+c)%10000]:
                    at_least_one &= m1
                    at_least_two &= m2
                    break
            if not at_least_one:
                break
        cache[d] = at_least_one,at_least_two
        return cache[d]
    allowed = [all(int(x) not in banned for x in f'{d:04d}')
               for d in range(10000)]
    codes = [(32*sum(z*10**(3-i) for i,z in enumerate(v)),
              sum((v[i]|v[j])<<r for r,(i,j) in enumerate(pairs)),
              sum((v[i]&v[j])<<r for r,(i,j) in enumerate(pairs)))
             for v in product((0,1), repeat=4)]
    found = skip = 0
    for i,(x,y,z) in enumerate(triples):
        if i<skip:
            continue
        a,A = restrictions(x)
        b,B = restrictions(y)
        c,C = restrictions(z)
        if a&b&c or A&(b|c) or B&(a|c) or C&(a|b):
            skip = i+4
            found += 1
    return found

if __name__=="__main__":
    counts = Counter()
    todo = {4:[],-4:[]}
    for h in (1,2,4,5,-1,-2,-4,-5):
        for banned in combinations(range(10),3):
            if early(h,banned):
                counts['early']+=1
            elif abs(h)==5:
                assert anchor_five(banned)
                counts['anchor']+=1
            else:
                assert abs(h)==4
                monotone_four(banned)
                todo[h].append(banned)
                counts['saturation']+=1
    print(counts,flush=True)
    for h,triples in four_words(650000):
        for banned in todo[h]:
            count = pair_certificates(triples,banned)
            print(h,banned,count,flush=True)
            assert count>=1100
