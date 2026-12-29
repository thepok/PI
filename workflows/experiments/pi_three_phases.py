"""Three phases and three omitted digits.  Standalone except for the
two existing finite-check modules in workflows/experiments. Python 3.10+."""

from functools import lru_cache
from itertools import combinations
from collections import Counter
from pi_marker_alphabets import digits, transitions, forced, WIDTH, LENGTH

# First use the existing seven-digit proof's two strict tests.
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

def pair_certificates(h, banned):
    # For each of the 15 choices of two offsets, track the tests
    # "at least one is occupied" and "both are occupied".
    bits = [[int(j in pair) << i for i, pair in enumerate(combinations(range(6), 2))]
            for j in range(6)]
    hits = list(map(sum, bits))
    full = (1 << 15) - 1
    edges = [[[(q, z) for z in (0, 1)
               for q, d in [divmod(t + c + 32*z, 10)] if d not in banned]
              for c in range(5)] for t in range(10)]

    @lru_cache(None)
    def masks(word):
        # Intersection over paths for each possible carry.
        paths = {c: (0, full) for c in range(5)}
        for j in reversed(range(6)):
            nxt = {}
            for c, (one, two) in paths.items():
                for q, z in edges[word[j]][c]:
                    a, b = nxt.get(q, (full, full))
                    if z:
                        nxt[q] = a & (one | hits[j]), b & two
                    else:
                        nxt[q] = a & one, b & two & ~hits[j]
            paths = nxt
        a = b = full
        for one, two in paths.values():
            a &= one
            b &= two
        return a, b

    count = skip = 0
    for i in range(LENGTH-5):
        if i < skip:
            continue
        (a, x), (b, y), (c, z) = (masks(seq[i:i+6]) for seq in short(h))
        if (a&b&c) | (x&(b|c)) | (y&(a|c)) | (z&(a|b)):
            count += 1
            skip = i+6
    return count


if __name__=="__main__":
    counts = Counter()
    witnesses = []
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
                hits = pair_certificates(h,banned)
                witnesses.append((hits,h,banned))
                counts['saturation']+=1
    print(counts,min(witnesses))
    assert min(witnesses)[0]>=37
