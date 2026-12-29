"""Fixed phases in the decimal square. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, permutations
from pi_sidon_square import digits


def check_graph(D, p, F):
    """Prune to cycles and check one of two local rules."""
    edges = [(x, (x+p+D*z)//10, z)
             for x in range(-int(p == 0), (D+8)//9+1)
             for z in (0, 1) if str((x+p+D*z)%10) not in F]
    reach = {(x, y) for x, y, z in edges}
    while True:
        new = reach | {(x, b) for x, y in reach for a, b in reach if y == a}
        if new == reach:
            break
        reach = new
    core = [(x, y, z) for x, y, z in edges if (y, x) in reach]
    zero = [(x, y) for x, y, z in core if not z]
    one = [(x, y) for x, y, z in core if z]
    if not any(a == d and (x, c) in reach and (c, x) in reach
               for x, y in one for c, a in zero for d, b in zero):
        return 1
    assert not any(a == x and b == y for x, y in one
                   for c, a in zero for b, d in zero)
    return 2


remaining = {
    (3, 0): {"259", "269", "369"},
    (3, 1): {"036", "037", "047"},
    (3, 4): {"037", "158"},
    (3, 7): {"036", "148"},
    (8, 0): {"369"},
}


def double_tests(h, dec, F):
    """Count offset tests defeated only by specific diagonals."""
    if abs(h) == 3:
        chosen = []
        for i in range(len(dec)-1):
            if chosen and i <= chosen[-1]+1:
                continue
            if dec[i] in F and 2 <= dec[i+1] <= 7:
                chosen.append(i)
        return len(chosen)
    assert abs(h) == 8 and F == (3, 6, 9)
    from itertools import product
    for ds in ((3, 1, d) for d in range(10)):
        for v in product(range(3), repeat=3):
            if v.count(1) > 1:
                continue
            for carry in range(16):
                for d, s in reversed(list(zip(ds, v))):
                    carry, digit = divmod(d+64*s+carry, 10)
                    if digit in F:
                        break
                else:
                    assert v[0]+v[2] >= 2 or (v[0], v[2]) == (1, 0)
    return sum(dec[i:i+2] == (3, 1) for i in range(len(dec)-2))


def event(D, F, word):
    """Either a singleton must be occupied or a triple must have >=2."""
    B=(D+8)//9
    E=[[(x,(d+D*z+x)//10,z) for x in range(B+1) for z in (0,1)
         if (d+D*z+x)%10 not in F] for d in range(10)]
    # Carries extendible to the beginning of the word.
    before=[set(range(B+1))]
    for d in word:
        before.append({x for x,y,z in E[d] if y in before[-1]})
    # Bits common to all surviving suffix paths at a given carry.
    bit={x:0 for x in range(B+1)}
    edges=[0]*len(word)
    for i in reversed(range(len(word))):
        nxt={}
        forced=-1
        for x,y,z in E[word[i]]:
            if x not in bit or y not in before[i]: continue
            if z==0: forced &= bit[x]
            nxt[y]=nxt.get(y,-1) & (bit[x] | (z<<i))
        bit=nxt
        if forced==-1: return 1
        edges[i]=forced
        while forced:
            j=(forced&-forced).bit_length()-1
            if edges[i] & edges[j]: return 3
            forced &= forced-1
    return 0


def saturation(D, F, word):
    """Find one mandatory slot or two jointly, allowing one diagonal."""
    B = (D + 8) // 9
    E = [[(x, (d + D//2 * z + x)//10, z)
          for x in range(B+1) for z in range(3)
          if (d + D//2 * z + x) % 10 not in F] for d in range(10)]
    # For each carry, minimum number of diagonals in the prefix.
    before = [{x: 0 for x in range(B+1)}]
    for d in word:
        b = {}
        for x, y, z in E[d]:
            cost = before[-1].get(y, 2) + (z == 1)
            if cost <= 1:
                b[x] = min(b.get(x, 2), cost)
        before.append(b)
    # After an offset with z < 2, which later offsets always have z = 2?
    bit = {(x, 0): 0 for x in range(B+1)}
    for i in reversed(range(len(word))):
        nxt = {}
        forced = -1
        single = True
        for x, y, z in E[word[i]]:
            for used in range(2):
                new = used + (z == 1)
                if (x, used) not in bit or new + before[i].get(y, 2) > 1:
                    continue
                mask = bit[x, used]
                if z != 2:
                    forced &= mask
                if z == 0:
                    single = False
                nxt[y, new] = nxt.get((y, new), -1) & (mask | ((z == 2) << i))
        if single or forced:
            return True
        bit = nxt
    return False


def classify(D, F, dec):
    count = 0
    for i in range(0, len(dec), 100):
        if event(D, F, dec[i:i+100]):
            count += 1
            if count == 5:
                return "strict"
    if saturation(D, F, dec):
        return "saturation"
    return "residual"


def check_seven():
    """Weighted offset certificates for the missing digits 1,4,7."""
    # One-based start, unscaled weights, multiplier, minima with 0 or 1 diagonal.
    tests = {
        7: [(489, "200020200002221011", 2, 16, 10),
            (2780, "202101001", 3, 8, 4),
            (4136, "2022111", 3, 10, 6),
            (4374, "201200011", 3, 8, 4),
            (4548, "2000002010011", 3, 8, 4)],
        -7: [(703, "20210011", 15, 8, 4),
             (3824, "2000221211", 12, 12, 7),
             (4955, "2000202120011", 12, 12, 7),
             (5286, "20220021011", 10, 12, 6),
             (6459, "2021011", 15, 8, 4)],
    }
    for h, blocks in tests.items():
        dec = digits(2*h, 0, 8400)
        end = supply = demand = loss = 0
        for start, word, scale, m0, m1 in blocks:
            assert start > end
            end = start + len(word) - 1
            assert end <= len(dec)
            weights = list(map(int, word))
            cost = {(x, 0): 0 for x in range(12)}
            for d, w in reversed(list(zip(dec[start-1:end], weights))):
                prev = {}
                for (x, used), price in cost.items():
                    for s in (0, 1, 2):
                        y, digit = divmod(d + x + 49*s, 10)
                        count = used + (s == 1)
                        if count > 1 or digit in (1, 4, 7):
                            continue
                        k = (y, count)
                        value = price + w*s
                        prev[k] = min(prev.get(k, value), value)
                cost = prev
            assert tuple(min(v for (_, a), v in cost.items() if a == i)
                         for i in (0, 1)) == (m0, m1)
            supply += scale * sum(weights)
            demand += scale * m0
            loss = max(loss, scale * (m0 - m1))
        assert (supply, demand, loss) == ((120, 134, 12) if h == 7
                                          else (584, 648, 60))
        assert demand - loss > supply


F = {3, 6, 9}
states = {(0,1,12,14), (0,1,13,14), (1,2,13,15), (1,2,13,14),
          (0,2,13,14), (0,1,14,15), (0,2,13,15)}


def next_states(s, d):
    for z in set(permutations((0,0,2,2))):
        y = [e+d+64*b for e,b in zip(s,z)]
        if all(a%10 not in F for a in y):
            yield tuple(sorted(a//10 for a in y))


def minimum(s,d):
    return sum(min(z for z in (0,1,2) if (e+d+64*z)%10 not in F)
               for e in s)


def four_paths():
    for s in states:
        for d in range(10):
            assert states.intersection(next_states(s,d))
            assert minimum(s,d) <= 3


def diagonal_test():
    for h, first in ((8, 51), (-8, 175)):
        dec = digits(2*h, 0, 8400)
        assert next(i+1 for i in range(len(dec)-1) if dec[i:i+2] == (3, 1)) == first
    paths = {(c, ()) for c in range(-1, 16)}
    for j in range(4, -5, -1):
        paths = {((c + v)//10, w+(v,)) for c,w in paths
                 for v in ((64,) if j==0 else (0,128))
                 if (c + v)%10 not in F}
    assert paths
    for c,w in paths:
        assert w[2:4]==(128,128) or w[5:7]==(128,128)


def run():
    diagonal_test()
    four_paths()
    check_seven()
    for D, tests in ((98, ("8", "9")), (128, ("1", "8", "24", "29")),
                     (162, ("1", "2", "67", "68", "36"))):
        print("graph", D, [(f, check_graph(D, 0, f)) for f in tests])
    cyclic = {"".join(map(str, sorted((i+3*j)%10 for j in range(3))))
              for i in range(10)}
    for a in range(1, 10):
        for h in (a, -a):
            for p in ((0, 1, 4, 7) if a in (3, 6) else (0,)):
                dec = digits(2*h, 9*p, 8400)
                k = 1 if a in (1, 2, 5) else 3
                counts = Counter()
                left = {}
                for F in combinations(range(10), k):
                    f = "".join(map(str, F))
                    if a in (3, 7, 8, 9) and f in cyclic:
                        if p in F:
                            mode = "background"
                        elif a == 7 and f == "147":
                            mode = "weighted"
                        elif f in remaining.get((a, p), set()):
                            mode = "open"
                            left[f] = double_tests(h, dec, F)
                            assert left[f] >= (1230 if a == 3 else 76)
                        else:
                            mode = "graph " + str(check_graph(2*a*a, p, f))
                    else:
                        mode = classify(2*a*a, F, dec)
                        assert mode != "residual", (h, p, F)
                    counts[mode] += 1
                assert set(left) == remaining.get((a, p), set())
                print(h, p, dict(counts), left, flush=True)


if __name__ == "__main__":
    run()
