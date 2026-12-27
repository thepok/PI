"""Translated progressions in rounded labels from a short interval of starts."""
from pathlib import Path
import sys


def progression_test(data, n, q):
    places = len(str(4*q))
    scale = 10**places
    count = (q+3)//4
    if n+count+places>len(data):
        raise ValueError("insufficient input digits")
    labels = {(q*int(data[i:i+places])+scale//2)//scale % q
              for i in range(n, n+count)}
    raw = bytearray((q+7)//8)
    for a in labels:
        raw[a//8] |= 1 << (a%8)
    mask = int.from_bytes(raw, "little")
    assert mask.bit_count() == len(labels) < q
    tally = []
    for u in range(1, q, 9):
        x = mask
        s = 0
        # Intersect A, A-u, ..., A-(s-1)u, never expanding labels.
        while x:
            if len(tally) == s:
                tally.append(0)
            tally[s] += 1
            s += 1
            x = mask & ((x >> u) | (x << (q-u)))
    score, length, good = max((s*v, s, v) for s,v in enumerate(tally, 1))
    return len(labels), length, good, score/(q//9)


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes().strip()
    if not (data.startswith(b"14159265") and data.isdigit()):
        raise ValueError("expected fractional pi digits")
    control = b"".join(b"12" if i.bit_count()%2 else b"11"
                       for i in range(len(data)//2))
    print("q   pi occupancy,length,good,score   control occupancy,length,good,score")
    for a in range(5, 12):
        q = 3**a
        print(q, *progression_test(data, 1<<21, q),
              *progression_test(control, 1<<21, q), flush=True)
