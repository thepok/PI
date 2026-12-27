"""Exact borrow-state obstruction to covering a particular pair of differences."""
from itertools import combinations, product

targets = tuple(zip(map(int, "310818380"), map(int, "689155529")))
borrows = set(product(range(2), repeat=2))
menus = {(0, *digits): borrows for digits in combinations(range(1, 10), 4)}
counts = []
for e, f in targets:
    next_menus = {}
    for alphabet, states in menus.items():
        successors = {
            (v-u+10*a-e, w-u+10*b-f)
            for a, b in states
            for u, v, w in product(alphabet, repeat=3)
        } & borrows
        if successors:
            next_menus[alphabet] = successors
    menus = next_menus
    counts.append(len(menus))
print(counts)
if menus:
    raise ArithmeticError("the pair of targets did not exclude all menus")
