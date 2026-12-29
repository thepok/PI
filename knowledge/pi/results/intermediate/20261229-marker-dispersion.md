# The seven-digit alternatives force dispersion of the markers

**Label** — proof sketch with an exact finite check. Assume one of the
seven-digit alternatives of [fixed phases](20261229-fixed-phases.md),
with its Sidon tail A. Put J=J(X) and let μ be uniform on A up to X.
The conclusions below hold for all sufficiently large X, uniformly
in the parameters. Write ||t|| for distance to the nearest integer.

* If 0<||t||≤1/13000, **every** arc of width min(1/10,8400||t||)
  misses at least 1% of the points ta counted with multiplicity.
  In particular the lifted construction in that note, with markers
  confined to [0,M] mod 10(M+10), M≤8400, cannot model these actual
  tests even after changing a vanishing fraction of the markers.
* For ||t||≥1/13000 every arc of width 1/10 misses at least 20%.
* Modulo **any** integer q≥8400, every six residues miss at least
  29% of the markers. For jump three, any 25 residues miss at least
  37%.

These restrictions use the joint additive structure of the forced
representations. They do not exclude every Sidon tail.

## Completing the matchings

Use the tests k,k+d of that note (d=1 or 2). In any subfamily R of r
tests let I be its multiset of 2r offsets with copies distinguished.
For every sufficiently late n≤X and each test choose a representation
n+i=a+b, a,b<n in A, using one of its two offsets. Prefer an
off-diagonal representation and enter both orders, or enter just
one order for a diagonal. The cited tests guarantee at most one
one-order loss per n across **all** tests. This remains true for
overlapping 31 tests because the exceptional diagonal is at k.

For each offset copy i, each a occurs at most once since n−b=a−i>0
determines (n,b). The same holds for b. The missing entries can be
filled arbitrarily to give a permutation a↦b for each i and to make n
have multiplicity exactly 2r overall. Thus in a uniform row of the
completed table, a and b are each uniform conditionally on i, and n is
uniform unconditionally. Only D_R≤J+O(1) of 2rJ rows need violate the
identity, and for disjoint subfamilies the **sum** of their D_R has
the same bound.

For any additive projection f and sets B,C in its target, write μ_f
for the projected measure and ν_f for the projection of uniform I.
Then

    μ_f(B)+μ_f(C) ≤ 1 + sup_z ν_f(z+B−C) + D_R/(2rJ).

Indeed if f(b)∈B and f(n)∈C, a valid row has f(i)∈f(a)+B−C,
and a,i are independent. In the residue claim take B=C the selected
residues. Their difference set has size at most 31 or 601 respectively.
Use all tests. The individual offsets have multiplicity at most two
for jump eight and one for jump three. The outside proportions are at
least (1−63/152)/2 and (1−602/2460)/2 respectively, up to o(1).

## Small frequencies, by comparing lifted means

By reflection suppose t=||t||. Assume all but η≤.01 of the mass is
in c+[0,W] mod 1, W=min(.1,8400t). Lift ta−c into [0,W] there and
assign value zero elsewhere, giving numbers z_a of mean Z. Take two
disjoint families, k≤2500 and k≥5900. Each has at least 19 tests.
In each family all but at most 3η+D_R/(2rJ) of the rows satisfy

    z_a+z_b−z_n = ti + C

for a **common** C in −c+Z_integers. Indeed the left sides belong to
[−W,2W] and 3W+8400t<1, so at most one integer lift occurs across
both families. There is at least one such row. Hence even on an
exceptional row the absolute error is at most 3W+8400t, by comparison
with that row. The mean left side is Z in each family. Subtracting the
two mean identities gives

    3398t ≤ (3W+8400t)(6η+1/38+O(1/J))
          ≤ 33600t (.06+1/38+O(1/J)),

impossible uniformly, even as t tends to zero.

## Remaining frequencies, integer certificate

Sample r=min(96,number of tests) tests at equally spaced list indices.
For 1/13000≤t≤1/2 round to j/Q, Q=131072. An arc of width .2
containing some ti gives an arc of width ≤.2+8400/(2Q)<1/4
containing the corresponding ji/Q, since all i are in [1,8400].
This arc fits in four consecutive bins of width 1/12. The integer
check below gives at most 7/12 occupancy. Apply the projection bound
with f(a)=ta mod 1 and B=C the proposed arc of width .1. Since r≥76
the missing mass is at least (1−7/12−1/152)/2−o(1)>.20.

Run `python workflows/experiments/pi_marker_dispersion.py` with NumPy and assertions enabled. The inputs are the certified digits from `pi_fixed_phases.py`.
