# A fixed target for three recurrent decimal digits

Status of the reduction: `proof sketch`, with a finite integer check below.
The proposed π input is a `conjecture`. No new occurrence theorem for π is claimed.

## Smaller target

Show that at least three distinct decimal digits occur infinitely often in π.
The repository already proves [two recurrent digits](../../../../TheoryLib/PiDigits/T13PiDigitsTwoRecurrentDigits.lean).
A sufficient input is **R3-9PI**: arbitrarily late decimal shifts of 9π
have fractional part in (109/1000, 180/1000). In particular, it suffices to
show that the single block `15` occurs infinitely often in 9π.

## Reduction

If at most two digits recur in π, then beyond some cutoff every digit is
in some pair {a,b} with a < b. Put h = b−a. For every sufficiently large n,
the fractional part of 10^nπ has the form a/9 + h c_n/9, where all decimal
digits of c_n belong to {0,9}. Hence the fractional part of 9·10^nπ equals
the fractional part of h c_n.

The first three digits of c_n place it in [p/1000,(p+1)/1000] for
p in {0, 9, 90, 99, 900, 909, 990, 999}. For each h=1,…,9 these
intervals, multiplied by h and reduced modulo 1, all miss the open
interval (109/1000, 180/1000). The complete finite check, in integer
arithmetic (j is a possible integer part), is:

```python
prefixes = (0, 9, 90, 99, 900, 909, 990, 999)
assert all(
    h * (p + 1) <= 1000 * j + 109 or h * p >= 1000 * j + 180
    for h in range(1, 10)
    for p in prefixes
    for j in range(10)
)
```

An arbitrarily late hit contradicts the purported two-digit tail. The
calculation checks the exclusion intervals, not a single digit of π.

## Research stop rule

Do not use the [finite-prime Ridout bounds alone](../negative/20261213-ridout-decimal-separator.md):
the same packing proof applies to a Cantor measure on any two allowed
digits, and keeps any chosen finite prefix. In particular a finite search
for hits cannot establish R3-9PI. Continue only with a π-specific input
that gives a certified late hit in the stated interval for every starting
cutoff, or with a different restriction on all two-digit tails.

## Why a bounded multiplier is not enough

For the same interval J = (109/1000, 180/1000), the sharp universal
adaptive bound is 82: every irrational x has **some fixed** m ≤ 82
with arbitrarily late hits of {m·10^n·x} in J. There are irrationals
for which **all** m ≤ 81 miss J at every shift. This is a `proof sketch`
with a reproduced exact integer check, not a Lean theorem.
[Mahler (1973)](https://doi.org/10.1017/S000497270004243X) supplies the
qualitative precedent for prescribed digit words, not this threshold.

- **Lower certificate.** Put K = [404/405, 1]. Prefixing either
  9989 or 9998 sends K strictly into K, with disjoint images.
  For each nonempty suffix U of either block, let p = 10^length(U),
  keeping U's length even if it has leading zeros. Each
  m(U+K)/p misses every (j+109/1000, j+180/1000) for 1 ≤ m ≤ 81
  and 0 ≤ j ≤ m. This is 648 interval checks by cross-multiplication.
  Each shift of an infinite concatenation starts at one of these
  suffixes and then another concatenation in K. The resulting Cantor
  set contains uncountably many irrationals, all with only digits
  8 and 9, both recurrent.
- **Upper certificate.** For M = 82, use denominator
  D = 1000·lcm(1,…,M). Merge the hole intervals with endpoints
  (1000k+109)/(1000m), (1000k+180)/(1000m) for 1 ≤ m ≤ M and
  0 ≤ k < m. Partition [0,1] at their endpoints and the tenths,
  closing the endpoint numerators forward under z ↦ 10z mod D.
  There are 354 open atoms. Retain the 51 atoms outside the holes.
  From (a,b), in integer numerator units with d = floor(10a/D),
  draw an edge to every retained atom contained in
  (10a−dD, 10b−dD). There are 99 edges. For each vertex, at most
  one of its outgoing neighbors can reach it again. Thus any
  infinite surviving path eventually follows a cycle. The first
  digit is constant on each atom, so surviving forever forces
  eventually periodic digits. All endpoints are rational, hence
  irrelevant for irrational orbits. If every m ≤ 82 hit only
  finitely often, an irrational orbit would survive after the
  last hit, a contradiction.

This result does not select m = 9 for π. Reopen this approach only with
a π-specific mechanism selecting that multiplier, or a new estimate
directly ruling out every two-digit π tail.
