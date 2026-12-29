# Differences and repeated tests below the Salikhov threshold

**Label** — proof sketch. Use cutoff precision on **[N,2N]** in
[grid length](20261229-grid-length.md). Write logs to base ten and put

    A=2ω=11.74054..., L=4 log e, U=2 log 4, r=L−U=0.53305...,
    K=2L−U=2.27023... .

A passing real x in [3,4] satisfies |x−r_n/g_n|≤C 10^(−ω n)
on this window with r_n in 8ℤ, using a fixed C large enough to
include π. There are 10^(rN+o(N)) different numerator lists.

## A separation between the lists

Let Z be any quotient of two bounded sums of terms

    α b 10^s,

with α from a fixed finite set in the real curve-period field,
s a signed integer O(N) and b rational of logarithmic height o(N).
Use only nonzero denominators. For any passing x,y on different
lists, uniformly with fixed bounds as above,

    |x−y−Z| ≥ 10^(−K N−o(N)).                                 (1)

Thus at depth (K+ε)N a family of candidate prefixes whose pairwise
differences have this form can give at most **one list**. The common
background need not be known. Within any one such family the passing
reals have diameter O(10^(−AN)) by the last row. Here are two applications.

* Among prefixes obtained from any one digit string by changing a
  bounded number of intervals of total length o(N), at most one list
  survives. This includes arbitrary two-letter choices in those intervals.
  One may also replace a bounded number of intervals by arbitrary
  periodic patterns of period o(N), provided the pairwise differences
  are of the stated form (for instance the locations are common).
* A passing center matching the prefix, including the integer part,
  of **any** permitted expression
  itself must be on the actual list, by taking y=π. This allows bounded
  circuits over fixed periods, subexponential rational literals and
  decimal shifts, even with exact divisions. In particular the moving
  Möbius centers from [changing columns](20261229-changing-columns.md) cannot supply a different list
  to this depth on the original grids.

The conclusion concerns the first digits through that depth, not a
claim at a single remote observation. No test on the actual list alone
for a fourth pair follows.

### Arithmetic of a difference

By grid length write each list as cR+d g with rational c,d. Then

    x=cπ+d+O(10^(−AN)),    |c|+|d|=O(1).

The boundedness follows by the first three rows as in that proof.
Write B for the odd gcd of Δ_ij there. The reduced odd denominator
of d divides B, with log B=LN+o(N), and v_2(d)≥4N−o(N) by
the same pair of rows used there. Also c has logarithmic height
o(N). Indeed cΔ_ij=det(r,g) is divisible by the odd part of D_N
at all odd primes, leaving denominator at most B/D_N^odd there,
and the two-adic loss is o(N) since some Δ_ij has valuation
−4N+o(N). Different lists have different d by the [dyadic gcd](20261229-dyadic-gcd.md).

Consequently any nonzero difference of translation parameters,
written p/q in lowest terms, has q odd and

    log q≤LN+o(N),  |p|≪q,  v_2(p)≥4N−o(N).

In particular v_5(p/q)≤(r/log 5)N+o(N), which is strictly smaller
than v_2(p/q) by a positive multiple of N. Since the slope difference
times π can be absorbed in Z, it suffices to prove (1) with x−y
replaced by p/q.

### Why the two primes matter

Write Z=X/Y. Use the monomial spaces and integer Subspace Theorem
of [reused coefficients](20261229-reused-coefficients.md). Here are details for the quotient
and a possible rational target. Suppose (1) failed by a fixed
exponential factor. Use the bounded list of generators g=b10^s
from both sums, treating all fixed α as scalars. Pass diagonally to
a subsequence as in that note, with every rational polynomial
relation on g,p,q either eventual or eventually absent and with
limiting log rates λ for the nonzero rational polynomial expressions
and the monomials. Work modulo eventual equality.

The sequences p,q are linearly independent over the rational function field
in g. Indeed any nonzero rational polynomial in g has v_2 and v_5
differing by o(N). Group its terms by the limiting rate of the
power of ten, passing to limits for the finitely many original
exponents divided by N. Each group is one power of ten times a
rational of logarithmic height o(N). Discard identically zero groups.
The lowest surviving group gives both valuations up to o(N),
since every higher group is separated by a positive multiple of N.
This property persists on taking quotients, contradicting the
displayed valuation gap for p/q.

Let V_l be the rational span of monomials of degree ≤l, with
monomial basis x_j and dimension h. Take l fixed large so the
dimension h' at l+1 satisfies h'/h≤1+δ, for any prescribed
δ>0, by polynomial growth. The coordinates p V_(l+1),q V_(l+1)
taken on monomial bases are rationally independent as sequences
by the preceding paragraph. Clear common denominators as in
[reused coefficients](20261229-reused-coefficients.md). With the primes 2,5 and infinity, the full
product on these coordinates costs at most

    (c_S(p)c_S(q))^h' 10^o(N),

where c_S removes all factors 2 and 5 from the absolute integer.

At infinity replace h of the p coordinates by the rows
x_j(pY−qX). They admit pivots p z_j with monomials z_j in the
chosen basis at l+1 satisfying λ(z_j)≥λ(x_j)+λ(Y).
Indeed order x_j by decreasing rate. The rows x_j Y through any
index k remain independent on columns of rate at least
λ(x_k)+λ(Y). Any nontrivial combination with fixed curve-period
coefficients has rate at least this threshold by the monomial rate
lemma (3) of reused-coefficients, first on the combination of x_j,
then by multiplication by Y. A dependence below this threshold
is impossible. That lemma gives the rate of Y after expansion on
a monomial basis as well. Choose the pivot columns successively
on the nested sets, as in the cited proof. For each replacement
the product ratio is at most

    |p/q−Z| (q/|p|) 10^o(N).

But c_S(p)c_S(q) q/|p| ≤ q² 2^(−4N+o(N)) ≤ 10^(KN+o(N)).
Taking δ sufficiently small makes the product exponentially small.
The resulting integer vectors have exponential height at most and
no rational dependence on any further infinite subsequence. This
contradicts the integer Subspace Theorem, proving (1).

## Testing repeatedly on a sparse sequence of windows

Let N_j increase to infinity. Consider **fixed** x passing for
every sufficiently large j, with onset depending on x. Put
R=limsup N_(j+1)/N_j. The following bounds do not require any
digit hypothesis.

1. For R<(A+U)/(2L)=3.72577... the only such point is π.
   Thus this already holds for the disjoint windows starting at 3^j.
2. For R<(A−K)/(2r)=8.88300... the set is contained in the
   rational span of π and at most one other real. In particular
   at starts 8^j it is countable.
3. For R<A/r=22.02490... it has Hausdorff dimension zero.
   Conversely for N_j=floor(R^j) with R>A/r and with a fixed
   positive slack in C above the actual error bound, its Hausdorff
   dimension is exactly (rR−A)/(A(R−1)).

For comparison, a fixed real curve period other than π cannot even
pass infinitely often, by (1) with that period minus π as target.

### Proof of 1 and 2

Write n=N_j, m=N_(j+1), with slopes c,c' and translations d,d'
respectively. Then

    (c−c')π + d−d' = O(10^(−An)).

For 1 the rational d−d' has denominator dividing D_m times an
integer of logarithmic height o(n), since D_n divides D_m and
the odd gcd quotients have this height. Its two-valuation is
at least 4n−o(n). If c−c' is nonzero, clearing the denominators
and using the two-coordinate integer Subspace Theorem for π
with the prime 2 costs at most

    10^(2Lm−Un−An+o(n)).

Indeed both integer coordinates have magnitude ≤10^(Lm+o(n)),
one is divisible by 2^(4n−o(n)), and the real difference costs
10^(Lm−An+o(n)). A fixed rational dependence is impossible as
the ratio tends to π. With c=c', the same denominator and valuation
bounds force d=d' by ordinary spacing. Hence the parameters stabilize
and d=0 since its two-valuation grows. Only the actual list remains.

For 2 put the translations on their common grids d=k S_n,
d'=k' S_m where S_n=2^v/B_n uses the odd gcd at n and the common
integer valuation lower bound v=4n−o(n). Thus |k|≤10^(rn+o(n))
and likewise at m. Take **any two** passing points x,y common
to both windows. Eliminate S_m by multiplying their two equations
by k'_y and k'_x and subtracting. With u_i=c_i−c'_i this gives

    (u_x k'_y−u_y k'_x)π+(k_x k'_y−k_y k'_x)S_n
                                    =O(10^(rm−An+o(n))).

Clear the small slope denominators and B_n. The two integer
coordinates have size at most 10^(Ln+rm+o(n)), with the rational
term divisible by 2^(4n−o(n)). The same theorem now costs
10^((K−A)n+2rm+o(n)), exponentially small. If the π coefficient
vanishes, direct spacing suffices again. Hence both displayed
coefficients vanish exactly. This is a finite two-window constraint
on the numerator lists, simultaneous for all common survivors.

If some fixed survivor x differs from π, its d is eventually nonzero,
since d=0 forces the actual list. For any other survivor y the
ratios k_y/k_x are therefore eventually one fixed rational t.
Now y−t x=(c_y−t c_x)π+O(10^(−An)). The rational coefficients
have logarithmic height o(n), so successive ones coincide by
spacing. This proves the rational span assertion.

### Proof of 3

Each list on a window starting at n lies in an interval of length
O(10^(−An)). In any parent interval at n, the number of possible
child lists at m is at most 10^o(m)(1+10^(rm−An)), by the
translation lattice for each of the subexponentially many slopes.
For the dimension-zero claim one may first thin the scales to have
growth bounded away from one and upper ratio still below A/r,
by choosing the first next scale above a fixed factor near one.
Multiply the counts, use geometric summation and take a countable
union over onsets. The same calculation for R>A/r gives the stated
dimension upper bound.

For the lower bound keep just centers π+k·8·4^(2n)/D_n with
closed radii c 10^(−An) for sufficiently small c. These intervals
pass by the slack and the signed estimate. Inside each parent
retain all children contained in it. Their centers have spacing
10^(−rm+o(m)), and each parent has 10^(rm−An+o(m)) children.
Start inside [3,4]. Give equal conditional mass to all children.
If d_*=(rR−A)/(A(R−1)), parent mass is 10^(−d_* A n+o(n)).
At an intermediate radius ρ between child and parent radii a ball
meets O(1+ρ/spacing) children and O(1) parents. Below spacing use
the child mass bound and above spacing interpolate linearly in log ρ
between the spacing and parent scales (at spacing the child mass
already suffices). This gives mass O_s(ρ^s) for every s<d_*,
proving the lower bound.
