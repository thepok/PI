# A lower bound for the third most frequent decimal pair of π

Status: `proof sketch`, derived from [Yu's Ridout theorem, v1, Lemma 5.1](https://arxiv.org/html/2612.11441v1#S5.SS2).
Not formalized here. No claim of literature priority.

## Frequency bound

Among the first N decimal starting positions of π, the third-largest
two-digit word count grows faster than log N. More generally, for each
fixed base b ≥ 2 and length k ≥ 1, the (k+1)st-largest length-k count
divided by log N tends to infinity. Starts may overlap and words may
begin with zero. Even in each interval of starts [N, 2N) the (k+1)st
count tends to infinity. This does not identify a prescribed word or
prove that three individual digits recur; the leading words may change
with N.

## Periodic stretches are short

For a fixed set S of s allowed k-words, put an edge from one word to
another if the first word's (k−1)-suffix matches the second's prefix.
A path encodes a digit string whose successive k-words are its vertices.
Suppose no vertex has two outgoing edges within its own strongly connected
component. Then each cyclic component is a simple directed cycle.

This condition always holds when s ≤ k. Otherwise two internal edges
at some vertex would give two distinct first-return loops at that
vertex, beginning with different edges. Arbitrary concatenations give
uncountably many paths, and distinct paths encode distinct streams.
But each stream would have at most k distinct k-words, so the one-sided
Morse–Hedlund theorem would make every stream eventually periodic.
There are only countably many such streams.

With starts in [N,2N), define f(N) as the maximum of zero and L−p
over equal factors of length L whose starts in that window are p apart,
with 1 ≤ p ≤ s. Yu's Lemma 5.1 gives f(N) = o(N), uniformly over these
starts. Every run of M consecutive starts in S has a component segment
of length m ≥ M/s, because a walk cannot return to a component it has
left. If m > s, this segment follows a simple cycle of period p ≤ s.
Taking first digits of the vertices gives equal factors of length
m−p, so m ≤ 2p+f(N). If m ≤ s the same upper bound with s in place
of p holds trivially. Hence M ≤ s(2s+f(N)) =: K(N) = o(N).

Let E be the number of starts outside S in [N,2N). They cut the other
starts into at most E+1 runs, giving N−E ≤ (E+1)K(N). Thus E tends to
infinity. For s ≤ k, use p ≤ k and the same bound with s replaced by
k to make this uniform in S (empty S is trivial). Summing over
complete dyadic intervals in the first N starts gives an outside-S
count that is ω(log N), by averaging the diverging per-window bounds.
At each N choose S to be the k most frequent words. The outside count
is at most (b^k−k) times the next-largest count. The same choice within
each single window establishes the claimed local bound.

## Where the argument stops

If some component branches internally, choose first-return loops A
and B starting with different edges. The closed walks AB and BA
have equal length d. Their respective length-d digit blocks (the
first digits along the walks before the terminal vertex) differ:
both walks extend by the same starting vertex's k−1 leading digits,
and that extension lets one reconstruct every vertex of the walk.
Independent concatenation of the two blocks therefore gives a
positive-dimensional uniform self-similar measure on a base-b
grid, with every k-word in S. The [packing separator](../negative/20261213-ridout-decimal-separator.md#a-target-word-separator)
applies to this Ahlfors-regular measure after adding the integer
part 3; almost every point satisfies all the finite-prime Ridout
bounds and has no starts outside S.

In particular, choose the k+1 binary k-words with at most one 1.
The code blocks 0^k and 10^(k−1) (a 1 followed by k−1 zeros) stay
in this language. Hence Ridout alone cannot force an eventual
nonzero (k+2)nd count, when that rank exists. For k=2, a two-digit
alphabet can therefore supply three recurrent pairs without
supplying three recurrent digits. A prescribed block still needs
information selecting that block.

## Recurrence after forgetting which digit changed

The same arithmetic input also constrains the **change masks** of any
hypothetical two-digit tail of π. In that tail, write c_i=0 if d_i=d_(i+1)
and c_i=1 otherwise. For each k≥1 the (k+1)st-largest count of length-k
mask words in the first N tail starts is ω(log N); the same rank tends
to infinity in each [N,2N) window. In particular at least three of
`00,01,10,11` must recur in the mask. This is a restriction on a
two-digit tail, not an exclusion of all such tails.

**Separation even after swapping the two digits.** Let b be the
base and let the two digits be a and A. Equal k-bit masks at i and i+s
mean the two underlying digit blocks of length L=k+1 agree, or match
after swapping a and A throughout. This follows by propagating the
initial match or mismatch across each shared mask bit. Thus on the
matched blocks d_(i+s+j)=σ d_(i+j)+c, with (σ,c)=(1,0) or (−1,a+A).
Write x_i={b^iπ}. The block relation gives
`|x_(i+s)−σ x_i−c/(b−1)| ≤ 2 b^(−L)` by summing the first L digits
and bounding the two remaining tails and the truncated constant.
Consequently q=(b−1)b^i(b^s−σ) is a positive integer divisible by b^i
and |qπ−p|≤2(b−1)b^(−L) for some integer p. The same denominator
estimate from [Yu, (5.1)](https://arxiv.org/html/2612.11441v1#S5.SS2)
gives L≤s+η(i+s) for every η>0 and sufficiently large i+s (choose a
smaller exponent first to absorb fixed factors). No fixed pair of
starts can have arbitrarily long mask matches: the q is fixed for
whichever of the two relations holds and π is irrational. This
recovers the uniform o(N) separation used above, now for mask words.
Applying the overlap-graph proof to the binary mask alphabet proves
the rank bound. No numerical digit sample enters this deduction.

**Stop rule.** Concatenate independent blocks aa and AA in a two-digit
tail. The mask can only change across block boundaries, so it avoids
`11` but the underlying base-b grid Cantor measure is Ahlfors regular
and satisfies all the finite-prime Ridout bounds almost everywhere,
by the same packing argument. Thus these inputs do not force four
recurrent mask pairs. This also separates the rank bound from a
π-specific obstruction to all two-digit tails.

## A sharp fixed comparison: π and 17π

Status: `proof sketch` with an exact finite certificate. For every
irrational real x, **at least one of x and 17x has three recurring
decimal digits**. No smaller positive integer can replace 17. This
does not identify which stream has the third recurring digit.

For an integer m≥1 and zero-based shift i, set c_i=floor(m·{10^i x}).
If a_i and b_i are the next fractional digits of x and mx, then
`10 c_i + b_i = m a_i + c_(i+1)`, with carries in {0,…,m−1}.
Given two allowed digits in each stream, keep every labelled edge
of this identity on the carry states. If both expansions eventually
use at most two digits, they give an infinite path in one of these
graphs. The following self-contained exact check shows that every
cyclic strongly connected component at m=17 is a simple directed
cycle, including edge multiplicity. An infinite path therefore
eventually cycles, contradicting irrationality of x.

```python
from collections import Counter
from itertools import combinations

hist = Counter()
for A in combinations(range(10), 2):
    for B in combinations(range(10), 2):
        E = [[] for _ in range(17)]
        for right in range(17):
            for a in A:
                left, b = divmod(17*a + right, 10)
                if b in B:
                    E[left].append(right)  # Keep parallel edges.
        R = [{i, *row} for i, row in enumerate(E)]
        for k in range(17):
            for row in R:
                if k in row:
                    row.update(R[k])
        hist.update(sum(i in R[j] for j in row) for i, row in enumerate(E))
assert hist == {0: 33429, 1: 996}
```

For m=1,…,9, concatenate single digits 0 and 1 according to an
aperiodic sequence; the multiplied digits are 0 and m. For
m=10,…,16, concatenate all-zero blocks and, respectively, the
blocks shown below in a non-eventually-periodic order. Each product
fits the same width, including leading zeros, so there is no carry
between blocks. Both streams use at most two digits.

| m | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|
| Input block | 01 | 01 | 05 | 0077 | 05 | 02 | 05 |
| Product block | 10 | 11 | 60 | 1001 | 70 | 30 | 80 |

**Quantitative consequence for π.** Let C₃(z;I) be the third-largest
single-digit count in positions I of z's fractional expansion. Then
`max(C₃(π;[0,N)), C₃(17π;[0,N))) = ω(log N)`; the same maximum in
every window [N,2N) tends to infinity. Indeed a stretch of positions
with both digits allowed crosses at most 16 component-changing
edges. Inside each component, an internal run of t>p edges on a
cycle of period p≤17 gives two equal π factors of length t−p at
distance p. Yu's Lemma 5.1 gives t≤2p+o(N) uniformly in [N,2N).
Thus the whole stretch has length at most K(N)=o(N), uniformly
over the two choices of alphabets. If E is the number of violating
positions, N−E≤(E+1)K(N), so E tends to infinity. Summing this
uniform bound over complete dyadic intervals gives E=ω(log N)
in [0,N). In either interval select the two most frequent digits
from each stream: E is at most 8(C₃(π;I)+C₃(17π;I)).

For each m<17 the two input blocks above also generate an
Ahlfors-regular base-10 grid Cantor measure. The [Ridout packing
separator](../negative/20261213-ridout-decimal-separator.md#a-target-word-separator)
therefore gives irrational examples satisfying all finite-prime
Ridout bounds for which both third counts vanish. In this sense
those arithmetic bounds do not reduce the universal comparator.

The quantitative input is specific to π, but it does not select
the π branch, a prescribed digit, or a positive density. Searching
for more comparators does not address that missing selection.

## Reciprocal and affine images

`Proof sketch` from Yu's two-sided bound (1.1). For rational u≠0 and
r, the frequency bound above holds for both z=uπ+r and z=u/π+r,
in every integer base: the (k+1)st-largest length-k count is ω(log N)
and tends to infinity in each [N,2N) window. In particular it applies
to the decimal expansion of 1/π, with no assertion about a prescribed
digit. These are individual bounds, not a joint digit-distribution
claim for π and its reciprocal.

Write u=A/C, r=B/C with integers A≠0, B and C>0. To bound a rational
approximation p/q to z, only p/q in a small fixed neighborhood of z
need be considered: outside it the desired lower bound tends to zero
because s_D(q)≤q. In the affine case invert to
(Cp−Bq)/(Aq); its denominator, before reduction and after choosing
the sign, is |A|q. In the reciprocal case invert to
Aq/(Cp−Bq). The absolute denominator is comparable to q since
Cp/q−B approaches Cz−B≠0. The inverse maps are Lipschitz on the
chosen neighborhood. Use Yu's denominator-prime bound in the first
case, but his **numerator-prime** bound in the second: the supported
prime part of the numerator |A|q is at least s_D(q). The statement
allows unreduced fractions, so no support is lost to cancellation.
In either case, applying (1.1) with exponent ε/2 and absorbing fixed
constants for large q gives |z−p/q|>s_D(q)/q^(2+ε).
The proof of Lemma 5.1 now works for z in place of π, and the same
overlap-graph argument gives the stated counts.

**Scope check.** All these individual conclusions hold equally for
a two-digit replacement x satisfying the [finite-prime
separator](../negative/20261213-ridout-decimal-separator.md).
Thus even having the bounds for every rational affine image of x
and of 1/x does not rule out a two-digit tail of x. The reciprocal
step in this proof uses numerator control; a denominator-only
bound on π would not justify that step.

## How short can a periodic model of a π prefix be?

Status: `proof sketch`, from Yu's factor-separation results. For a
fixed base b, let C(N) be the least s+p for a digit stream with
preperiod s≥0 and period p≥1 that matches the first N fractional
digits of π. This is a symbolic prefix model; it does not assert that
the true expansion ever becomes periodic. Then
`liminf C(N)/N ≥ 1/2` and `limsup C(N)/N ≥ 2/3`.

For the first bound, write j=s+p for a minimizing model. One can
always take j≤N for N≥1. Positions s and j in the π prefix agree
for length N−j. By [Yu, Lemma 5.1](https://arxiv.org/html/2612.11441v1#S5.SS2),
N−j≤p+ηj for every η>0 and sufficiently large j, hence
N≤(2+η)j. Here j tends to infinity: finitely many models of bounded
cost cannot match arbitrarily long prefixes of an irrational stream.

The second bound uses an exact identity. For any digit stream, let
r(k) be the first start where a length-k factor repeats an earlier
one. Then **C(r(k)+k)=r(k)** for that stream. Indeed, take matching
starts i<j=r(k) and repeat the segment from i through j−1 forever
after the first i symbols. The two matching factors make this
model agree through position j+k−1, even if they overlap: for
each position t in [j,j+k), its digit is the digit at t−(j−i),
which is already matched at the earlier position. Conversely a
model of cost j'<j matching the same prefix would give a repeated
length-k factor by start j', contradicting minimality. By
[Yu, Theorem 1.3](https://arxiv.org/html/2612.11441v1#S5.SS3),
limsup r(k)/k≥2 for π, giving the asserted 2/3 subsequential bound.

This constrains periodic compression of π, not its alphabet.
The Ridout separator already supplies two-digit tails with the
same arithmetic input; a poor fit by periodic models is not
evidence for a third recurrent digit.


## Prime-supported parts of macroscopic digit blocks (2026-12-24)

Status: `proof sketch`, an actual-π arithmetic consequence of the
[independently checked curve-period subspace theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace).
This constrains integer values of blocks, not their frequencies.

Fix an integer base $b\ge2$, a finite prime set $S$, and $C>0$.
For positions $m\ge0$ and length $L\ge1$ put
$$
D_{m,L}=\lfloor b^{m+L}\pi\rfloor-b^L\lfloor b^m\pi\rfloor,
\qquad s_S(d)=\prod_{\ell\in S}\ell^{v_\ell(d)}\quad(d>0).
$$
Thus $D_{m,L}$ is the integer value of the next $L$ digits after
position $m$, including any leading zeros. Uniformly for $0\le m\le CL$,
as $L\to\infty$,
$$
\log_b D_{m,L}=L-o(L),
\qquad
\log_b s_S(D_{m,L})=o(L).
$$
In particular all sufficiently long such blocks are nonzero and
their greatest prime factor tends to infinity, uniformly in $m$.
The smooth part cannot consume a fixed positive proportion of the
logarithmic size of the block. The claim is not uniform over prime
sets growing with $L$ or over starts much larger than $L$.

**Proof.** By [Yu, fixed-base exponent one](https://arxiv.org/abs/2612.06532v1),
$\{b^m\pi\}>b^{-\eta m}$ for every $\eta>0$ and sufficiently
large $m$. The finitely many smaller $m$ have strictly positive
fractional parts, since π is irrational. Consequently
$D_{m,L}=\lfloor b^L\{b^m\pi\}\rfloor$ has
$\log_b D_{m,L}=L-o(L)$ uniformly for $m\le CL$.

Suppose along a sequence $L\to\infty$ that $s_S(D_{m,L})\ge b^{\varepsilon L}$
for some $\varepsilon>0$. Write
$q=b^{m+L}$, $r=b^L\lfloor b^m\pi\rfloor$, $d=D_{m,L}$.
Use OpenAI's exact
[`integer_subspace` statement](https://github.com/openai/math/blob/0a7d702ba75d/lean/ComparatorChallenges/CurvePeriodSubspace.lean)
with integer vector $(q,r,d)$, independent infinity forms
$\pi q-r-d,q,d$, and identity forms at every prime in $S\cup\{\ell:\ell\mid b\}$.
The real coefficients are in the curve-period field
($2\pi i=\oint dz/z$). The product of infinite-place values is
at most $qd$ because $\pi q-r-d\in[0,1)$.
At the finite places the product is at most
$b^{-(m+L)}b^{-L}/s_S(d)$, since $q$ and the factor $b^L$ of $r$
are supported on the base primes. The full product is therefore
at most $1/s_S(d)\le b^{-\varepsilon L}$.
The vector norm is comparable to $q\le b^{(C+1)L}$.
The subspace theorem with exponent $\varepsilon/[2(C+1)]$
puts all sufficiently large exceptional vectors into finitely
many proper rational subspaces.

If $m$ is unbounded, take a subsequence with $m\to\infty$
in one such subspace. This gives a fixed nonzero rational relation
$u q+v r+w d=0$. Divide by $q$: since $r/q\to\pi$ and
$0<d/q<b^{-m}$, we obtain $u+v\pi=0$, hence $u=v=0$.
The resulting $wd=0$ contradicts $d>0$.
If instead $m$ is bounded, pass to a fixed $m$ and apply the
two-dimensional version to $(b^L,d)$, infinity forms
$\xi b^L-d,b^L$ with $\xi=\{b^m\pi\}$ a fixed irrational curve
period, and the same finite identity forms. Again the full
product is at most $1/s_S(d)$; every proper rational subspace
with unbounded positive first coordinate would fix the
rational slope $d/b^L$, in contradiction to its limit $\xi$.
These cover both cases and prove the restriction on smooth parts.
The new deduction has not been formalized in PI's pinned Lean core.

**Separator first.** This does not force a fourth recurrent pair.
Take the existing independent equiprobable decimal blocks 11,12
after any fixed prefix. Almost every such replacement has exactly
three recurrent pairs and the
[finite-prime approximation properties](../negative/20261213-ridout-decimal-separator.md#packing-argument).
It also satisfies this block smooth-part restriction for every finite
$S$, uniformly over $m\le CL$, in base 10. Indeed, for an
$S$-smooth integer $h$ with $10^{\varepsilon L}\le h<10^L$,
put $a=\lfloor\log_{10}h\rfloor$. Condition on the digits of
the block preceding its last $a$ digits. Among the possible
suffix integers in $[0,10^a)$ at most one makes the whole
block divisible by $h$. Except for a bounded number of
boundary or prescribed-prefix digits the suffix contains
independent complete two-digit blocks, so that one suffix
has probability at most $K2^{-a/2}$ with fixed $K$.
There are $O_S(L^{|S|})$ candidate smooth integers $h$ and
$O_C(L)$ starts. The resulting probabilities are summable
in $L$ for every $\varepsilon>0$. Borel--Cantelli followed by
a countable intersection proves the claim (the block has
size $10^{L-O(1)}$ for this control). The same actual block
factorization conclusion can therefore coexist with missing
digits and a three-pair tail. A new named-word implication
would require information about particular factors or residues,
not just the size of the prime-supported part.


## A computational-model restriction beyond linear complexity (2026-12-24)

Status: `proof sketch`. In any fixed integer base, no tail of
π's digit sequence can be the output of a deterministic pushdown
automaton reading the positional expansion of its index, or the
coding of a fixed point of an exponentially growing morphism.
Moreover, for each fixed model of either kind, its Hamming
distance from the first $N$ digits of π is $\omega(\log N)$.
These are computational-model restrictions, not recurrence
of an additional digit. The pushdown model is specifically
[Adamczewski--Cassaigne--Le Gonidec, Definition 2.12](https://adamczewski.perso.math.cnrs.fr/HS.pdf),
not an arbitrary stack-equipped computer or Turing machine.

**Arithmetic input.** [Darling, §6.2, Corollary 4](https://hexagonmath.org/2612.03455v1)
gives $r_b(k)/k\to\infty$ for actual π (and for every
irrational real curve period), where $r_b(k)$ is the start of
its first repeated length-$k$ factor. In particular any
fixed $A>0$ excludes equal length-$k$ factors at distinct
starts in $[0,Ak]$ for all sufficiently large $k$.

**Exact model exclusion.** The Diophantine exponent of a digit
word is the supremum of ratios $|UV^\alpha|/|UV|$ attained on
arbitrarily long prefixes $UV^\alpha$ ($V$ nonempty, fractional
repetition allowed). For π it equals one. Indeed if the
ratio is at least $1+\delta$, put $j=|UV|$ and
$k=|UV^\alpha|-j\ge\delta j$. The prefix contains equal
length-$k$ factors at starts $|U|$ and $j$; both starts
are $O_\delta(k)$, contradicting the arithmetic input as
the prefix length tends to infinity. A fixed initial shift
does not change the argument. Adamczewski--Cassaigne--Le
Gonidec (2020), proofs of Theorems 1.2 and 1.3, establishes
an exponent strictly larger than one for both specified
models. In particular this also excludes the associated
tag machines of dilation greater than one. The result
does not exclude polynomial-growth morphisms in general.

**Robust comparison.** The same paper's §6.1, equations
(6.2) and (6.3), explicitly records more than the exponent
bound: the chosen repeated prefixes have a fixed
$\delta>0$ as above and successive $j=|UV|$ bounded
in ratio by a constant $K$. For an aperiodic model these $j$
tend to infinity: bounded $j$ along infinitely long
prefixes would leave only finitely many $U,V$, forcing an
eventually periodic word. Truncate each repeat if necessary
so it supplies equal factors of length $k=\lfloor\delta'j\rfloor$
with $0<\delta'<\min(1,\delta)$.

Fix any integer $M\ge1$. In the second half of these
two equal model factors, partition corresponding positions
into $M$ disjoint chunk pairs of length
$\lfloor(k-\lceil k/2\rceil)/M\rfloor$. For large $j$
the chunk length is proportional to $j$ and both starts
are bounded by $(1+\delta')j$. Actual π cannot have
equal factors at those starts, by Darling's result.
Thus each chunk pair requires a mismatch with the model.
Even if the two copies overlap, each mismatch is charged
at most twice. The interval $[\delta'j/3,(1+\delta')j]$
therefore contains at least $M/2$ mismatches.

To sum these bounds, choose $A>3(1+\delta')/\delta'$,
and after each selected $j$ take the first later scale
exceeding $Aj$. The upper ratio bound gives the next
selected scale at most $AKj$ for sufficiently large $j$.
The corresponding intervals are disjoint, and the number
ending before $N$ is $\Omega(\log N)$ with a constant
independent of $M$. Hence the prefix Hamming distance
divided by $\log N$ tends to infinity by letting $M$
be arbitrarily large. For an eventually periodic model,
take two copies of a length comparable to $j$ in an
interval starting at $j$, separated by its fixed period,
and use disjoint dyadic-scale annuli instead. The same
chunk argument applies. The distance bound concerns each
fixed machine and is not uniform over models chosen anew
as $N$ varies; it does not assert an edit-distance bound
when alignment is allowed to drift.

**Scope check.** The existing three-pair Markov separator
in the [weaker π problem pool](../../workstreams/OPEN_PROBLEMS.md)
has exponentially late first repeats almost surely.
It satisfies the entire comparison argument too. Thus the
exclusion of deterministic pushdown and exponential
substitution descriptions is an actual application of the
new arithmetic, going beyond linear-complexity comparators,
but does not by itself force a fourth recurrent pair.
No priority claim or new local Lean formalization is made.
