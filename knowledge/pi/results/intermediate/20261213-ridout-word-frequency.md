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

## A sharp fixed comparison for four pairs: π and 13π

Status: `proof sketch` (2026-12-26). For every irrational $x$, if $x$
has at most three recurrent adjacent decimal pairs, then $13x$ has
at least three recurrent digits and hence four recurrent pairs.
In particular at least one of $\pi,13\pi$ has four recurrent pairs;
13 is the smallest positive integer with this universal four-pair
conclusion. This is different from the optimal 17 above for the
three-digit disjunction.

Discard the finitely occurring pairs. The remaining recurrent-pair
graph is strongly connected: every recurrent digit is eventually
followed by every other recurrent digit. One vertex gives a constant
tail, and three vertices with at most three edges give a directed
three-cycle. Thus if there are at most three pairs, precisely two
digits $a<b$ recur, both crossings recur, and at least one loop
$aa$ or $bb$ is absent. Suppose also that $13x$ eventually uses
only two digits $u<v$.

Use the carry identity above with $m=13$. One vertex represents a
carry transition $(L,C,d)$, with output digit $13d+C-10L$ in
$\{u,v\}$ and input digit $d\in\{a,b\}$. Join $(L,C,d)$ to
$(L',C',d')$ if $C=L'$ and $(d,d')$ is not the forbidden loop.
An actual tail in both alphabets gives an infinite path. The exact
check below, even allowing **all** carries 0 through 12, shows
that every vertex has at most one outgoing arc within its strongly
connected component:

```python
from itertools import combinations
pairs = list(combinations(range(10), 2))
ng = arcs = 0
for a,b in pairs:
    for u,v in pairs:
        E = [(s//10,c,d) for c in range(13) for d in (a,b)
             for s in [13*d+c] if s%10 in (u,v)]
        for f in (a,b):
            G = [{j for j,(L,C,D) in enumerate(E)
                  if c == L and not (d == D == f)} for l,c,d in E]
            R = [s.copy() for s in G]
            for k in range(len(G)):
                for s in R:
                    if k in s:
                        s.update(R[k])
            assert all(sum(i in R[j] for j in g) <= 1
                       for i,g in enumerate(G))
            ng += 1
            arcs += sum(map(len,G))
assert (ng, arcs) == (4050, 6374)
```

There are finitely many components, so an infinite path eventually
stays in one and follows a directed cycle. This forces an eventually
periodic input, contradicting irrationality. The same strongly
connected graph argument then gives at least four recurrent pairs
for $13x$ from its three digits. An independent DFS check using
the narrower carry range
$[\lfloor13a/9\rfloor,\min(12,\lfloor13b/9\rfloor)]$
also passed all 4,050 graphs (3,166 arcs). Without the forbidden-loop
restriction, the only branching cases in those 2,025 narrower
alphabet graphs are $(a,b;u,v)=(0,7;0,1),(1,8;4,5),(2,9;8,9)$.
Thus the extra structural premise of the four-pair problem matters.

**Sharpness even under the finite-prime separator.** Use
non-eventually-periodic concatenations of the following fixed-width
block pairs. For $1\le m\le9$, input blocks `00`, `01` become
`00`, `0m` with no carry between blocks. For $m=10$ the same
input is shifted. For $m=12$, `00`, `05` become
`00`, `60`. In each case both streams have at most three pairs
because the nonzero digits are isolated. For $m=11$ take
`101010`, `110110`: the input has neither `00` nor `111`,
including across block boundaries. Multiplication by 11 adds
adjacent input bits without carry, so the output has only 1 and 2
and no `22`. Thus both streams again have at most three pairs.
The block measures have separated cylinders and are Ahlfors
regular, so the [Ridout packing separator](../negative/20261213-ridout-decimal-separator.md#a-target-word-separator)
applies almost surely, also after arbitrary finite prefixes of
the input. The witnesses disprove every smaller multiplier even
with the four-pair rather than three-digit payoff.

This is an exact finite-graph reduction with a mathematical
infinite-path argument, not a scan of $\pi$. The family statement
does not select its $\pi$ branch, name a recurrent word, or yield
V1. The next missing input remains actual $\pi$ orientation;
no further multiplier search without such input. No local
Lean formalization or literature priority is claimed.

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


## Algebraic independence from automatic reals (2026-12-25)

**Proof sketch; new application, not a local Lean theorem or priority
claim.** Every irrational automatic real $\xi$ is algebraically
independent of $\pi$ over $\mathbb Q$. Here automatic means that, in
some integer output base $b$, a finite automaton reading the position
in a fixed integer input radix produces the digit. The stronger
intermediate assertion is that such $\xi$ is transcendental over the
real subfield $L=\text{curvePeriodField}\cap\mathbb R$. This uses the exact
[integer subspace theorem for curve periods](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
at OpenAI's pinned commit 0a7d702ba75d, which includes $\pi\in L$ via
$4\int_0^1dt/(1+t^2)$, and adapts the separated-height method of
[Barez, 2612.05926v1, Proposition 3 and §§4–5](https://hexagonmath.org/pdf/2612.05926v1).
The latter is an author-proposed preprint about exponential values,
not a verified theorem about $\pi$. We use the independently checked
curve-period theorem instead of its proposed exponential box theorem.

**Separated-height lemma with coefficients algebraic over $L$.**
Let $F/L$ be a fixed finite real extension, $A\in GL_r(F)$, $r\ge2$,
and use identity forms at a finite set $S$ of primes. Write
$\Pi(x)=\prod_j|(Ax)_j|\prod_{p\in S,j}|x_j|_p$.
For any $\epsilon>0$ there are $m,R$ such that for each fixed $B>1$,
some proper algebraic subset $Z_B\subset\mathbb P^{r-1}$ over
$\overline{\mathbb Q}$ meets at least one of the projective points
$[x_i]$ in any tuple
$$
h_1\le\cdots\le h_m\le B h_1,\quad h_{i+1}\ge R h_i,\quad
0\ne x_i\in\mathbb Z^r,\quad \|x_i\|_\infty\le e^{h_i},\quad
\Pi(x_i)\le e^{-\epsilon h_i}
$$
with $h_1$ sufficiently large. Here the algebraic subset may depend
on $B$, not on the heights or the tuple.

Use the weighted tensor construction in Barez, pp. 3–5: round the
normalized logarithms of form values to finite arrays $a_{ivj}$,
bounded by $C$ in modulus with each $i$'s sum at most
$-\epsilon/2$. For fixed $B$ put $T=Bh_1$, $d_i=\lceil T/h_i\rceil$,
round $d_i h_i/T\in[1,2]$ down to $b_i$ on a mesh of width
$\delta/C$. Monomials in the local bases have weight
$\sum_{i,j}b_i a_{ivj}u_{ij}/d_i$ with uniform mean
$\mu_v=\sum_{i,j}b_i a_{ivj}/r$;
$\sum_v\mu_v\le-\epsilon m/(2r)$.
By block independence and Chebyshev, at most
$4C^2/(\delta^2m)$ of the monomials have weight above
$\mu_v+\delta m$. Remove them at the finite places (coordinate
basis), and impose the infinity coefficient equations over $L$
by expansion on an $L$-basis of $F$. This costs at most $[F:L]$
equations per exceptional infinity monomial, exactly the
modification in Barez §5. For original dimension $N$ and remaining
coordinate dimension $k$, the infinity kernel dimension is
$l\ge(1-\gamma)N$ with
$\gamma=4C^2(|S|+[F:L])/(\delta^2m)$. Extend an $L$-row basis
of that kernel to an invertible $k$-row matrix over $L$.
There are finitely many discrete choices (including degrees)
at fixed $B$.

For the integer evaluation vectors $y_\nu$ of remaining monomial
derivatives of normalized order $\sum_i|\nu_i|/d_i\le1$,
the same weight estimates give $\|y_\nu\|_p\le e^{U_pT}$
and the first $l$ coefficient forms at infinity at most
$e^{U_\infty T}$, $U_v=\mu_v+4\delta m$. Rounding and the
weight cutoff cost $2\delta m$; differentiation costs at most
$2CT$, absorbed by choosing $m$ large. Fixed degree and matrix
constants are absorbed in the slack. Divide every vector by
the common integer $\prod_{p\in S}p^{\max(0,\lfloor-U_pT/\log p\rfloor)}$.
The resulting integer vectors have infinity box exponents
at most $\sum_vU_v+\delta m\le-\epsilon m/(4r)$ in the
first $l$ rows and $12C(|S|+1)m$ in the rest. Take $\delta$
small relative to $\epsilon,r,|S|$, then $m$ large enough
to make their sum strictly negative.

**Finite-union repair.** Only a finite union of proper rational
subspaces, not a single box subspace, is asserted by the checked
integer theorem with no finite places. It suffices here. For fixed
discrete data the box above has negative total exponent and all
vectors have norm at most $e^{O(T)}$. Any bounded integer combination
of the finitely many derivative vectors has the same bounds up
to constants, so the exact theorem puts every nonzero such
combination into the same finite union $W_1,\ldots,W_s$ at large $T$
(use a sufficiently small fixed negative-power exponent).
If their span were contained in none of the $W_j$, select one
rational annihilating form for each $W_j$ whose pullback on the
coefficient-combination space is nonzero. The product of these
pullbacks is a nonzero polynomial of degree $s$; it cannot vanish
on the entire grid $\{0,\ldots,s\}^{\#\nu}$, by one-variable
interpolation in succession. A combination outside the union would
contradict the theorem. Thus the whole derivative span is in a
single $W_j$. A fixed nonzero rational annihilator of each possible
$W_j$ supplies a finite list of nonzero multihomogeneous rational
polynomials, one of which has all those derivatives zero at the
tuple. This avoids assuming any stronger box theorem over $F$.

Now use [Evertse, Acta Arith. 73 (1995), Theorem 1](https://doi.org/10.4064/aa-73-3-215-248):
a common component of index loci at levels separated by $\eta$
is a product if successive degree ratios exceed
$(mD/\eta)^D$ with $D=m(r-1)$. Choose $\eta=1/(2(D+1))$,
$R>2(mD/\eta)^D$. Starting from index at least 1, use nested
containing components at $1-j\eta$, $0\le j\le D+1$. Some consecutive
components coincide by dimension; their product is proper since
it lies in the zero locus of the selected nonzero polynomial.
Take the finite union of the proper factor projections for all
possible polynomials and components. This proves the claimed lemma.

**Application.** Suppose $\xi$ is irrational automatic and algebraic
over $L$. It is transcendental over $\mathbb Q$ by
[Adamczewski–Bugeaud, Annals 165 (2007)](https://annals.math.princeton.edu/2007/165-2/p04).
It has finite irrationality exponent: for rationally independent
$\theta_1,\ldots,\theta_t\in L$ the checked theorem, completing
$\sum\theta_i x_i$ with coordinate forms and inducting on its finite
exceptional subspaces, gives $|\sum\theta_i x_i|\gg\|x\|_\infty^{-t}$
for nonzero integer $x$. Write the coefficients of a minimal
polynomial of $\xi$ in such a rational basis; homogenize at $p/q$,
clear fixed denominators, and use the bound with vector height
$O(q^{\deg P})$. The polynomial has no rational root, and a bounded
derivative near $\xi$ yields a finite exponent.

Automatic complexity is $O(n)$. For every length $n$ equal blocks
start at some $U<V\le C'n$; put $v=V-U$ and
$a=\lfloor b^V\xi\rfloor-\lfloor b^U\xi\rfloor$.
Then $|(b^V-b^U)\xi-a|<b^{-n}$ and the finite irrationality
exponent implies $V\ge c'n$ eventually. Use $h=V\log b+O(1)$.
For $v$ tending to infinity take $x=(b^V,b^U,a)$ with
forms $X_1,X_2,\xi(X_1-X_2)-X_3$. Finite identity places
$p\mid b$ cancel the two powers of $b$, giving
$\Pi(x)<b^{-n}\le e^{-c h}$ for a fixed $c>0$.
These points escape every fixed proper algebraic subset:
factor the highest power of $X_2$ from a nonzero defining
homogeneous polynomial and evaluate the rest at the limiting
$(1,0,\xi)$; the value is nonzero by transcendence.
For bounded $v$ use $y=(b^V-b^U,a)$ with forms
$Y_1,\xi Y_1-Y_2$. Now $\Pi(y)<b^{v-n}$, and the rational
slopes tend to irrational $\xi$, hence escape every fixed
proper algebraic subset of $\mathbb P^1$.

Choose $m_2+m_3$ geometrically separated lengths $n_i=K^{i-1}n_0$,
where $m_r,R_r$ come from the lemma for the two systems over
$F=L(\xi)$ and $K$ is large enough in terms of $R_r,C',c'$.
Let $n_0\to\infty$ and pass to a subsequence so each of the
finitely many $v_i$ is bounded or tends to infinity.
At least $m_2$ are bounded or at least $m_3$ tend to infinity.
In either case their logarithmic heights have the required
successive ratios and one fixed upper ratio $B$; all those
projective points eventually escape $Z_B$, a contradiction.
Thus $\xi$ is transcendental over $L$ as claimed.

The bounded-grid argument was checked on 2,024 triples of small
rational hyperplanes, and the equal-block approximation on 23,446
finite rational binary-digit fixtures. These tests are not the
infinite proof. This application concerns algebraic relations
between $\pi$ and *other* numbers with automatic expansions, not
another exclusion of an automaton for $\pi$ alone. For each of the countably many irrational automatic reals,
exclude
its countable algebraic closure over $\mathbb Q$. Almost every seed
of the prefixed 11/12 decimal separator is then algebraically
independent of each such real (pairwise, not jointly); such a
seed still has only three recurrent decimal pairs and no late 7.
Hence no actual target digit or fourth pair follows, and this
does not establish the full subspace theorem over algebraic
extensions of the curve-period field.
