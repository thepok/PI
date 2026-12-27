# Edit distance for factors of the digit stream of π

**Label** — `proof sketch`. The arithmetic inputs are external. There is
no local Lean verification or priority claim.

Fix an integer base $b\ge2$ and let $d_i$ be the fractional digits of
$\pi$, indexed from zero. The input from [Darling, *Linear Forms with
Curve-Period Coefficients and Separation of Digit Blocks*, Theorem A
and Corollary 4](https://hexagonmath.org/pdf/2612.03455v1#page=6)
is that for each fixed $A>0$ and all sufficiently large $r$, the
length-$r$ digit words at starts $0\le i\le Ar$ are pairwise distinct.
Theorem A also treats Hamming distance to infinite words of bounded
linear factor complexity. Here we use its first-repeat assertion.

## Finite lifts and edits

Let $y$ be a stream on a finite alphabet. Suppose there are fixed
integers $n_0\ge0$, $K\ge1$ and $a,c$ such that every length-$r$
output word, for all large $r$, determines at most $K$ possibilities
for the aligned input word
$$
 d[i+a,i+a+r+c)
 \qquad\text{when the output is }y[i,i+r),\quad i\ge n_0.
$$
Increase $n_0$ so that $n_0+a\ge0$. This includes sliding-block maps
and labels on paths in a graph when the indicated finite words have
boundedly many lifts. A fixed number of boundary letters may be lost.
The bound concerns finite words in the actual tail.

Every length-$r$ output word occurs at most $K$ times among starts
$n_0\le i\le Ar$ for all large $r$. Indeed the corresponding input
words are distinct by the first-repeat assertion with a slightly larger
constant. Thus the number of distinct length-$r$ output factors divided
by $r$ tends to infinity, by letting $A$ grow.

For a finite word $v$ let $p_v(r)$ count its distinct length-$r$
factors. Fix $C\ge1$. Compare $y[0,N)$ to any concatenation
$v_1\cdots v_{J+1}$ of nonempty words, each satisfying
$p_{v_j}(r)\le Cr$ for every $1\le r\le |v_j|$. Let $E$ count the
fewest insertions, deletions and substitutions of single symbols.
Uniformly over all such choices, including the number of cuts $J$,
$$
 E+J=\omega(\log N).
$$
In particular a single comparator may be chosen separately for every
$N$ and may have any length.

To see this take an arbitrary fixed positive integer $M$ and set
$D=\lceil KC\rceil+1$. In each large dyadic band $[R,2R)$ with
$2R\le N$ pack $M$ disjoint source windows of length $Dr$, where
$r=\lfloor R/(MD)\rfloor$. The $(D-1)r+1$ starts of length-$r$
words in a window are at most $4MDr$ for large $R$. Hence the window
has more than $Cr$ distinct length-$r$ factors by the multiplicity
bound. In an optimal alignment, charge a window for any deletion or
substitution of its letters or insertion strictly between them. An
uncharged window matches a contiguous subword and must cross a cut.
Each edit or cut charges at most one window, even across bands. This
gives $E+J\ge M(\log_2 N-O_M(1))$ with other parameters fixed.
Let $M$ grow.

## Examples

* For fixed $j\ge1$, the signed differences $d_{i+j}-d_i$ have
  $K=b^j$ with $a=0,c=j$. The first $j$ digits determine the others
  from the differences.
* On a tail over two fixed digits, the bits
  $\mathbf1_{d_{i+j}=d_i}$ likewise have $K=2^j$. The bits specify
  whether to keep or switch each digit along its progression.
* Suppose at most three adjacent pairs recur. Discard all transient
  digits and pairs. The resulting directed graph is strongly connected
  because each remaining digit occurs arbitrarily late. If each vertex
  had just one successor, the tail would be periodic. Irrationality
  therefore forces two digits $l<h$, both crossings and just one loop.
  For the raw descent bits $y_i=\mathbf1_{d_i>d_{i+1}}$, if $hh$ is
  missing then $y_i=\mathbf1_{d_i=h}$. If $ll$ is missing then
  $y_i=\mathbf1_{d_{i+1}=l}$. Thus $K=1,c=0$ and $a=0$ or $1$.

## Simultaneous separation for growing lags

For signed differences a stronger assertion follows from
[Darling, Theorem B](https://hexagonmath.org/pdf/2612.03455v1#page=1).
Write $z_i^{(j)}=d_{i+j}-d_i$. For every fixed $A>0$ and all large
$r$, **all** the words
$$
 z^{(j)}[i,i+r),\qquad 0\le i\le Ar,\quad 1\le j\le Ar
$$
are distinct, even across different lags. If two words at $(i,j)$
and $(k,\ell)$ agree, subtracting the first $r$ digits in the four
fractional parts gives
$$
 \|T\pi\|<2b^{-r},\qquad
 T=b^i(b^j-1)-b^k(b^\ell-1).
$$
Here the norm is distance to the nearest integer. The greatest power
of $b$ dividing $b^i(b^j-1)$ is $b^i$, so $T=0$ requires identical
index pairs. Otherwise apply Theorem B with four copies of $\pi$,
signed powers of $b$ as integer inputs, the primes dividing $b$ and
the nearest integer to $T\pi$. All four cofactors equal one. The
height is at most $b^{(2A+1)r}$ for large $r$. Taking the exponent
$1/(4A+2)$ gives $\|T\pi\|>b^{-r/2}$ at large heights. Bounded heights
give only finitely many nonzero distances. This is a contradiction.

Fix $0<\delta<1$. The edit bound above holds uniformly for source
streams $z^{(j)}$ with $1\le j\le N^{1-\delta}$. Use $K=1$ and just
the bands with $R\ge N^{1-\delta}$, of which there are
$\delta\log_2 N+O(1)$. The lag is then at most $2MDr$. In fact each
comparator piece can alternatively be a fragment of a stream
$z^{(\ell)}$ with $1\le\ell\le N^{1-\delta}$ and $\ell\ne j$,
provided its start $s$ there satisfies
$s\le C(u+N^{1-\delta})$, where $u$ is its start in the concatenation.
For this extension suppose $E+J\le B\log N$ with $B$ fixed. If a
window starting at $i$ matches inside such a fragment at position $v$
of the concatenation, $|v-i|\le E$ and its start in the other stream
is $s+v-u\le C(v+N^{1-\delta})=O_C(R)$. Even its first $r$ symbols
cannot match by simultaneous separation. The same count contradicts
the assumed bound for sufficiently large fixed $M$.

There is a positive consequence for both directions of comparison.
For fixed $B>0$, uniformly for $1\le j\le B\log N$, both
$$
 \#\{0\le i<N:d_i<d_{i+j}\},\qquad
 \#\{0\le i<N:d_i>d_{i+j}\}
$$
are $\omega(\log N)$. Indeed comparison with the constant zero word
shows that $\sum_{i<N}|z_i^{(j)}|=\omega(\log N)$, while cancellation
of the interior terms gives $|\sum_{i<N}z_i^{(j)}|\le (b-1)j$.
The positive and negative masses are therefore both superlogarithmic,
and each summand has modulus at most $b-1$.

## Linear independence without a spacing condition

Fix a positive integer $t$ and $A>0$.
For all sufficiently large $k$, **any $t$ distinct starts** in
$[0,Ak]$ give linearly independent columns, together with the
constant ones column, even after arbitrary real centering
$$
 (d_{s+i}-\mu_s)_{0\le i<k}.
$$
Put $e_i=d_{i+1}-d_i$.
It suffices to prove that the corresponding length-$(k-1)$ columns
of $e$ are independent, by taking first differences down the rows.

Otherwise there is a nonzero integer polynomial
$P(X)=\sum_{j=1}^t h_j X^{s_j}$, where $s_j$ are the starts, with
$(P(E)e)_i=0$ for $0\le i<k-1$ and $E$ the forward shift. We may
take $\|P\|_1=\sum_j|h_j|$ bounded by a constant depending only on
$b,t$. Indeed a row basis of the deficient matrix uses at most $t-1$
rows from a fixed finite set. For every possible such basis choose
one nonzero integer kernel vector.

If $P(b)=0$, write $P=(X-b)Q$ with $Q$ integral. The reverse
triangle inequality gives
$$
 (b-1)\|Q\|_1\le \|P\|_1.
$$
Writing $w_i=(Q(E)e)_i$ gives $w_{i+1}=b w_i$ for $0\le i<k-1$.
But $|w_{k-1}|\le(b-1)\|Q\|_1<b^{k-1}$ for large $k$, so integrality
forces $w_0=0$ and all the relations persist. Repeat until $P(b)\ne0$.
At each step the degree decreases and the coefficient norm never grows,
even for $b=2$. In particular the resulting polynomial still has a
bounded number of nonzero terms, all at exponents $\le Ak$.

Now $(P(E)e)_i=0$ means $(((E-1)P(E))d)_i=0$ for $0\le i<k-1$.
Summing the corresponding digit expansions gives
$$
 \|(b-1)P(b)\pi\|\le 2\|P\|_1 b^{-(k-1)} .
$$
This contradicts Theorem B as above. The integer $(b-1)P(b)$ is
nonzero, the number of powers and their cofactors are bounded, and
the height is at most $b^{(A+1)k}$ for large $k$. Any fixed exponent
less than $1/(2A+2)$ suffices, with bounded heights handled separately.

This general-position statement also feeds the [polynomial rank argument](20261227-polynomial-features.md).

## Bounding the multiplicity by affine dimension

Suppose the possible aligned input words for each given output word
have affine dimension at most a fixed $q$ over the reals. Then **at
most $q+1$** copies of an output word of length $r$ occur at tail
starts $\le Ar$ for all large $r$. Indeed $q+2$ copies give $q+2$
input columns of length $k=r+c$ at distinct starts $\le (A+1)k$,
in a space of linear dimension at most $q+1$. This contradicts the
preceding assertion. This can improve exponentially on counting lifts.

For example, suppose each label $y_i$ specifies a function taking
$d_i$ to $d_{i+j}$ on a tail alphabet of size $m$, with fixed $j$.
Each digit of a lift depends on just one of the first $j$ digits
through a known composition of functions. It is an affine function
of the $m-1$ indicators for the nonreference values of that digit.
Hence $q\le j(m-1)$ suffices, giving multiplicity at most $j(m-1)+1$
instead of the count $m^j$.

If the labels specify permutations, the multiplicity improves to
$j(m-1)$. Write $\mu$ for the average of the $m$ digits. Subtract
$\mu$ from every digit of every lift. Each centered coordinate is
a function of one initial digit with sum zero over its $m$ possible
values. Such functions form an $(m-1)$-dimensional vector space, so
the centered columns span a space of dimension at most $j(m-1)$.
The independence of centered columns now gives the bound.

On a two-digit tail each equality bit specifies the identity or the
swap. Thus lag-$j$ equality words have multiplicity at most $j$
among the indicated starts, even though the abstract graph allows
$2^j$ lifts. In particular early repeats of the **adjacent equality
bits** for arbitrarily large $r$ would force at least three recurrent
digits. Here and below a fixed initial segment can be removed from
both copies.

## What a descent repeat would show

If for some fixed $A$ and arbitrarily large $r$ there are two distinct
starts at most $Ar$ with equal length-$r$ descent words for $\pi$,
then **at least four adjacent pairs recur**. Otherwise the descent
case above gives distinct words on the tail. Discarding $n_0$ symbols
from both copies handles starts before the cutoff, since the new starts
are still $O_A(r-n_0)$.

This implication cannot force a third recurrent digit by the same
reasoning. Every concatenation of 0011 and 0111 has descent stream
$(0001)^\infty$ and just two digits. With both blocks recurring,
all four binary pairs recur. Even the input separation used above is
compatible with this example, as the control calculation below shows.

The premise looks unlikely under independent uniform decimal digits.
For fixed distinct starts, each comparison of descent bits uses at
most four input positions. Any one position enters at most four of
the $r$ comparisons. Greedily select at least $r/16$ comparisons with
disjoint position sets. For a gap of at least two the probability of
agreement for one comparison is $0.45^2+0.55^2=0.505$. For gap one
it is $1-2(0.45)+2\binom{10}{3}/10^3=0.34$. The union bound over
starts is $O_A(r^2\,0.505^{r/16})$, summable. Almost surely there
are only finitely many such lengths for each fixed $A$, and taking
integer $A$ suffices for all of them. This is a model calculation.
No assertion about the descent repeats of $\pi$ follows from it.

## Three-pair control

Take independent equiprobable decimal blocks 11 and 12 after the
integer part 3. Only 11, 12 and 21 recur almost surely. Nevertheless
all the input distinctness and signed-difference separation results
used here hold almost surely, as do their edit consequences. The
same separation check works with the blocks 0011 and 0111 above.

For either choice, write $m$ for the block length and $\nu$ for the
law of the resulting real $\xi$. With $d=\log 2/(m\log 10)$, a
radius-$v$ ball centered on its support has mass comparable to $v^d$
for $0<v\le1$. Indeed the level-$q$ decimal cells have length
$10^{-mq}$ and mass $2^{-q}$, and one may use the first level whose
length is below $v$. For a nonzero integer $T$ and $0<v<1/4$ this gives
$$
 \nu\{x:\|Tx\|<v\}\ll v^d.
$$
The intervals of radius $v/|T|$ about multiples of $1/|T|$ meeting
the support number $O(|T|^d)$, by picking support points in them and
using disjoint balls of radius $1/(4|T|)$ about these points. Use
the upper mass bound on each interval. For fixed $b,A$ there are
$O_A(r^4)$ choices of indices in the signed-difference argument.
Use $v=2b^{-r}$ and sum over $r$. The ordinary digit case uses
$T=b^i-b^k$ and only $O_A(r^2)$ choices. More generally, for any
fixed number of terms with fixed bounded integer coefficients and
exponents at most $Ar$ there are only polynomially many nonzero
$T$ to check. Taking $v=b^{-r/2}$ gives all the separation bounds
needed for the dimension argument as well. The summable estimates
give the conclusions almost surely, by a countable intersection over
integer bases, term counts, coefficient bounds and positive integral
$A$.

The arithmetic input for $\pi$ excludes early repeats. It supplies
no positive occurrence of a repeated descent word or prescribed
decimal block. The three-pair control rules out deriving a fourth
recurrent pair from these separation and edit bounds alone.
