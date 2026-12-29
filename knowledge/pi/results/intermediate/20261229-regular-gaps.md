# Automatic descriptions of the gaps between markers

**Label** — proof sketch, using [two-block separation](20261227-shifted-blocks.md#separation)
for $\pi$. The automaton below reads the **ordinal of the next
marker**. It may generate
unbounded gaps.

Suppose that only three adjacent pairs recur in the digits of
$\pi$ in some base $b$. On a tail there is a background letter
and one isolated marker, by strong connectivity and irrationality.
Write the tail as successive words $U_j$ consisting of $g_j-1$
background letters and a marker, $j=1,2,\ldots$.

Fix an index radix $q\ge2$. Call $g$ regular in radix $q$ if
$$
     (g_{q^a j+c})_{j\ge1},\qquad a\ge0,\quad 0\le c<q^a
$$
span a finite-dimensional space over $\mathbb R$. Write $r$ for
its dimension **modulo constants**, i.e. adjoin the constant sequence
and subtract one from the resulting dimension. This includes
integer outputs of products of fixed real matrices indexed by
the radix digits, since appending a suffix changes only the
terminal vector.

If $g$ is regular then the marker frequency is zero, $r\ge1$,
and there is an integer $0\le h\le r$ such that at every large
$X$, with $Z=X/(\log X)^h$,
$$
      \sum_{\substack{U_j\text{ completed by }X\\
                       g_j\ge c Z^{1/(r+1)}}}g_j\gg Z              \tag{1}
$$
for some $c>0$. In particular **all regular gaps of subpolynomial
growth are excluded**. This includes any fixed polynomial in the
counts of occurrences of finitely many digit patterns in the index,
even counting scattered subsequences, provided the resulting gaps
are positive integers. For scattered patterns keep all prefix
counts and update by appending one digit. For contiguous patterns
also keep the bounded suffix state. Monomials up to the fixed
degree and state indicators give a finite linear representation.

The total variation of the completed gaps through $X$ is
$\gg\sqrt Z$. The exponent of $Z$ is independent of rank. The
constants in these bounds may depend on the presentation. Moreover

* **Eventually nondecreasing regular gaps must satisfy $g_j\gg j$.**
  Thus there can be at most $O(\sqrt X)$ markers through $X$.
* If the cumulative gap sum is regularly varying of positive
  index $\beta$, then $\beta\ge1+1/r$ and the first $J$ gaps
  have total variation $\gg J$. In particular a regular gap
  law cannot have cumulative sum asymptotic to $C j(\log j)^k$
  for any fixed $C>0$, $k\ge0$, however large its exceptional gaps.

For instance **one cannot grow the gap by one on a sparse
automatic set of marker ordinals**. Take $g_j=2+\#(A\cap[1,j])$
where $A$ is accepted by a finite radix automaton and has zero
lower density. The count is regular. Pad smaller indices with
leading zeros, ignoring them in the automaton, and count
positive candidates by state and comparison with the input
prefix (smaller or equal). Appending a digit updates this vector
linearly. As a concrete example take all binary indices avoiding
$11$. This gives unbounded gaps of order
$j^{\log_2((1+\sqrt5)/2)}$ by the Fibonacci recurrence on binary
strings, excluded even though the gap growth is a positive power.

For exact presentations there is also an exclusion with **no regularity or size bound**.
The whole word $U_j$ cannot be an arbitrary function of the sum
of the base-$q$ digits of $j$. For instance even the unbounded
nonperiodic law $g_j=2+\lfloor\sqrt{s_2(j)!}\rfloor$ is excluded.

For **affine gap recursions** $g_{qj+a}=\alpha_a g_j+c_a$ the
slopes must be positive integers satisfying
$$
                  \sum_{a=0}^{q-1}\frac1{\alpha_a}\le1,
$$
and all the gaps must be distinct. For instance in binary the
two rules $g_{2j}=g_j+1$ and $g_{2j+1}=A g_j+1$ are excluded
for every positive integer $A$, however fast the longest gaps grow.

## Why the large gaps are forced

The regular-gap conclusions hold, counting word ends as markers,
for arbitrary nonempty words
$U_j$ of lengths $g_j$ if their contents are determined by $g_j$
and a fixed finite automaton state on the index digits, most
significant first. They even hold if this stream has prefix edit
distance $O(\log X)$ from the digits of $\pi$ along some unbounded
sequence of lengths $X$, allowing arbitrary comparison lengths.
Here the length and frequency conclusions refer to the template.

Take a basis consisting of $1$ and $r$ of the displayed sequences.
Write $v(j)$ for their values as a column with initial entry $1$.
There are fixed matrices $M_a$ and a row $f$ with
$$
     v(qj+a)=M_a v(j),\qquad g_j=fv(j).
$$
A profile is $v(j)$ together with the finite automaton state.
Identical profiles give identical blocks of words at indices
$jq^n,\ldots,(j+1)q^n-1$ for every $n$. Write $S=\sum_a M_a$.
Their lengths and the cumulative lengths are
$$
  L_j(n)=f S^n v(j),\qquad G_n=\sum_{1\le i<q^n}g_i,\qquad
  G_{n+1}-G_n=\sum_{1\le j<q} L_j(n).
$$

For some $\lambda\ge q$ and $0\le h\le r$,
$G_n\asymp n^h\lambda^n$. Indeed expand the level differences
in Jordan form. For the largest surviving modulus and then
largest degree, the sum of the leading phases is bounded away
from zero somewhere in every sufficiently late block of a fixed
length, by the invertible Vandermonde matrix of those phases.
The differences are nonnegative and at least $(q-1)q^n$.
Summation proves the assertion. Each $L_j(n)$ for fixed $j$
is $O_j(n^h\lambda^n)$ by containment. Set
$$
              w_j=\limsup_n L_j(n)/(n^h\lambda^n).
$$
There is a uniform bound $w_j\ll\|v(j)\|_\infty$ since the
normalized rows $fS^n/(n^h\lambda^n)$ are bounded on a fixed
basis of occupied vectors.

**Every profile of positive weight occurs only once.**
Otherwise the equal blocks have length $\gg n^h\lambda^n$
at least once in every sufficiently late bounded range of $n$
by the same phase argument. They lie disjointly between
$G_n$ and $G_{n+C}$ for fixed $C$. This contradicts separation
of two blocks of $\pi$ of length comparable to their starts.
For the edit version, choose $\gg\log X$ such disjoint ranges
of output positions between $\sqrt X$ and $X/2$ by spacing $n$
at least $C+1$ apart. On an alignment of cost $O(\log X)$ one
range pays only boundedly many edits. Split the common offset
interval at edits in either copy. A proportional subinterval
then gives identical disjoint blocks of $\pi$ at starts still
comparable to their lengths, again impossible.

Consequently $r=0$ is impossible, as some weight is positive.
For large $k$,
$$
 \sum_{1\le j<q^k} w_j\ge
 \limsup_n\frac{G_{n+k}-G_n}{n^h\lambda^n}\gg\lambda^k .
$$
There are only $O(T^r)$ positive-weight profiles of norm below
$T$ by integrality and uniqueness. Their total weight is
$O(T^{r+1})$. Take $T=c_0\lambda^{k/(r+1)}$ for sufficiently
small $c_0>0$. The remaining profiles contribute norm sum
$\gg\lambda^k$. Each norm at least $T$ is an actual gap at
one of the $r$ probes $q^a j+c$, and a given gap index can
be charged at most $r$ times. These gaps finish by $G_{k+C'}$
with $C'$ fixed. Choose the largest $k$ with $G_{k+C'}\le X$.
The growth formula gives $\lambda^k\asymp Z$, proving (1).
Write $V$ for the variation of the first $q^{k+C'}-1$ gaps.
Each coordinate as $j$ increases samples these gaps in order
or is constant, so the vector path has at most $1+rV$ distinct
values by integrality. Each norm is $O(1+V)$. Including the
finite label states gives $\lambda^k\ll (1+V)^2$ by uniqueness
of positive-weight profiles. This proves the variation bound.

If $\lambda=q$ and $h=0$, all weights are positive since
$L_j(n)\ge q^n$. In fact whenever all weights are positive,
the $q^k-1$ distinct profiles have norm sum
$\gg q^{k(1+1/r)}$ by the same integer count, whence
$\lambda\ge q^{1+1/r}$ by charging the probes. This excludes
$\lambda=q,h=0$ and gives zero marker frequency. If all weights
are positive the vector path bound also gives $V\gg q^k$, hence
variation $\gg J$ for every large number $J$ of initial gaps.
For eventually nondecreasing gaps $L_j(n)\ge G_n-O(1)$ for
each fixed $j$, by comparing terms in order, so all weights
are positive and this variation forces $g_J\gg J$. Under regular
variation of the cumulative sum, $L_j(n)/G_n$ tends to
$(j+1)^\beta-j^\beta>0$ for every fixed $j$, and
$\lambda=q^\beta$ by exponential growth rates. This proves
the stated stronger bound.

## A bound on the reciprocal slopes

Here use the isolated-marker words, with no auxiliary label.
Bounded gaps have already been excluded. Each slope is nonnegative
since the gaps are unbounded and positive. It is integral since
it sends the additive subgroup generated by all gap differences,
a nonzero subgroup of $\mathbb Z$, into itself.

Put $s=\sum_a\alpha_a$ and $C=\sum_a c_a$. Then
$$
                  L_j(n+1)=s L_j(n)+q^n C.
$$
If $s<q$, or $s=q$ and $C=0$, then $G_n=O(q^n)$, impossible.
If $s=q$ and $C\ne0$, positivity gives $C>0$ and all profiles
have positive weight with $\lambda=q,h=1$, also impossible.
Hence $s>q$. With $t=-C/(s-q)$,
$$
                  L_j(n)=s^n(g_j-t)+q^n t .
$$
Thus $g_j\ge t$, $\lambda=s$ and $h=0$. If some gap equals $t$,
all its children equal $t$, so all affine maps fix $t$.
Two positive slopes would then commute, giving repeated
positive-weight profiles by applying their two digits in either
order to any gap above $t$. With only one positive slope, iterating
that digit from such a gap produces a single gap of order $s^n$
within $O(s^n)$ output letters. Its long constant background
contradicts separation by taking two disjoint subblocks. The
same argument with spaced scales excludes the logarithmic edit
version. Thus every gap is above $t$ and uniqueness holds.
In particular no slope is zero.

Append $n$ arbitrary digits to the index $1$. The resulting
$q^n$ gaps are distinct positive integers. Within each prescribed
vector of digit counts they are at most $K(n+1)P$, where $P$
is the common product of slopes and $K$ is fixed, by expanding
the affine compositions. The sum of $1/P$ over all strings of
that type is at most $K(n+1)$. Summing over the at most
$(n+1)^q$ types gives $(\sum_a1/\alpha_a)^n\le K(n+1)^{q+1}$,
as required.

The counting step works in any rank when all weights are
positive. For any fixed block length $l$ let $A_w$ be the
linear part of the affine update on the $r$ nonconstant
coordinates of $v$ on appending $w$. In any operator norm,
$$
              \sum_{|w|=l}\max(1,\|A_w\|)^{-r}\le1.
$$
Indeed repeat the argument using these blocks as digits and
$P$ the product of their norm bounds. The integer vector and
finite label now give at most $O_l(((n+1)P)^r)$ possibilities
per type.

## An arbitrary digit-sum law

Let $U_j=F(s_q(j))$ for any map to nonempty finite words,
and use $G_n$ as above without a growth assumption. The block
$q^n\le j<q^{n+1}$ repeats immediately. The radix prefix $0a$,
$1\le a<q$, is replaced by $1(a-1)$ with the same $n$ suffix
digits and the same digit sum. Its output length is
$G_{n+1}-G_n\gg G_{n+1}$ infinitely often, since otherwise
$G_{n+1}/G_n\to1$ contradicts $G_n\ge q^n-1$. Separation rules
out the exact presentation, including a fixed initial change.

The [asymmetric control](20261228-tiling-reflection.md) $g_j=3j+1$ has $r=1$, cumulative exponent
two and longest gaps of order $\sqrt X$. It attains the scales
in both bounds and has exactly three recurrent pairs. The
argument does not decide that case or establish a fourth pair.
