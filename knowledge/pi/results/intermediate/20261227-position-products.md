# Additive representation counts for positions of words in π

**Label** — `proof sketch`. The first result uses only transcendence
of $\pi$, an elementary selection argument, and for the natural
boundary conclusion the classical Pólya–Carlson theorem. There is
no dependence on the December preprints for these claims.

## Choosing the words once

Index fractional digits from **one**. In each integer base $b\ge2$
and at each length $k\ge1$, one can choose an affine basis of $k+1$
distinct recurrent words in the digits of $\pi$. Let
$$
 A_{b,w}=\{n\ge1:w\text{ starts at position }n\text{ in base }b\},
 \qquad X_{b,w}=\sum_{n\in A_{b,w}} b^{-n}.
$$
The choices work **simultaneously** as follows.

* Every nonempty finite product of the selected $X_{b,w}$ is
  transcendental, even mixing different bases and lengths, repeating
  words, and making arbitrary finite changes to each position set
  separately in each factor.
* Fix an integer $c\ge2$. For a nonempty finite list of selected words
  in bases $c^{r_j}$, $r_j\in\mathbb Z_{>0}$, let $A_j$ denote their position sets,
  again allowing arbitrary finite changes. Count ordered representations
  $$
  R(n)=\#\{(n_1,\ldots,n_t)\in A_1\times\cdots\times A_t:
                       r_1 n_1+\cdots+r_t n_t=n\}.
  $$
  Then $\sum_n R(n)c^{-n}$ is transcendental. The generating series
  of $R$ has the unit circle as a natural boundary. In particular
  $R$ satisfies no eventual nontrivial linear recurrence with polynomial
  coefficients.

In decimal one may take any number of summands from the same **two**
selected digits or the same **three** selected pairs in any combination.
In binary the two selected digits are necessarily 0 and 1. No disjointness
of occurrences is required, and no decimal digit is specified in advance.

## A finite-dimensional selection lemma

Let $D$ be transcendental over a field $L$ in some larger field and
let $E$ be the subfield of elements algebraic over $L$. Consider
countably many finite families of elements $F_i$, with indices
treated as separate slots. In each family specify a finite nonempty
collection of allowed selections. Suppose that whenever $S$ contains
no allowed selection in one family,
$$
 D\in\operatorname{span}_L(\{1\}\cup\{F_i:i\notin S
                       \text{ in that family}\}). \tag{1}
$$
One can choose one allowed selection in each family so that **every**
polynomial over $E$ on the selected slots with a nonconstant monomial
which is a multiple of all its other monomials has transcendental
value over $L$. This includes every nonempty product of nonconstant
one-variable polynomials, even using a slot several times. It does
not imply joint algebraic independence.

First take finitely many families. If the assertion fails, for every
complete choice take one relation
$$
 F^\alpha=\sum_{\beta\le\alpha,\ \beta\ne\alpha} c_\beta F^\beta,
 \qquad c_\beta\in E,\qquad |\alpha|>0 ,
$$
supported on the chosen slots. Indeed put any alleged algebraic
value into the constant term and divide by the leading coefficient.
Let $M\ge1$ bound all the exponents in these finitely many relations.
Let $V$ be the $E$-span of all monomials in **all** slots with
individual exponents at most $M$.

Given a monomial in this box, call the slots at exponent $M$ saturated.
If the saturated slots contain a selection in every family, apply
the corresponding relation to the factor $F^\alpha$ of the monomial.
Every resulting term stays in the box and has smaller total degree.
By induction $V$ is spanned by monomials where some family has no
selection among its saturated slots. For each such monomial, use (1)
in that family. Multiplication by $D$ then yields an element of $V$,
since every slot used has exponent below $M$. Hence $DV\subseteq V$.
As $1\in V$ and $V$ has finite dimension over $E$, the powers of $D$
are linearly dependent over $E$, a contradiction.

For countably many families take a choice for each finite initial
segment and extract a subsequence stabilizing on every fixed family
by diagonalization. Any offending polynomial uses only finitely many
slots, so this gives the simultaneous claim.

## Proof for π

Apply the lemma with $L=\mathbb Q$, $D=\pi$ and one family for each
$(b,k)$. The slots are the $X_{b,w}$, the allowed selections affine
bases of the word vectors. If $S$ contains no affine basis, apply the
[occurrence reconstruction lemma](20261227-occurrence-streams.md#a-reconstruction-lemma)
to the rational span of 1 and all the values outside $S$. Were $\pi$
outside this span, the words whose classes are nonzero would affinely
span, yet all would belong to $S$. This proves (1).

A finite change adds a rational constant. Even if a word is repeated
with different finite changes, the product has a single monomial
divisible by every other one. In particular each chosen word recurs,
as a finite position set gives a rational value. Multiplying the
convergent series at $1/c$ proves the assertion about $R(n)$.

The coefficients of $\sum R(n)z^n$ are nonnegative integers of at
most polynomial growth. Its radius of convergence is one since
it has infinitely many nonzero coefficients. If it were rational,
the rational Taylor coefficients would give a rational function over
$\mathbb Q$ by solving the finite-rank system for a denominator with constant term one.
Its value at $1/c$ would then be rational. The
[Pólya–Carlson dichotomy](https://arxiv.org/pdf/2206.00862#page=1)
therefore gives the natural boundary. An eventual polynomial-coefficient
recurrence would, by multiplying by powers of $z$ and summing using
$z\,d/dz$, give a nonzero linear differential equation with polynomial
coefficients and polynomial right-hand side. Different shifts give
different Laurent powers multiplying polynomials in $z\,d/dz$,
so the operator cannot cancel identically. Away from the finitely
many zeros of its leading coefficient it permits continuation, a
contradiction.

## Counting tuples by the number of hits

Fix any one selected word in base $b$ with position set $A$. For
$t\ge1$, let $R_j(n)$ count ordered positive compositions
$n=i_1+\cdots+i_t$ in which exactly $j$ of the positions, counted
with multiplicity, lie in $A$. In binary take $A$ to be the positions
of the bit 1. This version needs no choice of word.

For rational $a_0,\ldots,a_t$ not all equal the series of
$\sum_j a_j R_j(n)$ has transcendental value at $1/b$ and the unit
circle as a natural boundary. Indeed write $X=\sum_{i\in A} b^{-i}$
and $H=1/(b-1)$. The value is
$$
 H^t\sum_{j=0}^t a_j\binom tj (X/H)^j(1-X/H)^{t-j}.
$$
The displayed Bernstein basis is linearly independent by the distinct
lowest powers, and the basis polynomials sum to one. Hence unequal
weights give a nonconstant rational polynomial in a transcendental
number. Clearing denominators puts the series under the same natural
boundary argument. Conversely, equal weights simply count all positive
compositions with a constant multiplier. For example, requiring an
odd number of 1 bits in a composition gives the transcendental case
for every $t$.

## Further choices and limitations

For any prescribed chain of moduli $1=m_0\mid m_1\mid m_2\mid\cdots$,
each selected word can also have its own nested path of residue classes
$r_j\bmod m_j$. One can include, in the same product conclusion, its
position sets restricted to **any** of these classes. The path for a
word is fixed before taking products. Different words can use different
paths.

Indeed truncate the chain to finite depth. In a family include slots
for every word at every node of its residue tree. An allowed selection
uses an affine basis of words and one full path per word. For a set
of slots with no such selection, words with a full path inside the set
do not contain an affine basis. For every other word its root value
is a sum of values outside the set, by splitting at children until the
first missing slot on each path. This proves (1) and diagonalization
handles increasing depths and families. It does not give a single
path valid for every divisibility chain.

For arbitrary finite sets of $k$ offsets the same scalar conclusion
holds if a selected word may carry one weight $n^j$, $0\le j<k$,
fixed per word. Include all these orders as slots and use
[reconstruction at a multiple zero](20261227-weighted-streams.md#reconstruction-at-a-multiple-zero)
for (1). In $R(n)$ count each tuple with the product of its chosen
weights. This argument leaves unweighted **values** at arbitrary
offsets open. The [series version](20261227-modular-digits.md)
has no such restriction.

### A common order after translating the offsets

For these weighted bases one may also include, for every $r\ge k-1$
and every selected word, the order-$r$ values for **all but at most
$r$** translations $S+t$ of its offset set $S$, $t\ge0$. Exceptional
translations may depend on the word and order. At $r=k-1$ the whole
basis therefore works at a common order somewhere in every interval
of $k^2$ consecutive translations. Mixed products of the included
slots retain the transcendence assertion.

Write $X_{S,w,j}$ for the weighted position sum in base $b$.
Changing index gives, up to a rational finite-prefix correction,
$$
 b^{-t}X_{S+t,w,r}=
 \sum_{j=0}^r\binom rj(-t)^{r-j}X_{S,w,j}\pmod{\mathbb Q}.
$$
For a finite truncation include slots for all requested orders and
translations, as well as the original orders below $k$. Require a
basis where each word has an original slot and all but at most $r$
requested translates at each order $r$. If a subset contains no such
selection, the words meeting the requirements do not affinely span.
For each other word either all original slots are outside the subset
or at least $r+1$ distinct translates at some order $r$ are outside.
In the latter case interpolation in $t$ recovers every original
order from those slots and 1. Thus (1) follows again by weighted
reconstruction. Apply the lemma and take a diagonal limit. A failure
of the translate requirement would already use $r+1$ finite indices.

These deductions apply to every transcendental real, including
transcendental decimals made of blocks 11 and 12. They cannot force
a fourth adjacent pair or a prescribed decimal word. The
[three-pair identities](20261227-mask-fields.md) allow many linear
relations between selected masks. Such a relation usually has
incomparable monomials and is outside the selection lemma.
