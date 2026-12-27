# Joint occurrence masks at separated starts

**Label** — `proof sketch`, using [Darling, Theorem B](https://hexagonmath.org/2612.03455v1)
and the [quantitative reconstruction lemma](20261227-occurrence-masks.md#a-quantitative-reconstruction-lemma).
Let $Y_w(j)$ be the decimal whose fractional digits are the indicators
$e_w(j+n)$ of the word $w$ in $\pi$, indexed by $n\ge0$. Use
$\widehat w=(1,w)$, viewing the digits of $w$ as real coordinates.

Fix an integer $t\ge1$, $C,\delta>0$ and $0<\rho\le1/8$.
There is a constant $c>0$ depending only on these parameters such
that for every sufficiently large integer $i$, take any integers
$$
 0\le s_j\le Ci,\qquad |s_j-s_l|\ge\delta i\quad(j\ne l),\qquad
 1\le k_j\le ci,\qquad 1\le j\le t .
$$
Put $K=\max k_j$, $a=\lfloor c\max(\sqrt i,i/10^K)\rfloor$,
$r=\lfloor a/4\rfloor$, $N=\lceil4\rho i\rceil$.
Consider tuples $(w_1,\ldots,w_t)$ of words of lengths $k_j$
passing **all** the following tests.

* With $y_j=Y_{w_j}(i+s_j)$,
  $$
   \left\|\sum_j h_j y_j\right\|>10^{-3\rho i}
   \quad\text{for all }0\ne h\in\mathbb Z^t,\quad |h|_\infty\le10^a .
   \tag{1}
  $$
  Here $\|\cdot\|$ denotes distance to the nearest integer.
* The joint discrepancy of $(my_1,\ldots,my_t)$ against products
  of circle arcs is $O_t(10^{-a})$ on any interval of at least
  $10^{8\rho i}$ consecutive integer multipliers.
* For the original, unmultiplied digits, the $N$ rows
  $$
   \big(e_{w_j}(i+s_j+n+b)\big)_{1\le j\le t,\ 0\le b<r},
       \qquad 0\le n<N ,
  $$
  affinely span $\mathbb R^{tr}$. In particular these synchronized
  neighborhoods realize at least $tr+1$ different joint occurrence
  patterns, even though the same start increment $n$ is used in
  every coordinate.

Then the tensors $\widehat w_1\otimes\cdots\otimes\widehat w_t$
of the passing tuples span the whole space of dimension
$\prod_j(k_j+1)$. Equivalently, any nonzero polynomial in the word
coordinates that is affine in each word separately is nonzero at
some passing tuple. This allows different forbidden affine hyperplanes
in different slots, by multiplying their equations.

For adjacent pairs this gives at least $3^t$ passing tuples at every
such choice of separated starts. For fixed lengths, all their words
are recurrent once $i$ is sufficiently large, by (1) with a single
coordinate. In a three-recurrent-pair tail every tuple from the three
pairs must therefore pass, including the tuple using the same pair
at every start.

## Arithmetic input and two elementary bounds

Write $x_j=\{10^{i+s_j}\pi\}$. With a fixed sufficiently small
$\beta>0$, for all large $i$ we have
$$
 \left\|\sum_j q_j x_j\right\|>10^{-\rho i/2}
 \qquad (0\ne q\in\mathbb Z^t,\quad |q|_\infty\le10^{\beta i}).
 \tag{2}
$$
Indeed take $\beta<\min(\delta/2,\rho/(8t),1/2)$. The integer
$\sum_j q_j10^{i+s_j}$ is nonzero by reduction at the lowest active
power of ten. Apply the [repeated-coefficient estimate](20261227-shifted-blocks.md#separation)
with this list of powers times coefficients, omitting zero terms,
and with nearest integer numerator and prime set $\{2,5\}$.
The product of cofactors is at most $10^{t\beta i}$, and the height
is at most $10^{(C+2)i}$. Exponent $\rho/(8(C+2))$ suffices.

For a fixed list $\theta$ of at most $t$ real numbers say a real
$y$ has a representation at level $D\ge1$ if
$$
 \|q y-z\cdot\theta\|\le10^{-3\rho i+Da},\qquad
 1\le q\le10^{Da},\quad |z|_\infty\le10^{Da}
 \tag{3}
$$
with integer $q,z$. Its formal vector is $z/q$. We only use bounded
levels depending on $t$. At the end take $c$ small enough for all
the inequalities below. The implied constants are independent of
the words, $\theta$, $c$ and $i$.

**Counting.** In a given slot at most $O_{D,t}(a)$ words have both
a representation (3) and a first hit at a relative start $u\le2\rho i$.
Indeed first-hit positions of distinct words are distinct. If there
were too many we could choose $d+1$ such positions, where $d$ is the
length of $\theta$, each at least $Ba$ and separated by at least
$Ba$, with $B$ a sufficiently large constant depending on $D,t$.
The $d+1$ vectors $z$ have a nontrivial integer dependence with
coefficients of size at most $10^{O_{D,t}(a)}$, by maximal minors
(also for rank zero). Applying it to (3) gives a combination of the
$y$ with integer coefficients, not all zero, of size
$\le10^{O_{D,t}(a)}$, within $10^{-3\rho i+O_{D,t}(a)}$ of an integer.
But $10^{-u-1}\le y\le10^{-u}/9$. For large $B$ the combination has
modulus below $1/2$ and the earliest nonzero term dominates the others
by at least a factor two. Its modulus is therefore at least
$10^{-2\rho i-1}/2$, impossible for sufficiently small $c$.

**Excluding a common list.** Suppose a nonempty set $J$ of slots has
the following property. For each $j\in J$ there is a proper affine
hyperplane (or the empty set) outside which every word has its mask
represented by the same $\theta$ at bounded level $D$. Then
$$
                       d\ge |J|. \tag{4}
$$
To prove this, the linked reconstruction lemma in slot $j$ expresses
$Q_jx_j$ modulo one as an integer combination of the masks outside
the hyperplane, with $1\le Q_j\le10^{50k_j}$ and coefficients bounded
by $10^{50k_j}$. For the empty set one may instead exclude any proper
hyperplane. Ignore words without a hit through relative position
$2\rho i$, whose **total** mask mass is $O(10^{-2\rho i})$.
For the others multiply by the product $L_j$ of their $q$ in (3).
Counting gives
$$
 \log_{10}L_j\le Da\min(10^K,O_{D,t}(a))=O_{D,t}(ci).
$$
Use the first bound when $i/10^K\ge\sqrt i$ and the second otherwise.
Consequently
$$
 \|L_jQ_j x_j-b_j\cdot\theta\|\le10^{-2\rho i+O_{D,t}(ci)}
$$
for integer vectors $b_j$ of size $10^{O_{D,t}(ci)}$, with the same
size bound on $L_jQ_j$. If $d<|J|$, take a nontrivial integer
dependence among the $b_j$ of size $10^{O_{D,t}(ci)}$, again by
minors. This contradicts (2) when $c$ is sufficiently small.

## Selecting a tuple outside a multiaffine zero set

Fix any nonzero polynomial $F$ affine in each slot separately.
Call tuples with $F\ne0$ eligible. They exist because the decimal
words affinely span their respective spaces. We show that some
eligible tuple passes (1).

Call a list of real numbers independent at level $\lambda$ if it
admits no nonzero integer relation of coefficient size at most
$10^{\lambda a}$ within $10^{-3\rho i+\lambda a}$ of an integer.
Put $M=10(t+1)$ and use levels
$\lambda_b=M^{(t+3)b}$ for $0\le b\le t$.
Suppose no eligible tuple is independent at level 1. The maximum
number of coordinates independent at level $\lambda_b$ in any
eligible tuple then decreases weakly from at most $t-1$.
For two consecutive levels $\lambda,\Lambda=M^{t+3}\lambda$ this
maximum is the same $R<t$.

Choose an eligible tuple with a set $B$ of $R$ coordinates independent
at level $\Lambda$. Take these masks as $\theta$, indexed by $B$,
with their unit formal vectors. Every other slot of this tuple has a
representation (3) at level $\lambda$, since adding it gives a relation
at level $\lambda$ which must involve the added coordinate.

We will replace individual words while maintaining eligibility.
The following elementary observation controls losses. Suppose $R$
masks in a tuple have representations at level $D\ge\lambda$ and
their formal vectors are independent. If $MD\le\Lambda$ they remain
independent at level $\lambda$. Indeed clear the product of their
denominators in any proposed relation. The resulting integer vector
on $\theta$ is nonzero by formal independence. Its coefficients are
at most $(t+1)10^{(tD+\lambda)a}$ and its distance error at most
$(t+1)10^{-3\rho i+(tD+\lambda)a}$, contradicting independence at
$\Lambda$. Thus any additional mask in the eligible tuple has a
representation at level $MD$, by taking a relation at level $\lambda$
on these $R+1$ masks and clearing the same denominators. These
arguments include $R=0$ with an empty list.

Mark every position outside $B$ and every basis position used with
nonzero coefficient in any of their formal vectors. For each marked
position $j$, the initial tuple is a witness that $j$ can be deleted
while retaining formal rank $R$. For a marked basis position, use a
nonbasis vector with a nonzero component there to replace it.

We maintain one eligible witness tuple for each marked position $j$,
retaining rank $R$ upon its deletion. In each witness the unmarked
slots are still their original basis vectors, and every marked slot's
formal vector is supported on the marked part of $B$. Fix the other
slots of a witness for $j$ and vary $w_j$ while keeping $F\ne0$.
The permitted alternatives are precisely all words outside a proper
affine hyperplane or all words. Each alternative has a representation
by the preceding observation, using a formal basis among the other
slots.

If some such representation has a nonzero component in an unmarked
position, perform this replacement and mark **all** those positions
in its support. The resulting tuple witnesses deletion of each newly
marked position. Indeed, before inserting the alternative, each such
coordinate was supplied only by its original basis vector, so the new
vector can replace that basis vector. The support invariant holds for
all stored witnesses. Keep the old witnesses for the other positions.
This operation increases the marked set, hence happens at most $t$
times. At each step the largest level needed for stored representations
grows by at most a factor $M$, leaving room for the final test of
alternatives under the chosen $\Lambda$.

At termination let $J$ be the marked positions. For each $j\in J$,
every eligible alternative in its witness has a representation on
the same sublist of $\theta$ indexed by $B\cap J$. This sublist has
length $|J|-(t-R)<|J|$, contradicting (4). This proves the claimed
selection and hence the tensor span.

## Consequences of joint separation

For a tuple satisfying (1), every nonconstant Fourier mode with
frequencies bounded by $H=10^a$ has normalized average over the
multiplier interval bounded by $10^{3\rho i}/(2\cdot10^{8\rho i})$,
by the geometric sum. Apply the [arc smoothing estimate](20261227-mask-translations.md#why-arcs-are-allowed)
in each coordinate. The single-coordinate boundary errors are
$O(1/H+H10^{-5\rho i})$ and the nonconstant terms of the smoothed
product cost $O_t(H^t10^{-5\rho i})$. This proves the discrepancy
bound since $(t+1)a\le \rho i$ for small $c$.

For the original digits put $u_j(n)=e_{w_j}(i+s_j+n)$, $m=2r$.
Suppose the asserted joint affine span fails. Shift the nontrivial
affine relation by $0,\ldots,m-r$ places. These linear parts are
independent since distinct shifts of a nonzero vector polynomial are
independent. Thus the matrix with $tm$ columns $u_j(n+b)$, $0\le b<m$,
and rows $0\le n<N-m$, has rank at most $tm-(m-r+1)+1=tm-r$.
Choose $P=\lceil(tm)^{4t}\rceil$. Evaluating all integer coefficient
lists in $[0,P]^{tm}$ on a basis of rows gives at most
$(tmP+1)^{tm-r}<(P+1)^{tm}$ images for large $i$. A collision supplies
integer polynomials $A_j$ of degree below $m$, not all zero, with
coefficients bounded by $P$ and
$$
 \sum_j(A_j(E)u_j)(n)=0 \qquad(0\le n<N-m),
$$
where $E$ denotes forward shift. If all $A_j(10)=0$, divide all by
$X-10$. The new integer sequence on the left grows by a factor ten
at each step on this interval, yet is bounded by $tmP$. It must
vanish throughout, as division does not increase coefficient bounds.
Repeat until some $h_j=A_j(10)$ is nonzero. Then
$|h|_\infty\le tmP10^m\le10^a$. Summing the cancellations against
$10^{-n-1}$ gives
$$
 \left\|\sum_j h_j y_j\right\|\le tmP\,10^{-(N-m)}<10^{-3\rho i},
$$
contradicting (1).

The [sparse decimal control](20261227-sparse-subspace.md) satisfies
the arithmetic input with only three recurrent pairs. It also shows
why the separation of starts matters. In a three-pair tail each
recurrent pair mask is a rational affine function of the shifted
decimal value, with bounded denominators by the [three-pair identities](20261227-mask-fields.md#what-three-pairs-imply).
Two such masks at the same start therefore obey a bounded integer
relation modulo one. The result gives no fourth adjacent pair and
no assertion that prescribed words occur.

## Choosing adjacent pairs successively

For $k_1=\cdots=k_t=2$ there is an additional conclusion, decreasing
$c$ if necessary. The slots can be filled one by one in any order.
At each step, conditional on the choices already made, there is a
menu of pairs containing both
$$
 ab,\ ab'\quad(b\ne b'),\qquad de,\ d'e\quad(d\ne d').
$$
Every item on this menu allows continuation by the same rule, and
every completed tuple passes all three tests. The order and whether
to ask for distinct followers or distinct predecessors can depend on
earlier choices. A menu has at least three items. If there are only
three then one pair belongs to both displayed branches.

Indeed, for any set $D$ of pairs with at most one outgoing or at most
one incoming edge per digit, there is an integer $q>0$ and an integer
function $f$ on digits with $10f(a)-f(b)=qa$ on $D$. For the outgoing
condition set $q=1$ first and solve over the rationals using columns
indexed by sources. The square matrix is strictly diagonally dominant.
For the incoming condition use columns indexed by destinations, giving
a determinant congruent to $\pm1$ modulo ten. Clear denominators.
The resulting constants are bounded absolutely by finiteness.
Telescoping gives
$$
 qx_j\equiv \sum_{ab\notin D}
       (qa-10f(a)+f(b))Y_{ab}(i+s_j)\pmod1 .
$$

After $l$ choices retain their mask values and the remaining $x_j$.
Require all nonzero integer combinations with coefficients bounded
by $10^{\alpha_l i}$ to have norm greater than $10^{-\gamma_l i}$,
where $\alpha_l=\beta 256^{-l}$ and
$\gamma_l=\rho/2+l\rho/(2t)$. This starts by (2). Take as menu $D$
every pair whose substitution at the next slot preserves the next
bound. For each excluded pair the violating relation must involve
its mask, by the previous bound. If either branch were unavailable,
use the displayed identity and multiply through by the product of
these at most 100 nonzero mask coefficients. Eliminating their masks
gives a relation on the previous list involving $x_j$ with nonzero
coefficient. The coefficient sizes and norm error are respectively
$$
 O(10^{101\alpha_{l+1}i}),\qquad
 O(10^{(101\alpha_{l+1}-\gamma_{l+1})i}).
$$
These contradict the bound at step $l$, since
$101\alpha_{l+1}<\min(\alpha_l,\rho/(2t))$. The final bound implies
(1) for small $c$, proving the claim. This is a successive choice
statement. It does not fix a single menu for all histories.
