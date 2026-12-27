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

## Rank after discarding intervals

**Label** — `proof sketch`. Fix the word lengths as well as $t,C,\delta,\rho$
in the joint occurrence-mask result. One can choose $c>0$ independently
of the number of deleted intervals in the following strengthening.
For each fixed $R\ge1$ there is $\eta_R>0$ such that the same tensor
span holds when every passing tuple must retain full joint affine
span on the original digits after removing **any** $R$ intervals of
at most $\eta_R i$ starts each. The adjacent-pair menus also work
with this extra requirement. The rank window still has length
$r\asymp i$ with a constant independent of $R$.

In particular, for each fixed $R$ and large $i$, every nontrivial
affine predictor on the selected mask windows must fail at more
than $R$ locations separated by at least $\eta_R i/2$. Indeed,
repeatedly cover the earliest remaining failure by an interval to
its right. This applies also to the prediction that a selected
word is absent. In particular one can require a number of failures
tending to infinity by diagonalizing over $R$, without a specified
growth rate. The choice of tuple may depend on the deletion budget.

### A separation estimate with sparse corrections

Fix integers $t,B,R\ge1$ and a constant $C_0\ge1$. Let
$$
 T_l=\sum_{\nu=1}^R b_{l,\nu}10^{-v_{l,\nu}},\qquad
 b_{l,\nu}\in\mathbb Z,\quad |b_{l,\nu}|\le10^{g(i)},\quad
 0\le v_{l,\nu}\le C_0 i,\quad v_{l,\nu}\in\mathbb Z ,
$$
where $g\ge0$ is any fixed function with $g(i)=o(i)$.
For integers $q_j,A_l$ of absolute value at most $10^{C_0 i}$ and
integer shifts $0\le n_j\le C_0 i$, define
$$
 z=\sum_{j=1}^t q_j10^{n_j},\qquad W=\sum_{l=1}^B A_lT_l,\qquad
 P=\prod_j\max(1,|q_j|)\prod_l\max(1,|A_l|).
$$
For any fixed $\epsilon>0$, all sufficiently large $i$, and all such
choices with $z\ne0$ and $|W|\le10^{g(i)}|z|$, one has
$$
 \left\|\pi z+W\right\|P>10^{-\epsilon i}.
 \tag{5}
$$
In particular for $n_j=i+s_j$, $v_{l,\nu}\le5i$ as needed for the
mask problem, for any $\gamma>0$ and
$0<\alpha<\min(1/2,\delta/2,\gamma/(2(t+B)))$, taking all coefficients
at most $10^{\alpha i}$ and $q\ne0$ gives
$\|\pi z+W\|>10^{-\gamma i}$. Indeed $|z|\ge10^i$ by separation
and $|W|\le10^{\alpha i+o(i)}$. Take $\epsilon=\gamma/2$ and
$C_0\ge C+5$. The threshold may depend on $R,g$. The exponent
$\alpha$ need not.
The proof uses the [integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
and monomial amplification as in the
[weighted-stream argument](20261227-weighted-streams.md#eliminating-a-weight-with-small-rational-factors).

Suppose (5) fails along an infinite sequence and let $p$ be the nearest
integer. Then $|p|\le10^{o(i)}|z|$. Take as generators all the
$10^{n_j}$ and $b_{l,\nu}10^{-v_{l,\nu}}$ together with $10^i$.
By passing diagonally
to a subsequence each rational polynomial in the generators, $p,q,A$
is eventually zero or eventually nonzero. Discard zero generators.
Also arrange that every nonzero generator and each surviving
$p,q_j,A_l,z$ has a rate
$$
                 \omega(u)=\lim_i i^{-1}\log_{10}|u|.
$$
This is possible by the size bounds and integrality after clearing
powers of ten.

Use rational vector spaces of sequences modulo eventual equality.
Let $\mathcal B_m$ be a monomial basis of the span of monomials of
degree at most $m$ in the generators, including the empty product.
Any nonzero rational combination of basis monomials has the largest
rate appearing. Indeed each monomial is a power of ten times a nonzero
integer of size $10^{o(i)}$. For a group of terms of the same rate,
factor out the smallest power of ten and clear the fixed rational
denominators. The remaining nonzero integer has size $10^{o(i)}$.
Lower-rate groups cannot cancel this contribution.

Choose $\eta>0$ with $\eta C_0(t+B)<\epsilon/2$. Choose $m$ such that
$|\mathcal B_{m+1}|\le(1+\eta)|\mathcal B_m|=(1+\eta)h$,
possible by polynomial growth in $m$. Use a rational basis $\mathcal V$
among the sequences
$$
 pU\quad(U\in\mathcal B_m),\qquad
 q_jV,\ A_lV\quad(V\in\mathcal B_{m+1}).
$$
The dimension is at least two by using $1,10^i$ and any nonzero
$q_j$. Zero terms including a possible $p=0$ contribute no columns.
Express the following $h$
sequences in this basis as fixed linear forms
$$
 U\left(\pi z+\sum_l A_lT_l-p\right),\qquad U\in\mathcal B_m .
$$
Their coefficient matrix has the form $\pi C_1+D_1$ with rational
matrices, where the rows of $C_1$ represent $zU$.

There is a nonsingular $h$-column minor of $C_1$ on columns $\mathcal P$
such that
$$
 \sum_{v\in\mathcal P}\omega(v)\ge
 h\omega(z)+\sum_{U\in\mathcal B_m}\omega(U).
 \tag{6}
$$
Indeed for any threshold $\tau$ the rows with
$\omega(z)+\omega(U)\ge\tau$ stay independent on columns of rate
at least $\tau$. Otherwise a nontrivial rational combination of
their $zU$ would have rate below $\tau$ or vanish, impossible by
the monomial rate calculation. Greedily select independent columns
in decreasing order of rate. The number selected above each threshold
is their rank, proving (6) by ordering both lists. The same minor
of $\pi C_1+D_1$ is nonsingular by transcendence of $\pi$.

Clear the basis by a common power of ten of size $10^{O(i)}$.
Apply the integer theorem with coordinate forms at 2 and 5, and
coordinate forms at infinity except that the columns in $\mathcal P$
are replaced by the displayed $h$ forms. Before replacement, the
product at all three places costs at most
$$
 10^{h\omega(z)i+o(i)}P^{(1+\eta)h} .
$$
Indeed each power of ten cancels, leaving at most $|p|$, $|q_j|$
or $|A_l|$ times a $10^{o(i)}$ factor. Replacement multiplies this
bound by at most
$$
 P^{-h}10^{(-h\epsilon+\sum_U\omega(U)-\sum_{v\in\mathcal P}\omega(v))i+o(i)} .
$$
By (6) the resulting product is at most
$10^{-h\epsilon i+o(i)}P^{\eta h}\le10^{-h\epsilon i/2+o(i)}$.
The vector has size $10^{O(i)}$, so the theorem forces a fixed
rational dependence on an infinite subsequence. This contradicts
the diagonal choice and basis independence, proving (5).

### Transferring the estimate to word masks

In the joint selection proof, at every integer level $\lambda$ allow
each putative small relation an additive correction of at most
$\lambda$ terms $A_lT_l$ with $|A_l|\le10^{\lambda a}$ and $T_l$
as above. In (3) allow the same correction with $\lambda=D$.
The same activation proof works. Here are the details of the bounds.

* Clearing denominators from $R_0\le t$ representations at level $D$
  in a relation at level $\lambda\le D$ produces at most $tD+\lambda$
  correction terms. Each coefficient has size at most
  $10^{(tD+\lambda)a}$, since denominators of the substituted rows
  cancel individually. The $T_l$ themselves remain unchanged.
  Hence the level $MD$ used there suffices. All formal-vector
  independence arguments are unchanged.
* In (4) skip the first-hit counting argument and use **all** the
  at most $10^K$ words, since $K$ is fixed. Here $a=\lfloor ci/10^K\rfloor$
  eventually. Clearing all their denominators and applying the
  reconstruction identity costs at most $10^{O_{t,K}(ci)}$ in size
  and error and leaves at most $10^K D$ correction terms per slot.
  Eliminating $\theta$ by the minors as before thus gives at most
  $t10^K D$ terms with coefficient sizes $10^{O_{t,K}(ci)}$.
  This contradicts the consequence of (5) with $\gamma=\rho/2$ and $B$ fixed from
  the largest level. All choices of $c$ are independent of $R,g$.

Thus (1) holds even with one such additive correction. For the
adjacent-pair successive choice proof one can similarly allow
$101^{t-l}$ correction terms at step $l$, with the same coefficient
bound as for the other coordinates at that step. Start with (5)
and decrease $\beta$ accordingly. Each menu elimination multiplies
the number of terms by at most 100. This proves the asserted stronger
separation for every completed tuple.

### From sparse corrections to rank

First allow deletion of $R$ intervals of any given length bound
$f(i)=o(i)$, choosing $g(i)=\lceil2f(i)+4i^{3/4}\rceil$ in (5).
Suppose a nontrivial affine relation holds at all other starts.
In the previous rank proof now take
$$
 d=\lceil i^{3/4}\rceil,\quad m=r+d,\quad
 P=\left\lceil10^{i^{1/4}(\log(i+2))^2}\right\rceil .
$$
Keep rows $0\le n<N-m$ for which $[n,n+d]$ avoids the deleted
intervals. These rows have rank at most $tm-d$ by the $d+1$
shifted affine relations. Since $(tm)^{tm-d}<P^d$ eventually,
the same collision gives vector polynomials $A_j$ vanishing in
combination on the kept rows. All failures of cancellation lie in
at most $R$ intervals of length at most $f(i)+d$.

Each common division by $X-10$ preserves cancellation at a start
where the previous cancellation held for the next
$J=\lceil\log_{10}(tmP+1)\rceil$ consecutive starts including it,
by integer growth. Each division reduces the coefficient bound
by at least a factor nine. Thus the total enlargement on the left
of each exceptional interval and the loss at the right boundary
are at most $J\log_9 P=O(i^{1/2}\log^4(i+2))=o(d)$.
On the remaining range $0\le n<L$, $L=N-m-o(d)$, the final
integer sequence $b(n)=\sum_j(A_j(E)u_j)(n)$ vanishes off at most
$R$ intervals of length at most $f(i)+2d$. One may clip overlapping
intervals to disjoint pieces by taking them in start order and
retaining only the still uncovered part.

On such a piece $[u,v)$ its contribution to the decimal sum is
$$
 10^{-v}\sum_{n=u}^{v-1}b(n)10^{v-n-1}.
$$
The integer coefficient is bounded by $tmP10^{v-u}\le10^{g(i)}$.
Hence the negative of the sum of all these pieces is an allowed
single $T_l$. The remaining tail is at most $tmP10^{-L}<10^{-3\rho i}$.
As before the $A_j(10)$ form a nonzero vector of size at most
$10^a$. This contradicts the strengthened (1).

Finally if no $\eta_R>0$ worked, choose increasing failing $i_n$
with removal lengths at most $i_n/n$, allowing other data to vary.
Use $f(i_n)=\lceil i_n/n\rceil$ and zero otherwise. The preceding
result gives a contradiction. This proves the positive-fraction
statement with the same rank constant for every fixed $R$.
