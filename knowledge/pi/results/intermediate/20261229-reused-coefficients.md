# Reusing integer coefficients in approximations to π and its powers

**Label** — proof sketch, using the [integer Subspace Theorem for
curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
([external verification record](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)).
There is no local formalization or priority claim. All logarithms
without a base are natural.

The [shifted-block estimate](20261227-shifted-blocks.md#separation)
charges a cofactor at each occurrence. Likewise the simultaneous
estimate in [joint ranks](20261228-joint-ranks.md#two-forms-of-separation)
charges each term. Here **a cofactor used many times costs only once**,
even across numerators and a common denominator. The proof uses
the monomial spaces of [weighted streams](20261227-weighted-streams.md#eliminating-a-weight-with-small-rational-factors).
Taking successive dimensions arbitrarily close in ratio retains the
full exponent. A rank argument selects the coordinates to replace
after taking all rational dependencies into account.

## One product for a common denominator

Fix a finite prime set $S$, a bound on the number of terms and a
constant $C>0$. For $z\in\mathbb Z\setminus\{0\}$ write
$c_S(z)=|z|\prod_{p\in S}|z|_p$, with $|p|_p=1/p$.
An $S$-unit is a nonzero signed rational supported on $S$. Use the
logarithmic height $\log\max(|p|,q)$ for $p/q$ in lowest terms with $q>0$.

Let $1,\alpha_1,\ldots,\alpha_r$ be fixed real numbers in the
curve-period field, linearly independent over $\mathbb Q$. This
includes $1,\pi,\ldots,\pi^r$ by transcendence and
$\pi=4\int_0^1(1+x^2)^{-1}dx$. At scale $N$, take rational numbers
$T\ne0,W_1,\ldots,W_r$, each a sum of the allowed number of terms
$$
                        z u a ,
$$
where $z$ is a nonzero integer, $u$ an $S$-unit, both of height
at most $CN$, and $a$ a nonzero rational of height $o(N)$. Zero
terms may be omitted. Define
$$
       P=\prod_{d\in D}d,\qquad
       D=\{c_S(z):z\text{ occurs anywhere in these sums}\}.
$$
The set removes repetitions, including those from different
outputs. For every fixed $\epsilon>0$, eventually
$$
 P\prod_{i=1}^r\min\left(1,\left|\alpha_i-\frac{W_i}{T}\right|\right)
                              > e^{-\epsilon N}.                 \tag{1}
$$
The assertion holds along every sequence with these bounds, hence
uniformly for a prescribed sublinear bound on the heights of $a$.
The term count stays fixed as $N$ grows. Taking $r=1$ gives
$P|\pi T-W|>|T|e^{-\epsilon N}$ with no bound on cancellation in $T$.

### Monomials and rates

The cited theorem applies to a nonzero integer vector $X$ in fixed
dimension $m\ge2$ and $m$ fixed independent linear forms at each
place in $S\cup\{\infty\}$. In the version used here the finite
forms are coordinates and the infinite forms have coefficients
in the curve-period field. Whenever the product of all absolute
values is at most $\|X\|_\infty^{-\delta}$ for fixed $\delta>0$,
the vectors lie in a finite union of proper rational subspaces.
In both uses below a product at most $e^{-cN}$ and a sup norm at
most $e^{KN}$ suffice, with fixed $c,K>0$ and $\delta=c/K$.

Suppose (1) fails on a sequence $N\to\infty$. Write
$E_i=|\alpha_i-W_i/T|>0$. Pass to limits of
$N^{-1}\log^+(1/E_i)$ in $[0,\infty]$. Discard the indices with limit
zero and keep the original $P$ as an upper bound on the cost. The
remaining set $J$ is nonempty and for some $\kappa>0$ we have
$$
 E_i\le e^{-\kappa N}\ (i\in J),\qquad
              P\prod_{i\in J} E_i\le e^{-\epsilon N/2}.          \tag{2}
$$
Absorb signs and the $S$-parts of the integers into the units.
On a subsequence the distinct labels $d$ can be numbered with fixed
count and every term uses a fixed label index. Write each term as
$d g$ where $g$ is an $S$-unit times a rational of height $o(N)$.
Use all the $g$ as a fixed list of generators, each a sequence.
Each fixed monomial has the same form and height $O(N)$.

Work over $\mathbb Q$ modulo eventual equality. By diagonal
subselection every fixed rational linear combination of monomials
and of their products with the labels is eventually zero or
eventually nonzero. We may also suppose that
$$
                 \lambda(v)=\lim N^{-1}\log |v|
$$
exists for every monomial, for each label and for $T$. These are
finite limits by the height bounds and $T\ne0$. Let $V_l$ be the
span of monomials of degree at most $l$, including $1$.

We need a rate fact. If $x_1,\ldots,x_k$ are rationally independent
monomials as sequences and $\beta_j$ are fixed nonzero elements of
the real curve-period field, then
$$
             \lambda\Big(\sum_j\beta_jx_j\Big)
                         =\max_j\lambda(x_j).                   \tag{3}
$$
For $k=1$ this is immediate. Otherwise suppose there is a fixed
exponential loss along a subsequence, allowing an exact zero.
Clear denominators by $Q=Q_SQ_0$, where $Q_S$ is supported on $S$
with $\log Q_S=O(N)$ and $Q_0$ clears all the small rational
factors with $\log Q_0=o(N)$. For every $x_j$,
$$
             |Qx_j|\prod_{p\in S}|Qx_j|_p\le e^{o(N)} .
$$
Indeed the units and $Q_S$ cancel and the remaining integers have
size at most $e^{o(N)}$. Use coordinate forms at all places on
$(Qx_j)_j$, replacing a coordinate of maximal rate at infinity
by the row $(\beta_j)_j$. The row system is independent and the
product decreases by an exponential factor. The integer vector has
sup norm at most $e^{O(N)}$, so the cited theorem gives a fixed
rational dependence on an infinite subsequence. This contradicts
the diagonal choice and independence. The upper bound in (3)
follows by the triangle inequality.

### Rational rank at every size threshold

Choose $C_0\ge1$ with $\log P\le C_0N$. Since $\dim V_l$ grows
at most polynomially in $l$, choose fixed $l$ with
$$
              h=\dim V_l,\quad d'=\dim V_{l+1},
              \qquad d'/h\le 1+\epsilon/(4C_0).
$$
Otherwise the dimensions would grow exponentially. Take a monomial
basis $x_1,\ldots,x_h$ of $V_l$ ordered by decreasing rate. Choose
a monomial basis of $V_{l+1}$ and form **one rational basis**
$v_1,\ldots,v_m$ from the products of its members with the distinct
labels. At most $d'$ selected coordinates have any given label.
All rows below are expressed in this basis. In particular
$Tx_j,W_ix_j$ are fixed rational rows, since multiplying $x_j$ by
any generator lands in $V_{l+1}$.

Put $t_k=\lambda(T)+\lambda(x_k)$ and
$B_k=\{a:\lambda(v_a)\ge t_k\}$. For every $k$, the rational rows
$$
             Tx_j,\quad W_i x_j\qquad(j\le k,\ i\in J)          \tag{4}
$$
remain independent when restricted to $B_k$. Here the $Tx_j$ rows
are included once. Indeed a nonzero rational linear combination
evaluated on the full vector, divided by $T$, is
$$
 \sum_{j\le k} x_j\left(c_{j,0}+\sum_{i\in J}c_{j,i}\alpha_i\right)
       + O\left(e^{-\kappa N}\sum_{j\ \mathrm{active}} |x_j|\right),
$$
where a row index is active if some $c_{j,i}$ including $c_{j,0}$
is nonzero. Each active parenthesis is nonzero by rational
independence. By (3) the displayed expression has rate equal to
the largest active $\lambda(x_j)$, at least $\lambda(x_k)$. A
dependence on $B_k$ would express the original combination using
only finitely many coordinates of rates strictly below $t_k$,
which is impossible.

The restricted rational rows are therefore independent over
$\mathbb R$ too, by a nonzero rational minor. In particular the
$k|J|$ rows
$$
                       x_j(\alpha_i T-W_i)
                   \qquad(j\le k,\ i\in J)                     \tag{5}
$$
are independent on $B_k$, as each has its own $W_i x_j$ row in
(4). Choose $|J|$ pivot columns at each step $k$ from $B_k$.
Since $B_1\subseteq\cdots\subseteq B_h$, the previous columns
lie in $B_k$ and remain independent on
appending rows. Extend them to column rank $k|J|$ using the
restricted matrix. At the end the full minor is nonsingular and
each new column at step $k$ has rate at least $t_k$. Pair these
columns arbitrarily with the $|J|$ rows newly added at that step.
This only pairs factors in a product and imposes no condition on
individual diagonal entries.

### The product

Clear the denominators of the $v_a$ by a common $Q=Q_SQ_0$ as
above. For a coordinate with label $d$ the archimedean and finite
coordinate factors together cost at most $d e^{o(N)}$. Thus all
coordinate forms on $(Qv_a)_a$ have product at most
$P^{d'}e^{o(N)}$. At infinity replace the pivot coordinates by
(5), retaining every other coordinate. Independence follows from
the minor. For a row at step $k$ paired to column $a$ the replacement
ratio is
$$
                  \frac{|x_k T|E_i}{|v_a|}
                          \le E_i e^{o(N)} .
$$
Consequently the new product is bounded by
$$
       P^{d'-h}\left(P\prod_{i\in J}E_i\right)^h e^{o(N)}
                           \le e^{-\epsilon hN/4+o(N)} .
$$
All dimensions and forms are fixed and $m\ge (1+|J|)h\ge2$ by
(4). The nonzero integer vectors have sup norm at most $e^{O(N)}$.
The same integer Subspace Theorem again contradicts the choice of
rational basis, proving (1).

## How many integer digits must be stored?

Fix $b\ge2$ and let $S$ contain its prime divisors. Use a fixed
bound on the number of operations. From integer literals of
logarithmic height $O(N)$ construct expressions by addition,
subtraction and multiplication by $b^s$ for signed integer
$s=O(N)$. Intermediate expressions and literals may be reused.
Allow a final exact division by a nonzero expression. The numerator
and denominator each expand into boundedly many terms as in (1),
even with repeated doubling. No multiplication of two arbitrary
expressions or intermediate rounding is assumed.

* If the result approximates $\pi$ within $b^{-N}$, then the
  distinct cofactors of all nonzero literals satisfy
  $\sum_{d\in D}\log_b d\ge N-o(N)$. The ordinary total number of
  base-$b$ digits of the distinct literals is at least this large.
  The leading constant is attained by the literal
  $\lfloor b^N\pi\rfloor$ shifted by $-N$.
* For approximations to $\pi,\ldots,\pi^r$ with **one common
  denominator** and respective errors at most $b^{-N_i}$,
  $0\le N_i\le CN$, the bound becomes $\sum_i N_i-o(N)$.
  In particular it applies when the output prefixes are exact.
  Fixed other bases are allowed on adding their prime divisors
  to $S$ and measuring the costs in a common logarithmic unit.
* For a single target one can also use bounded sums of shifted
  periodic strings. A repeating block represented by an integer
  $A$ of length $p$ contributes $A/(b^p-1)$ before shifting.
  Clearing boundedly many such denominators expands every term
  into boundedly many shifted copies of its original literal.
  The same bound holds for periods and shifts $O(N)$, charging
  each reused $A$ only once. Arbitrary overlaps and carries do
  not affect this identity.

The common denominator matters for the general joint assertion.
For example $1,\pi,1/\pi$ are rationally independent, but
$p/b^N,b^N/p$ with $p=\lfloor b^N\pi\rfloor$ approximate $\pi,1/\pi$
within $b^{-N}$ using only $N+O(1)$ literal digits in total.

## One multiplier for signed sums of shifted blocks

For any nonzero integer $T$ of the indicated form, write $P_T$
for the product using only the terms of $T$. Take $W_i$ to be
a nearest integer to $\alpha_iT$. These integers have height
$O(N)$ and can be added as single terms, so we have
$P\le P_T\prod_i\max(1,|W_i|)\ll P_T|T|^r$.
As $E_i=\|\alpha_i T\|/|T|\le 1/2$, where $\|\cdot\|$ denotes
distance to an integer, (1) gives
$$
                 P_T\prod_{i=1}^r\|\alpha_iT\|
                                      \ge b^{-o(N)}.            \tag{6}
$$
Choose any fixed bound on the number of signed powers in
$U=\sum_j \sigma_j b^{s_j}\ne0$ with $\sigma_j\in\{-1,1\}$ and
$0\le s_j\le CN$ integral. For $1\le q\le b^{CN}$ apply (6) to
$T=qU$ with its displayed expansion, increasing the height bound
if needed. Its only cofactor is $c_S(q)$. Put
$$
       X_i=\sum_j\sigma_j\{b^{s_j}\alpha_i\},\qquad
       Y_i=b^{-N}\sum_j\sigma_j\lfloor b^N\{b^{s_j}\alpha_i\}\rfloor .
$$
Then
$$
             \prod_i\|q X_i\|\ge c_S(q)^{-1} b^{-o(N)}.          \tag{7}
$$
For $q\le b^{\theta N}$, $\theta<1/2$ fixed, this remains true
with $Y_i$. Each factor in (7) is at least $b^{-\theta N-o(N)}$
and its rounding error is $O(b^{-(1-\theta)N})$. For $r=1$ the
loss in the separation exponent is $\theta$, independent of the
number of shifts. Charging $q$ at each of $t$ occurrences would
give the loss $t\theta$ and require $(t+1)\theta<1$.

### Simultaneous prescribed prefixes

Fix $\eta>0$, $\gamma_i\ge0$ and $\Gamma=\sum_i\gamma_i<\eta$.
In every interval of $M\ge b^{\eta N}$ consecutive integers $q$,
the number satisfying $\{qX_i\}\in I_i$ for all $i$ is
$$
                  M\prod_i |I_i|\,(1+O(b^{-cN}))                \tag{8}
$$
for some $c>0$, uniformly for half-open circle intervals
$|I_i|\ge b^{-\gamma_iN}$ and all allowed signed sums. For $Y_i$
the same holds if $\Gamma+\max_i\gamma_i<1$. This gives one
multiplier serving all the prescribed prefixes, for example on
the same signed sums of blocks from $\pi,\pi^2,\ldots,\pi^r$.

For the real phases take fixed $\delta>0$ with
$\Gamma+r\delta<\eta$, set $H_i=b^{(\gamma_i+\delta)N}$,
$H=\prod_i H_i$, and use the determinant-one lattice
$$
         \left\{(q/H,(H_i(qX_i-p_i))_{1\le i\le r}):
                                      q,p_i\in\mathbb Z\right\}.
$$
Its shortest nonzero sup norm is at least $b^{-o(N)}$. Indeed a
vector shorter than one has $0<|q|\le H$, and the product of
its absolute coordinates is at least
$|q|\prod_i\|qX_i\|\ge b^{-o(N)}$ by (7), with the fixed height
bound enlarged as necessary. In fixed dimension this supplies
independent lattice vectors spanning a cell of diameter $b^{o(N)}$.
For an elementary proof, let $d=r+1$ and let $\rho\le1$ bound
the shortest norm below. Some translate of a cube of side $L$
has at least $L^d$ lattice points by averaging over a fundamental
domain. If the differences span dimension at most $d-1$, packing
Euclidean balls of radius $\rho/2$ in their affine span bounds
the count by $(1+2\sqrt d L/\rho)^{d-1}$. Taking
$L=C_d\rho^{1-d}$ with sufficiently large $C_d$ precludes this.

Lift each arc to one half-open real interval. The corresponding
box has side lengths $M/H$ and $H_i|I_i|$, all exponentially
large. Its lattice points count the desired integers, with a unique
choice of each $p_i$. In every coset of the sublattice generated
by the independent vectors, compare the tiled cells anchored in
the box to the box expanded or contracted by the cell diameter.
Summing over cosets cancels the index against the cell volume.
The relative boundary error is exponentially small, proving (8).

For truncated phases choose
$\Gamma<\beta<\min(\eta,1-\max_i\gamma_i)$. Partition the
multiplier interval into subintervals of lengths between
$\lceil b^{\beta N}\rceil$ and twice this quantity. In each write
$q=q_0+u$ with $u$ starting at zero. Keep the translation $q_0Y_i$
exact. Replacing $uY_i$ by $uX_i$ costs $O(b^{-(1-\beta)N})$,
exponentially smaller than every arc length. Apply the real result
to the translated arcs expanded and contracted by this error,
using $\eta'=\beta$ and slightly enlarged $\gamma_i$ still summing
to less than $\beta$. A full circle needs no expansion. Summing
proves (8) for the truncated phases.

The bounds count visits as the multiplier varies. They give no
prescribed target at multiplier one and no explicit divergence
rate for ordinary word complexity. The [sparse three-pair
control](20261227-sparse-subspace.md) has the same integer
Subspace Theorem over its extended coefficient field and is
transcendental. The proof therefore applies to its powers too.
