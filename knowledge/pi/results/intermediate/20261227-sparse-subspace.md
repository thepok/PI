# A sparse decimal satisfying the integer Subspace Theorem

**Label** — `proof sketch`, conditional on the
[integer Subspace Theorem for curve periods](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L184-L200)
at a specialization in the original coefficient field. The extension
proved here is an argument on paper. It has no local Lean formalization.

Fix a countable real subfield $F$ of the
curve-period field, for instance $\mathbb Q(\pi)$. Write $P(x)$ for the
following property. The number $x$ is transcendental over $F$ and
the [integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
holds with archimedean coefficient field $F(x)[i]$. Explicitly, in every
dimension $d\ge2$ take independent rows $L_{v,j}$ at each place
$v\in\{\infty\}\cup S$ for any finite prime set $S$, with coefficients
in $F(x)[i]$ at infinity and algebraic over $\mathbb Q$ in
$\overline{\mathbb Q}_p$ at each $p\in S$. For every $\epsilon>0$ the
nonzero $X\in\mathbb Z^d$ satisfying
$$
 \prod_v\prod_{j=1}^d |L_{v,j}(X)|_v\le\|X\|_\infty^{-\epsilon}
 \tag{1}
$$
lie in finitely many proper rational subspaces.

* Almost every branch $x$ of the [distinct-differences tree](20261227-distinct-differences.md#a-tree-of-marker-choices)
  satisfies $P(x)$, under the equal conditional probabilities there.
  In particular one may retain all the repeated-coefficient, band,
  exceptional-interval, marker and lag conclusions of that construction.
* If only the allowed sites $A\subseteq\mathbb N$ are specified, some
  $x=3+\sum_{j\in A} b_j10^{-j-1}$, $b_j\in\{0,1\}$, satisfies $P(x)$
  if and only if $g_A(L)=o(L)$, where $g_A(L)$ is the longest run of
  positions outside $A$ in $[0,L)$. This assertion imposes no band tests.

The [weighted field proof](20261227-weighted-streams.md#weighted-field-statement)
uses just (1) for its archimedean field, with finite coordinate forms.
Thus $F(x)[i]$ is linearly disjoint over $\mathbb Q$ from each field of
weighted comparison values there, including its common-scale and late
interval versions. In particular $x$ stays transcendental even after
adjoining any one such field to $F$. Indeed clear denominators in a
putative polynomial relation over the compositum. Expand the finitely
many coefficients from the comparison field in a rational basis of
their span and use linear disjointness and transcendence over $F$.

On the tree, every fixed nonempty decimal shape of $k$ distinct
nonnegative offsets has
exactly $k+1$ recurrent words, namely zero and the $k$ unit vectors,
since the marker gaps tend to infinity. The ordinary value of the mask
of a unit vector at offset $s$ equals $10^s x$ plus a rational, since
the mask differs only finitely from the shifted digit stream. The
zero mask has coefficient $-\sum_s10^s$ instead. Thus **each** recurrent
mask already passes the field test at order zero. The same words must
pass each quantitative affine-span test for this shape eventually
with the test parameters fixed,
since the others have finite support. At every consecutive length only
the zero word branches on either side among recurrent words. At every
positive lag 11 occurs at most once. Consequently even (1) together
with these band estimates cannot force a fourth recurrent decimal pair
or a larger recurrent-word count. This is a control for those inputs.
No curve-period representation or exponential identity for $x$ is claimed.

## A rational quotient for each list of bounds

The strategy is related to [Breuillard and de Saxcé, §2](https://arxiv.org/pdf/2101.04055#page=21).
Here the exponent in the measure estimate may tend to zero. We give
the reduction explicitly.

It suffices to treat real archimedean rows. By multilinearity of the
determinant one can choose from each complex row its real or imaginary
part so the resulting rows are independent, and this only decreases
the product. Clear archimedean denominators to get a polynomial matrix
$L_\infty(z)$ over $F$ with nonzero determinant polynomial, evaluated
at $z=x$. Scale finite rows to have integral local coefficients. Fixed
factors are absorbed by decreasing $\epsilon$. All systems and positive
rational exponents now form a countable list.

Take $n=2^k$ and $e^{n/2}<\|X\|_\infty\le e^n$. For each system a
bounded number of lists of rational rates $t_{v,j}$ suffices to cover
(1) for large $n$ by
$$
 |L_{v,j}(X)|_v\le e^{t_{v,j}n},\qquad \sum_{v,j}t_{v,j}<0.
 \tag{2}
$$
Indeed the logarithms divided by $n$ are at most 2 eventually and sum
to at most $-\epsilon/2$. Truncate below at a sufficiently negative
integer, including zeros of forms, then round up on a sufficiently fine
fixed grid.

For a rational subspace $U\subseteq\mathbb Q^d$ let $w_v(U)$ be the
maximum sum of weights $-t_{v,j}$ over row subsets restricting to a
basis of $U^*$, extending scalars to $F(z)$ at infinity and to
$\overline{\mathbb Q}_p$ at $p$. Put $w=\sum_v w_v$. Choose $\delta>0$
with $\delta d<w(\mathbb Q^d)$. Minimize $w(U)-\delta\dim U$ over
rational subspaces. Only finitely many values occur. A minimizer $W$
is proper by comparison with zero.

Identify the quotient by $W$ with $\mathbb Q^q$ by an integral projection
$X\mapsto y$ of rank $q$. At each place sort rows by increasing $t$.
Retain pivots greedily whenever the rank on $W$ increases. From every
other row subtract a combination of earlier pivots so it vanishes on
$W$. These other rows give an invertible matrix $M_v$ on the quotient.
Keep their rates and clear denominators of the row operations at
infinity to get a polynomial matrix $M(z)$. For every prefix and
every $U\supseteq W$
the rank on $U$ is the number of pivots plus the quotient prefix rank
on $U/W$, by restriction to $W$. Greedy selection computes maximum
weight, since it maximizes rank at every prefix. Hence for all rational
$T=U/W$ the quotient weights satisfy
$$
 w_M(T)=w(U)-w(W)\ge\delta\dim T.
 \tag{3}
$$
Only rows of at least as large weight entered each subtraction. Thus
(2) implies $\|y\|\le C e^n$ and
$$
 y\in\Lambda_n=\{y\in\mathbb Z^q: |M_{p,j}y|_p\le C e^{t_{p,j}n}
                      \text{ for all }p,j\},\qquad
 \|D_n M(x)y\|\le C,\quad D_n=\operatorname{diag}(e^{-t_{\infty,j}n}).
 \tag{4}
$$
Here and below the rates in the quotient are indexed by the remaining
rows. A fixed $C$ suffices since the cleared combinations have polynomial
coefficients bounded on $[3,4]$. The lattice $\Lambda_n$ has full rank
since it contains a positive multiple of $\mathbb Z^q$.

## A single specialization for all subgroups

Fix an integer $D\ge1$ bounding the degrees of every minor of $M(z)$.
Choose a real algebraic $\alpha$ of degree greater than $D$ over the
field generated by the finitely many coefficients. Such degrees are
unbounded since that field is finite over a purely transcendental
extension of $\mathbb Q$, over which real algebraic numbers retain
their degrees. All ranks on all rational subspaces survive evaluation
at $\alpha$ by the minor expansion for a product.

For all sufficiently large $n$ every nonzero vector in
$D_nM(\alpha)\Lambda_n$ has norm at least $e^{\delta n/2}$. Otherwise
choose a rational subspace $T$ of least dimension $l$ containing
nonzero offending $y$ for unbounded $n$. In an integral lattice basis
of $T\cap\mathbb Z^q$ their coordinates have norm $e^{O(n)}$ by
invertibility at $\alpha$. Choose maximizing row bases on $T$ at each
place. Their product at these coordinates is
$$
 \ll \exp\big((-w_M(T)+l\delta/2)n\big)\le e^{-l\delta n/2}.
$$
In dimension one the product is bounded below by a positive constant
by the product formula for the integer coordinate. Otherwise the
[integer theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
at $\alpha$ applies with sufficiently small fixed exponent, as the
specialized archimedean coefficients are curve periods. A proper
rational subspace then contradicts minimality. By packing balls of
radius $e^{\delta n/2}/2$ in each subgroup's span modulo that subgroup,
every rank-$l$ subgroup of the image lattice has covolume
$\gg_q e^{l\delta n/2}$ in its span.

## A conditional bound on a finite prefix

Fix $L=2^{k+b}$ with $b$ large enough that
$\|D_n\| e^n10^{-L}=o(1)$. Write $x_L$ for the decimal truncation.
Declare a bad event if some $0\ne y\in\Lambda_n$ with $\|y\|\le C e^n$
satisfies $\|D_nM(x_L)y\|\le 2C+1$. Every solution outside $W$ in
(4) is detected for large $n$. Continue the prefix of length $L$ by
independent fair bits to give $Y$. By the bounded derivative of $M$,
the bad event implies $\|D_nM(Y)y\|\le 2C+2$ for every such continuation
of the offending prefix.

For the tree take $m=0$ and use its law through $L$. For prescribed
sites take fair independent bits on $A$ through $L$, conditioning on
any allowed prefix of length $m=2^{k-a}$, where $a$ is fixed large
enough that $Dm\log 10<\delta n/16$. In the first case let $g$ be
the maximum tile length through $L$, including the fixed initial tile,
so $g=O(n\log k/\sqrt k)$. In the second let $g=1+g_A(L)=o(n)$.
Both laws $\mu$ of $Y$ have the following estimates, uniform in $k$
and the conditioned prefix.

1. The law is doubling and on any support-centered ball of radius
   $R\le 3^q10^{-m}$, an interval of length $u\le R$ has measure
   $O_q((u/R)^s)$ times the mass of the ball, $s=(\log_{10}2)/g$.
   This is the [cylinder estimate](20261227-distinct-differences.md#measure-constants).
   Indeed for $j\ge m$ an allowed depth-$j$ cylinder has mass between
   $2^{-f(j)-1}$ and $2^{-f(j)}$ for $f(j)$ the number of completed
   choice tiles or free bits since $m$, counting the free continuation.
   Then $f(j')-f(j)\ge\lfloor(j'-j)/g\rfloor-1$ for $j'\ge j$.
   Compare the bounded numbers of cells at scales $u$ and $R$, using
   full mass above $10^{-m}$.
2. The support contains $D+1$ points separated pairwise by at least
   $c_D10^{-m-O_D(g)}$. Indeed $O_D(1)$ completed choices suffice,
   and the first differing 0/1 digit dominates all subsequent digits.

On such balls the norm of any nonzero vector of a bounded number
of degree-$\le D$ real polynomials is $(C',s/D)$-good, with uniform
$C'$. For a scalar polynomial take a point in the ball's support
with value in modulus at least half the supremum there. A value below
$\theta$ times that supremum must be closer to some complex root by a
factor at most $(2\theta)^{1/D}$ by factorization, for $0<2\theta<1$.
For this factor below $1/2$ the triangle inequality puts the input in
one of at most $D$ intervals of length $O_D(R\theta^{1/D})$. Apply
estimate 1, using the trivial bound for larger $\theta$ and constant
polynomials. For a vector use a coordinate attaining a fixed fraction
of the supremum.

Let $B$ be a ball of radius $10^{-m}$ centered at a support point,
containing the support. Work in the real line with the finitely many
real roots of $\det M$ removed. This remains a Besicovitch space
with the inherited metric, and the deleted points have zero mass.
For a basis matrix $A_n$ of $\Lambda_n$ put
$$
 h(z)=e^{-\delta n/4}D_nM(z)A_n .
$$
Every subgroup covolume is the norm of a polynomial vector of degree
at most $D$ by expansion of minors. For a subgroup of rank $l>0$ its
value at $\alpha$ is $\gg_q e^{l\delta n/4}$ by the specialization.
By Lagrange interpolation at the points in estimate 2, this value
is at most $O_{\alpha,D}(10^{Dm+O_D(g)})$ times the supremum over
the support, using continuity at any deleted points. Hence all these
suprema exceed 1 for large $n$, uniformly in the subgroup.

Apply [Kleinbock, Theorem 2.2](https://arxiv.org/pdf/math/0508517#page=9)
with $\rho=1$ and short-vector threshold $e^{-\delta n/8}$. The
Federer and goodness conditions hold on $3^q B$ by the estimates above,
and its prefactor is independent of the goodness exponent. A bad event
forces a vector below this threshold in $h(Y)\mathbb Z^q$ for large
$n$. Thus the conditional bad probability is
$$
 \ll \exp(-c n/g)
 \tag{5}
$$
for some fixed $c>0$. In the tree case this is summable in $k$.
Borel–Cantelli and countable intersection prove the first assertion,
since the law is nonatomic and $F$ countable. The bounded-height
exceptions fit in finitely many lines.

## Arbitrary prescribed sites

In the second case (5) tends to zero, uniformly in the prefix.
Use the [finite-stage avoidance argument](20261227-distinct-differences.md#arbitrarily-sparse-supports-under-the-repeated-coefficient-estimate-alone).
Enumerate the rate systems by $t\ge1$, also including one test per
real number algebraic over $F$ that forbids agreeing with it through $L$
digits. Such agreement has conditional probability $o(1)$ since
there are unboundedly many free positions in $[m,L)$. For these tests
one may just take $a=b=1$ and test whether the given number belongs
to $[x_L,x_L+10^{-L}/9]$.

Attach each test to stage $j=k+b_t$, with $w_t=a_t+b_t$. Start each
late enough that $j\ge\max(t,w_t+1)$ and the bad probability given any
prefix through $2^{j-w_t}$ digits is at most $2^{-w_t-t-2}$. If $F_j$
denotes avoiding every retained event through stage $j$, the loss
at stage $j$ is at most $\sum_{t\ {\rm active}}2^{-w_t-t-2}\Pr(F_{j-w_t})$.
Induction from $\Pr(F_0)=1$ gives $\Pr(F_j)\ge\Pr(F_{j-1})/2$, since
$\Pr(F_{j-w_t})\le2^{w_t-1}\Pr(F_{j-1})$. Compactness of the nested
nonempty finite unions of cylinders gives a point satisfying $P(x)$.

Conversely, a zero run of length $\ge c i$ beginning at arbitrarily
large $i$ gives an integer $p$ with $|10^i x-p|\le10^{-ci}$. Take
$(10^i,p)$ in (1) with archimedean forms $X_1,xX_1-X_2$ and finite
coordinate forms at 2 and 5. Their product is at most $10^{-ci}$.
The slopes tend to the irrational $x$, contradicting the finite union
of rational lines. As there is no infinite zero run, this proves the
necessity of $g_A(L)=o(L)$.


## Badly approximable three-pair controls of full graph dimension

**Proof sketch (2026-12-31).** Bad approximability and the full
integer Subspace Theorem property $P(x)$ need not be obtained on
different comparison numbers. Let $K$ be the set of numbers in
$[0,1]$ with digits 1 and 2, forbidding 22. Conditional on the
same external integer theorem used above, 
$$
 \dim_H\{x\in K\cap\mathrm{BA}:P(x)\}
     =\dim_H K=\frac{\log\varphi}{\log10},
 \qquad \varphi=(1+\sqrt5)/2.
$$
The intersection can have any prescribed finite prefix instead
(by attaching the tail after that prefix). In particular all
its irrational members have exactly the recurrent pairs
11, 12 and 21. This is stronger than obtaining BA and
$P(x)$ on separate sets, or obtaining only irrationality
exponent two on the same set. No assertion that these numbers
are curve periods is involved.

**A regular subset with a uniform BA constant.** Fix a tile length
$L\ge4$, $B=10^L$, $r=B^{-1}$. Use all length-$L$ words beginning
and ending in 1, with no 22. Their number $M=F_L$ follows by
the binary-word recurrence ($F_1=F_2=1$). The hull of a tile
prefix with integer value $A$ at depth $j$ is contained in
$$
 I_{A,j}=r^j[A+1/9,A+2/9].
$$
Distinct children at depth $j+1$ have gaps at least
$(8/9)r^{j+1}$. Fix any one initial tile, put
$H_j=\tfrac12 r^{-j/2}$ and $\kappa=r^2/100$.
At a depth-$j$ parent, $j\ge1$, consider all reduced rationals
$p/q$ with $H_{j-1}<q\le H_j$.
Distinct such rationals are at distance at least
$H_j^{-2}=4r^j$. The window within distance
$$
 R_j=\kappa/H_{j-1}^2=r^{j+1}/25
$$
of the parent interval has length strictly below $4r^j$,
so there is at most one candidate. Its closed
$R_j$-neighborhood can meet at most one child interval,
since $2R_j<(8/9)r^{j+1}$. Discard that child if necessary,
then retain exactly $M-1$ of the other children. All
denominator ranges are processed ($H_0=1/2$), and every
point of the resulting compact set $E_L$ satisfies
$|x-p/q|\ge\kappa/q^2$ for all rational approximants
(reducing a fraction can only strengthen the bound).

The equal-branch probability on $E_L$ is Ahlfors regular
of dimension
$$
 s_L=\frac{\log(M-1)}{L\log10}>0.
$$
Indeed level-$j$ cylinders have mass $(M-1)^{-(j-1)}$,
diameter at most $r^j$ and separation comparable to $r^j$.
A ball between two successive scales meets a bounded number
of cells at the coarser scale, and a centered ball contains
the complete cell at a finer scale. Thus the upper and
lower power bounds have fixed constants (depending on $L$),
even though the retained children vary by parent. This uses
a fixed BA constant, not an iteration of constants tending
to zero.

**Subspace property on the same regular set.** More generally,
for any compactly supported Ahlfors $s$-regular probability
with $s>0$ on the real line, $P(x)$ holds almost everywhere
under the external integer theorem. Use the rational quotient,
the rate list, and the common algebraic specialization above,
through (4). The fixed regular law replaces the finite-prefix
law in (5); no truncation of $x$ is necessary. For each rate
system use a single fixed ball containing the support, with
center in the support. Ahlfors regularity gives Federer bounds
and, in a support-centered ball of radius $R$, an interval of
length $u\le R$ has relative mass $O((u/R)^s)$, with uniform
constants on the fixed enlarged ball (also for radii above
the support diameter). The polynomial root argument above
then gives uniform $(C,s/D)$ goodness for the norm of every
polynomial vector of degree at most $D$.

Choose $D+1$ distinct support points once and for all.
For every subgroup the corresponding polynomial vector of
covolume coordinates, after scaling by $e^{-\delta n/4}$ as
in $h(z)$ above, has norm
$\gg e^{l\delta n/4}$ at the common specialization $\alpha$
(rank $l$). Fixed-point Lagrange interpolation gives a
constant-factor bound of this value by the supremum on the
support, uniformly in the subgroup and $n$. Thus the
required suprema are at least 1 for large $n$. The finite
roots of $\det M$ can be deleted from the metric space
without changing the measure. By
[Kleinbock, Theorem 2.2](https://arxiv.org/pdf/math/0508517#page=9)
the measure of the exceptional short-vector event with
threshold $e^{-\delta n/8}$ is $O(e^{-s\delta n/(8D)})$.
Every solution outside the rational subspace $W$ in (4)
gives such a short vector for all sufficiently large $n$.
This bound is summable for $n=2^k$. Apply Borel--Cantelli
and the countable rate-system intersection, also removing
the countably many numbers algebraic over $F$. This proves
the asserted almost-everywhere property without presuming
that an arbitrary full-dimensional BA set itself supports a
regular measure.

Apply this to $E_L$. The full-measure part has dimension $s_L$
by the upper regular bound, and $s_L\to\log\varphi/\log10$.
The reverse inequality follows by counting all admissible
words in $K$. Translating and scaling by a rational affine
map to attach a finite prefix does not change $F(x)$,
preserves dimension, and preserves BA with an adjusted
constant. Irrationality rules out finitely many 2's, so both
cross pairs recur; 11 occurs at every tile seam. The fourth
pair is absent. This construction does not preserve the
distinct-differences tree's extra sparse-band conditions.

Independent finite integer controls used bases 3, 5 and 10
(with the analogous hull $[1/(b-1),2/(b-1)]$), lengths
4 through 12 (27 Fibonacci counts, 1,089 gap comparisons).
In five bounded branching experiments, 89 parents were
tested against 1,039,923 candidate denominators, finding
26 nearby reduced rationals and removing 22 child intervals;
the required branch count survived at every parent. These
are checks of the elementary pruning rule, not a local Lean
formalization of the metric argument.

**Boundary.** The relevant external input already used for
$\pi$ is the [independently checked integer Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace).
Even strengthening its real-place Diophantine consequences
by the unproved assertion that $\pi$ is badly approximable
cannot by itself force four recurrent pairs. Neither the
regular control nor the theorem about it supplies a specific
signed digit occurrence in $\pi$. Do not extend these
regular comparison sets merely to add further generic
Diophantine properties; an actual target-selecting
period identity or estimate is still required.

Research funded by Marcel Richter (thepok).
