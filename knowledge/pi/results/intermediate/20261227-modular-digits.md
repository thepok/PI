# Quadratic position patterns and the digit series of π

**Label** — `proof sketch`, conditional on
[Goel v2, Corollary 5.2](https://hexagonmath.org/2612.01582v2)
([author source, algebraic nome](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/blob/d6591488d029b86265fe9037ffc07b39081257b1/paper/nesterenko_five_number_conjecture_v3.tex#L897-L907)).
The 26 December revision uses the December period-monodromy and
Kummer-image preprints of OpenAI. This note checks the statement
and its application, without verifying that chain of inputs. See
also the [author's verification scope](https://github.com/david44hello/paper_nesterenko-five-number-conjecture-modular-schanuel/blob/d6591488d029b86265fe9037ffc07b39081257b1/README.md#lean-4-verification).

Use **one-based** fractional digits in a fixed integer base $b\ge2$.
For example, the following model is impossible for $\pi$. Start
with a periodic background. At every square $m^2$ add a fixed finite
window of changes, allowed to depend on $m^2$ modulo any fixed integer.
Permit any finite initial exceptions. The model still fails if it
is required only for a nonzero constant linear combination of shifts
of the digits, including combinations whose symbol vanishes at $b$.

The reason involves additive representation counts. Define
$$
 D_x(z)=\sum_{n\ge1}d_n(x)z^n,\qquad
 K=\mathbb C(z,E_2(z^2),E_4(z^2),E_6(z^2)),
$$
with normalized Eisenstein series written in the nome $q=z^2$.
Allow the following comparison series and their derivatives.
$$
 \Theta(z)=\sum_{m\in\mathbb Z^s,\ Q(m)\in\mathbb Z} c(m)z^{Q(m)}
 \tag{1}
$$
Here $Q$ is a rational quadratic polynomial with positive definite
quadratic part, and $c$ is periodic modulo a full-rank sublattice.
Negative exponents give only finite Laurent corrections.
For example, the coefficient of $z^n$ for $Q=m_1^2+m_2^2$ and $c=1$
counts all ordered signed representations as two squares.

**Claim.** $D_\pi,D_{\log b}$ are algebraically independent over $K$
and over its algebraic closure inside meromorphic germs. All the
series (1) and their derivatives are algebraic over $K$.

In particular no nontrivial constant linear combination of shifts
of the additive convolution powers of the digit stream, or of mixed
convolutions with the digits of $\log b$, can eventually equal
coefficients of a series algebraic over $K$. Here combine identical
terms first and require a nonzero filter on at least one monomial
of positive degree. Indeed convolution corresponds to multiplication,
and a forward shift by $j$ multiplies the generating series by $z^{-j}$
up to a Laurent polynomial. An eventual identity gives a polynomial
relation with coefficients algebraic over $K$. This is a statement
about sums of **positions**, with multiplicities and digit weights.
It supplies no independence of digits at a fixed lag.

## Specializing the five functions

The cited input at $q=b^{-2}$ with real $\log q=-2\log b$ gives
algebraic independence of $\pi,\log b,E_2(q),E_4(q),E_6(q)$ over
$\overline{\mathbb Q}$. Suppose that the five analytic functions
$D_\pi,D_{\log b},E_2(z^2),E_4(z^2),E_6(z^2)$ satisfy a polynomial
relation over $\mathbb C(z)$. Clear denominators. For its finite
monomial support, matching Taylor coefficients gives a homogeneous
linear system with rational rows. A finite row basis suffices.
Hence there would also be a nonzero relation with rational
coefficients. Divide its polynomial coefficients in $z$ by the
highest common power of $z-1/b$ and specialize at $z=1/b$.
At least one coefficient survives. Since $D_x(1/b)=x-\lfloor x\rfloor$,
this contradicts the cited input. Independence persists under
algebraic extension of the coefficient field by transcendence degree.

## Why quadratic position sums are included

Put $z=e^{\pi i\tau}$, $\Im\tau>0$. Diagonalize the quadratic part
of $Q$ over the rationals. Scaling the new basis vectors by positive
integers gives an integral matrix $U$ of nonzero determinant with
columns in the period lattice and divisible by a common denominator
of the coefficients of $Q$. On each of finitely many cosets
$m=r+Uk$, the weight and the fractional part of $Q$ are constant.
Discard nonintegral classes. Completing the square gives
$$
 Q(r+Uk)=v+\sum_j L_j(k_j+u_j)^2,\quad
 L_j\in\mathbb Z_{>0},\quad v,u_j\in\mathbb Q .
$$
Thus the series on this coset, up to a constant and an algebraic
factor $z^v$, is a product of $\theta_{u_j,0}(L_j\tau)$ where
$$
 \theta_{u,w}(\tau)=\sum_{k\in\mathbb Z}
 e^{\pi i\tau(k+u)^2+2\pi i(k+u)w}.
$$
Fractional powers here may be read in Puiseux series.

For rational $u,w$ the function $f=\theta_{u,w}^8$ has finite
orbit under weight-four slash by $\mathrm{SL}_2(\mathbb Z)$.
Translation takes the characteristic to $(u,w+u+1/2)$ up to a
root of unity. By Poisson summation inversion takes it to $(w,-u)$
with factor $(-i\tau)^{1/2} e^{2\pi iuw}$. These generate the group.
Characteristics reduce modulo integers, with all denominators and
orders of roots of unity bounded by constants depending on the
original denominators. See [DLMF, (21.5.9)](https://dlmf.nist.gov/21.5.E9).

For a positive integer $L$, the orbit of $f(L\tau)$ is still finite.
For each $\gamma\in\mathrm{SL}_2(\mathbb Z)$ write by row reduction
$$
 \operatorname{diag}(L,1)\gamma=
 \delta\begin{pmatrix}a&r\\0&d\end{pmatrix},
 \qquad \delta\in\mathrm{SL}_2(\mathbb Z),\quad ad=L,\quad
 a,d>0,\quad 0\le r<d .
$$
The transformed function is $d^{-4}(f|_4\delta)((a\tau+r)/d)$.
All these functions have expansions at infinity with algebraic
coefficients in nonnegative fractional powers of $q$.
Take the monic polynomial with the distinct orbit functions as roots.
The $j$th elementary symmetric coefficient is a holomorphic modular
form of level one and weight $4j$. Translation invariance removes
nonintegral powers. By the [level-one basis theorem](https://www.wstein.org/books/modform/modform/level_one.html#thm:mk_one_basis)
these coefficients lie in $\overline{\mathbb Q}[E_4,E_6]$.
This proves the assertion for (1). By
[Ramanujan's equations (30)](https://ramanujan.sirinudi.org/Volumes/published/ram18.html#p18_eq30)
the field $K$ is closed under differentiation. The same holds for
algebraic elements by differentiating a minimal polynomial in
characteristic zero.

## Word positions for actual π

For every nonempty finite set $S\subset\mathbb Z_{\ge0}$, choose
$|S|+1$ words $w$ in base $b$ forming an affine basis on those
positions. The choices can be made so that every nonempty mixed
product of their occurrence series
$$
 W_{S,w}(z)=\sum_{n\ge1}\mathbf1_{(d_{n+s}(\pi))_{s\in S}=w}z^n
$$
is transcendental even over $K(D_{\log b})$. One may mix different
shapes, repeat factors and change each set of starts finitely.
Thus these words recur, and the ordered counts of sums of positions
from their sets cannot eventually agree with the lattice counts (1),
their finite linear combinations, or the larger algebraic class above.

Apply the [finite-dimensional selection lemma](20261227-position-products.md#a-finite-dimensional-selection-lemma)
with $L=K(D_{\log b})$, $D=D_\pi$ and one family per shape.
If a set of words lacks an affine basis, take an affine form
$f(w)=c_*+\sum_{s\in S} c_sw_s$ vanishing on them with nonzero
linear part. Then
$$
 \sum_w f(w)W_{S,w}(z)=
 \left(\sum_{s\in S} c_sz^{-s}\right)D_\pi(z)+R(z),
 \qquad R\in\mathbb C(z)
$$
by shifting and correcting finite prefixes. The multiplier is
nonzero as a rational function. This gives the span condition, with
finite edits absorbed as polynomial translations of the slots.

The series result also holds **unconditionally** over $\mathbb C(z)$
alone, since rational-row descent and specialization at $1/b$ use
only transcendence of $\pi$ for $D_\pi$ alone. For actual values at
$1/b$ the [scalar statement](20261227-position-products.md) applies
under Goel with
$L=\overline{\mathbb Q}(\log b,E_2(b^{-2}),E_4(b^{-2}),E_6(b^{-2}))$,
since $\pi$ remains transcendental over this field. Arbitrary offsets
there may require polynomial weights. A basis is selected separately
for each version, and these statements give no joint algebraic
independence of the word masks.

For a joint version set $H=D_{\log b}/D_\pi$ and use $L=K(H)$.
Independence gives transcendence of $D_\pi$ over this field.
Include also word families for $\log b$, since recovering $D_{\log b}$
from their complementary masks recovers $D_\pi$ by division by $H$.
Thus one can choose bases for **both** inputs with every nonempty
mixed product transcendental over $K(H)$.

## Separating the weights of finite digit filters

Here is a further consequence for **one-variable** quadratics.
A quasi-polynomial is polynomial on each residue class for a fixed
modulus. There is no eventual identity
$$
 \sum_{i=0}^h P_i(n)d_{n+i}
 =p(n)+\sum_j\sum_{m\in\mathbb Z:\ Q_j(m)=n}c_j(m)
$$
where the digits are those of $\pi$, for complex polynomials $P_i$ not all zero, quasi-polynomials $p,c_j$
with arbitrary complex coefficients and finitely many positive-leading
rational quadratics $Q_j(m)=a_j(m-h_j)^2+v_j$.

Freeze the digit tuple, the residue for $p$, and for each quadratic
the signs present and residue of each integer root for $c_j$.
Substitute $T$ for $n$ and $h_j\pm\sqrt{(T-v_j)/a_j}$ for each root,
with positive radicals at large real $T$. Only finitely many resulting
expressions occur. They are integral over $\mathbb C[T]$ in the
finite extension adjoining the radicals to $\mathbb C(T)$. Each
nonzero expression has a nonzero polynomial norm, hence can vanish
at only finitely many large positive integers. Thus all patterns
encountered sufficiently late hold identically.

Take the normalized field trace. Each radical has trace zero, even
when some radicands are proportional. Each frozen root polynomial
is therefore replaced by its even part about $h_j$, a polynomial
in $T$ depending only on the root's residue. Extract a degree at
which some $P_i$ has a nonzero coefficient. This gives a nonzero
constant digit filter with periodic background and bilateral
quadratic sums weighted periodically in $m$, excluded above.
The separation uses the finite alphabet and makes no inference
about arbitrary solutions of differential equations.

This includes the opening example, by extending each weight at
positive $m$ evenly to negative $m$ and dividing by two. A one-sided
sequence of arbitrary weights on the square roots is outside this
argument. For example, the [independent square-position bits](20261227-shifted-blocks.md#a-single-control-missing-a-target-for-every-bounded-signed-sum)
are not required to have any period in the root. The finite-pattern
step also does not apply verbatim to higher-dimensional forms with
unbounded numbers of representations.

## Two tests for a fourth recurrent decimal pair

**Label** — `proof sketch`, conditional on [Goel v2, Corollary 5.2](https://hexagonmath.org/2612.01582v2).
Use one-based starts and the field $K=\mathbb C(z,E_2(z^2),E_4(z^2),E_6(z^2))$
above. Let $A,B$ be the generating series of strict descents and
strict rises of the decimal digits, and $P,J$ those of the literal
pairs $11,10$. Each start $n$ contributes $z^n$ to its series.
For $\pi$, either of the following would force at least
four recurrent pairs.

1. $A+z^2 B$ is algebraic over $K$.
2. $P(J-zP)$ is algebraic over $K$ and has infinitely many nonzero
   coefficients. Its coefficient at $n$ counts ordered starts of
   $11,10$ summing to $n$, minus ordered starts of $11,11$ summing to
   $n-1$. Neither count requires disjoint pairs.

Indeed a three-pair tail has a loop digit $a$ and an isolated digit
$a+h$ by the [pair classification](20261227-lag-two.md). The marker
series $M$ of $a+h$ is transcendental over $K$, since the digit series
is $hM$ plus a rational function. Modulo rational functions the two
directional masks are $M,z^{-1}M$ in some order, so the first expression
has nonzero slope in $M$. If $11$ is recurrent, it has slope
$-(1+z^{-1})$ in $M$, while $J$ has slope zero or $z^{-1}$. Hence
the second expression has degree two in $M$. If $P$ is a polynomial,
the product is either a polynomial or has degree one in $M$, since
$J$ is a polynomial or a crossing mask. This proves both implications.

### A mixed test with two individually transcendental masks

On a zero background independently choose, for every $m\ge3$, either
a single one at $m^2$ or a run of three ones centered there, with
equal probabilities. The rise and descent occur at $m^2-1,m^2$ or
$m^2-2,m^2+1$. Thus
$$
 A+z^2 B=(1+z)\sum_{m\ge3}z^{m^2},
$$
which is algebraic over $K$. In particular an elementary sufficient
condition for the first test is that eventually
$$
 \mathbf1_{d_n>d_{n+1}}+\mathbf1_{d_{n-2}<d_{n-1}}
 =\mathbf1_{n\text{ is a square}}+\mathbf1_{n-1\text{ is a square}}.
$$
Always choosing the single one gives exactly three recurrent pairs
and still meets this display. The implication for $\pi$ uses the
arithmetic input. With fair choices all four binary pairs recur almost surely.
Yet each of $A,B$ is almost surely transcendental over $K$. Each alone
recovers the independent bits. There are only countably many rational
coefficient series algebraic over $K$, since clearing denominators and
the rational-row argument above descend any relation to the countable
field $\mathbb Q(z,E_2,E_4,E_6)$ at the same arguments.

### A product identity without an affine relation

Let $S$ consist of nonnegative integers with base-four digits 0 or 1,
and write $U(z)=\sum_{s\in S}z^s$. On zeros put runs of two ones at
$8S+1$ and single ones at $16S+5$. Again all four pairs recur. Then
$P=zU(z^8)$ and $J-zP=z^5U(z^{16})$. Every nonnegative integer has
a unique representation as $s+2t$, $s,t\in S$, by separating the
binary places. Hence $P(J-zP)=z^6/(1-z^8)$. Using the two start
sets $\{8m^2+1:m\ge1\}$ and $\{8m^2+5:m\ge1\}$ instead gives the
theta target $z^6(\sum_{m\ge1}z^{8m^2})^2$.

In the original base-four example $1,P,J$ are linearly independent
over $K$. By the product identity it suffices to prove $U(z^8)$
transcendental over $K$. Write $z=e^{-t}$. By the
[Eisenstein transformation laws](https://public.websites.umich.edu/~pixton/papers/GWE.pdf#page=22),
each nonzero polynomial in the four generators of $K$ has leading
form $c\,t^a e^{-2\pi^2 N/t}$ as $t\downarrow0$, with $c\ne0$.
Indeed at $\tau=it/\pi$ inversion writes the Eisenstein series as Laurent
polynomials in $t$ with coefficients analytic in $e^{-2\pi^2/t}$,
and $z=e^{-t}$ is analytic in $t$.
After clearing a fixed power of $t$, expand first in the exponential
variable, then take the first nonzero Taylor term in $t$ of the
first surviving coefficient. A polynomial relation for $U(z^8)$
would therefore restrict the finite cluster values of
$\sqrt t\,U(e^{-8t})$ to the roots of a nonzero polynomial. Substitute
the scaled variable and retain the largest common asymptotic scale.

But at $8t=s4^{-n}$, for each $s>0$, separating the first $n$ base-four
places yields the limit
$$
 \sqrt{s/8}\,U(e^{-s})\,\mathbb E\exp(-s\sum_{j\ge1}\epsilon_j4^{-j}),
$$
with independent fair bits $\epsilon_j$. This continuous function is
nonconstant. Otherwise the measure obtained by translating the law of
the bit sum by each element of $S$ and summing would have Laplace
transform proportional to $s^{-1/2}$, hence density proportional to
$y^{-1/2}$ on the positive axis. Uniqueness follows by weighting by
$e^{-y}$ and using polynomial density in $e^{-y}$ on $[0,1]$.
The measure actually misses $(1/3,1)$, a contradiction.

Neither positive test has been established for $\pi$. The three-pair
control of independent blocks $11,12$ almost surely has a digit series
transcendental over $K$ by the same countability argument, so that
transcendence alone cannot supply either positive test.
