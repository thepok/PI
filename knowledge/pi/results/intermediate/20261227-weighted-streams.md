# Arbitrary fixed offsets by differentiating occurrence series

**Label** — `proof sketch`. The argument extends the method in
twinheterodox, [*Curve periods and low-complexity digit expansions*,
v1, Theorem 3 and Appendix A](https://hexagonmath.org/abs/2612.06146v1)
([source](https://hexagonmath.org/api/v1/works/2612.06146v1/source?path=curve-periods-and-digits.tex)).
Its extra step allows rational coefficients of sublinear logarithmic
height on the shifts. The arithmetic input is the
[curve-period Subspace Theorem, integer version](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace).
There is no local Lean verification or priority claim.

## What this gives for π

Let $b\ge2$ be an integer and $S=(s_1<\cdots<s_k)$ any fixed nonempty
list of nonnegative offsets. Write $d_i$ for the fractional digits of
$\pi$ in base $b$, indexed from zero. For each digit tuple $w$ set
$$
 e_w(i)=\mathbf1_{(d_{i+s_1},\ldots,d_{i+s_k})=w},\qquad
 X_{w,r}=\sum_{i\ge0}(i+1)^r e_w(i)b^{-i-1}.
$$
Write $p_v(n)$ for the number of distinct length-$n$ factors of $v$.
Let $D_v(C,M)$ denote the least Hamming distance from $v[0,M)$ to
a length-$M$ word over the digits of the given base having at most\n$Cj$ factors of length $j$
for every $1\le j\le M$.

* For every $C\ge1$ some integer $L$ works for all sufficiently large
  $n$ so that the words $w$ with $p_{e_w[0,Ln)}(n)>Cn$ affinely span
  $\mathbb R^k$.
* For every $C,A\ge1$ and all sufficiently large $M$, the words $w$
  with $D_{e_w}(C,M)>A\log M$ affinely span $\mathbb R^k$.
* Let $K$ be the field generated in all integer bases $a\ge2$ by
  $\sum_{i\ge0}(i+1)^r v_i a^{-i-1}$ for fixed integers $r\ge0$ and
  digit streams $v$ satisfying $D_v(C,M)\le C\log M$ at **every**
  sufficiently large $M$, with $C$ allowed to depend on the stream.
  There is a fixed affine basis of words $w$ such that for each of
  them some $X_{w,r}$ with $0\le r<k$ is transcendental over $K$.
  Each such stream has both $\limsup_n p_{e_w}(n)/n=\infty$ and
  $\limsup_M D_{e_w}(C,M)/\log M=\infty$ for every fixed $C$.
  The order $r$ may depend on $w$. The statement about arbitrary
  offsets leaves open whether every selected value can use $r=0$.

The affine bases in the first two claims may depend on the scale. These assertions concern
complexity, with no bound uniform in $S$ and no prescribed word.
The [late-interval extension](#late-intervals-and-short-intervals-of-errors)
also permits errors grouped into short disjoint intervals.

## Reconstruction at a multiple zero

Suppose a family of words is contained in a proper affine hyperplane.
Since the points are integral, there is a rational affine form
$f(w)=c_*+\sum_j c_jw_j$ vanishing on the family with some $c_j\ne0$.
Set $D(z)=\sum_{i\ge0}d_i z^{i+1}$ and $E_w(z)=\sum_{i\ge0}e_w(i) z^{i+1}$.
For $0<|z|<1$ one has
$$
 \sum_w f(w)E_w(z)=P(z)D(z)+R(z),\qquad
 P(z)=\sum_j c_j z^{-s_j},
$$
where $R(z)=c_*z/(1-z)-\sum_j c_jz^{-s_j}\sum_{i<s_j}d_i z^{i+1}$.
The rational function $R$ is regular at $z=1/b$. With $\Delta=z\,d/dz$,
let $r$ be the first index with $\Delta^rP(1/b)\ne0$.
Such $r<k$ exists by invertibility of the Vandermonde matrix on $-s_j$,
applied to the vector $(c_j b^{s_j})_j$. Leibniz's rule gives
$$
 \sum_w f(w) X_{w,r}
  =\Delta^rP(1/b)\,(\pi-\lfloor\pi\rfloor)+\Delta^rR(1/b).
 \tag{1}
$$
Thus the words outside the hyperplane recover $\pi$ using a single
order $r$. Ordinary evaluation can lose the entire $\pi$ term when
$P(1/b)=0$.

## Weighted field statement

Let $\mathcal F$ be the curve-period field in the cited preprint.
For a finite family of digit streams $v$ in possibly different bases $a$,
either of the following common-scale hypotheses suffices for the field
of all their polynomially weighted values
$\sum_{i\ge0}(i+1)^r v_i a^{-i-1}$, $r\ge0$, to be linearly disjoint
from $\mathcal F$ over $\mathbb Q$.

1. Along common pairs $(n,M)$ with $n\to\infty$ and $M/n\to\infty$,
   each $p_{v[0,M)}(n)\le Cn$.
2. At arbitrarily large common $M$, each $D_v(C,M)\le C\log M$.

Here $C$ is fixed. It suffices to handle a finite number of orders at a
time. The same disjointness holds for $K$ by taking finite subfamilies
in the second assertion. In particular $\pi$, a transcendental member
of $\mathcal F$, remains transcendental over each of these fields.

This proves the three claims above as soon as the weighted field statement
is established. Indeed, if the first fails, set $L=1,2,\ldots$ in turn
and take increasing failing $n$. On a subsequence the set of words passing
the strict test is fixed. Put this set in a rational hyperplane and apply
hypothesis 1 to all words outside the hyperplane with $M=Ln$. Equation
(1) contradicts disjointness. For the second claim repeat with hypothesis
2, increasing $C$ to cover $A$. For the third, if the words carrying at
least one transcendental $X_{w,r}$ for $r<k$ had deficient span, (1)
would make $\pi$ algebraic over $K$. Either finite limsup would place
all the weighted values of that stream in $K$, since uniform linear
complexity permits the stream's own prefixes as comparators.

## From words to bounded lists of weights

Write $h(x)$ for logarithmic height of a rational, with $h(0)=0$.
At scales $n\to\infty$ let $\mathcal R$ be the ring of sequences of
boundedly many terms $a u$ added together, where $h(a)=o(n)$ and
$u>0$ is a rational $S'$-unit with $h(u)=O(n)$. The finite prime set
$S'$ and term bound may depend on the sequence. Every ring element has
height $O(n)$ by clearing the bounded list of denominators.

For any finite list of weighted values $\theta_i$ we obtain rationals
$z_1,\ldots,z_D$ depending on $n$, of heights $O(n)$, chosen before
the precision $A$, such that for each positive integer $A$
$$
 \theta_i=\sum_{j=1}^D z_j P_{ij,A}+O_A(e^{-An}),\qquad P_{ij,A}\in\mathcal R.
 \tag{2}
$$
The same holds for any finite list of their rational polynomial
expressions by taking unions and products of lists. Approximants of
fixed numbers are bounded for each fixed $A$.

Indeed the cut construction in the cited preprint's appendix yields
an identity of series for a finite comparator $v$ padded by zeros,
$$
 \sum_{i<M}v_i z^{i+1}=\sum_\nu z^{s_\nu}Y_{\tau_\nu}(z).
$$
When $p_v(n)\le Cn$, there are $O(C)$ distinct $Y$ and $O(C)$ starts
per length-$n$ interval. The identity holds on $|z|<1$ because short
pieces are literal blocks, while long pieces are differences of two
eventually periodic series giving exactly the intervening block. Their
preperiods and periods have length $O(n)$. At $z=1/a$ each fixed
$\Delta^jY$ is bounded independently of $n$ by the geometric moment
sum and has height $O_j(n)$ by differentiating its rational expression
with denominator $1-z^p$ or $1$. Differentiation of each shifted term
gives a linear combination of these weights with coefficients
$\binom rj s_\nu^{r-j}a^{-s_\nu}$. For $s_\nu<Ln$ these belong to
$\mathcal R$ with fixed $L$. The remaining terms together cost
$O_{L,r,C}(n^r a^{-Ln})$. Choose $L\log a>A$.

Under hypothesis 1 use actual prefixes. Under hypothesis 2 the
common scale lemma in the cited preprint, applied to all errors
with multiplicity, gives $M^{1/4}/2\le n\le M^{1/2}$ with $O_L(1)$
errors in $[n,Ln)$ for every fixed $L$, independently of the later
precision choice. One can see this by maximizing the cumulative error
count before $2^j$ minus $(8B+1)j$ over $j\ge\lfloor(\log_2 M)/4\rfloor$
for total error bound $B\log M$, then taking $n=2^j$.
Store the weighted corrections before $n$ in one extra rational weight
per value of height $O_r(n)$. Later corrections before $Ln$ are
individual ring terms and the weighted tail has the same bound as above.
Thus (2) holds on common scales under either hypothesis.

## Eliminating a weight with small rational factors

We prove that (2) and $\sum_i\beta_i\theta_i=0$ for $\mathbb Q$-independent
$\beta_i\in\mathcal F$ force every $\theta_i=0$. Applied after clearing
denominators to polynomial expressions, this proves the weighted field
statement. We use the integer Subspace Theorem cited above in dimension
$m\ge2$. For fixed independent systems of $m$ forms at each place, with
coefficients in $\mathcal F$ at infinity and coordinate forms at the
finite primes $S'$, the nonzero integer vectors $X$ with
$$
 \prod_{v\in S'\cup\{\infty\}}\prod_{i=1}^{m}|L_{i,v}(X)|_v
 \le \|X\|_\infty^{-\epsilon}
 \tag{3}
$$
lie in finitely many proper rational subspaces for each $\epsilon>0$.

Assume some $\theta_i\ne0$. Take $D$ minimal among representations
(2) on all infinite subsequences. With $z_j=Z_j/B$ choose integers
$Z_j$ and $B>0$ bounded in absolute value by $e^{Cn}$ for some fixed
$C\ge1$. Fix $A>(2D+1)C+3$ and abbreviate $P_{ij}=P_{ij,A}$. Then
$$
 F_j=\sum_i\beta_i P_{ij},\qquad
 \rho=\sum_j Z_jF_j=O_A(e^{(C-A)n}).
 \tag{4}
$$

### Monomials and their growth

Use the finitely many terms $a u$ in these $P_{ij}$ as generators,
together with $2^n$, taking the union of their prime sets and $\{2\}$
as $S'$. Pad with zeros if necessary. By diagonal subselection, each
fixed rational polynomial in the generators is eventually zero or
eventually nonzero. Discard zero generators. Pass also to a subsequence
where each generator $x$ has a limiting rate
$g(x)=\lim_n n^{-1}\log|x|$, possible by its height bound. Rates add
on monomials.

**Different rates give a direct sum over $\mathbb Q$.** Indeed any
nonzero rational combination of monomials of a single rate $g$,
modulo eventual equality, still has rate $g$. Take a rational basis
$x_1,\ldots,x_t$ among the monomials in this combination and write
it as $\sum_i r_i x_i$, with $r_1\ne0$. The case $t=1$ is immediate.
If the assertion fails for $t\ge2$, the triangle inequality gives an
infinite subsequence with $|\sum_i r_i x_i|\le e^{(g-c)n}$ for some
$c>0$. Each monomial $x_i=a_i u_i$ still has $h(a_i)=o(n)$ and
$u_i$ an $S'$-unit of height $O(n)$.
Clear denominators by a common $Q=Q_SQ_0$ where $Q_S$ is supported on
$S'$ of height $O(n)$ and clears the $u_i$, and $Q_0$ of height
$o(n)$ clears the $a_i$. For each term,
$$
 |Qx_i|\prod_{p'\in S'}|Qx_i|_{p'}\le |Q_0a_i|\le e^{o(n)} .
$$
Use $(Qx_1,\ldots,Qx_t)$ in (3) with coordinate forms except for the
first at infinity, replaced by $\sum_i r_i X_i$. This gains a factor
$|\sum_i r_i x_i|/|x_1|\le e^{-cn+o(n)}$. The norm is at most
$e^{O(n)}$, so sufficiently small fixed $\epsilon>0$ yields a fixed
rational dependence on an infinite subsequence, contrary to the basis
choice and diagonal subselection. This proves the single-rate assertion.
In any sum over different rates the largest nonzero part now dominates.

Let $V_l$ be the rational space of sequences spanned by monomials of
degree at most $l$ modulo eventual equality, with the empty product
included. Choose a monomial basis $\mathcal B_l$ respecting this direct
sum. It remains linearly independent as sequences over $\mathcal F$.
Indeed, expand any proposed constant coefficients in a rational basis
of their finite rational span and use the rationality of the evaluations
at every $n$. The same observation and the diagonal choice show that
any fixed $\mathcal F$-polynomial in the generators is eventually zero
or eventually nonzero.

### Independent small forms

Each $P_{ij}$ lies in $V_1$. Let $q$ be the largest rate with a
nonzero component of some $P_{ij}$ and fix one such $j=j_0$. This
component survives in $F_{j_0}$ by independence of the $\beta_i$ and
rational evaluations. Also $q\ge-C$, since otherwise every
approximating sum in (2) at precision $A$ tends to zero.

Dimensions of $V_l$ grow at most polynomially in $l$ by counting
monomials. Choose $l\ge0$ with $d=\dim V_{l+1}\le2\dim V_l=2h$.
The extra generator $2^n$ ensures $d\ge2$. Use $m=Dd$ variables
$X_{j,y}$, $1\le j\le D$, $y\in\mathcal B_{l+1}$. For each
$x\in\mathcal B_l$ expand $xF_j=\sum_y c_{x,j,y}y$ in the basis
over $\mathcal F$ and form
$$
 L_x(X)=\sum_{j,y} c_{x,j,y}X_{j,y}.
$$
For rows of rate $g$, the highest possible rate in block $j_0$
is $g+q$. There the coefficient matrix has full row rank. Indeed
these rows represent multiplication by the nonzero component of
$F_{j_0}$ at $q$, which is eventually nonzero as a sequence.
Dividing an eventual zero relation by it would give a dependence among
the basis elements at $g$. Choose a nonsingular square minor for each
such group of rows. The selected columns are disjoint between groups,
and their union gives a block triangular nonsingular minor in block
$j_0$ by the ordered rates. Thus we can pair each row $x$ with a
distinct omitted coordinate $(j_0,y)$ of rate $g(x)+q$, and the $h$
forms completed by all other coordinate forms are independent.

### Cost and elimination

Clear denominators of the monomials $y=a_y u_y\in\mathcal B_{l+1}$
with $Q=Q_SQ_0$ as above. Apply (3) to the integer vector
$X_{j,y}=Z_j Qy$, using the completed forms at infinity and all
coordinate forms at every finite place. The vector is eventually
nonzero and its norm is at most $e^{Kn}$ for some fixed $K\ge1$.
For each coordinate its finite product is at most
$1/(Q_Su_y)\le e^{o(n)}/(Q|y|)$. A retained coordinate therefore costs
at most $e^{Cn+o(n)}$. A replacement row has value $Q x\rho$ by (4).
Paired with the finite factors of its omitted coordinate it costs at most
$$
 e^{o(n)}|\rho|\,|x/y|
 \le \exp\big((C-A-q)n+o(n)\big)
 \le \exp\big((2C-A)n+o(n)\big).
$$
Since $m\le2Dh$, the product in (3) is bounded by
$\exp(((2D+1)C-A)hn+o(n))\le e^{-n}$ eventually. All bases, forms
and dimensions here are fixed before taking this limit. Apply (3)
with $\epsilon=1/K$.

A fixed nonzero rational equation on an infinite subsequence gives
$\sum_j z_j R_j=0$ after dividing by $BQ$, with $R_j$ rational
linear combinations of the $y$. Some $R_D$, after renumbering,
is eventually nonzero by basis independence and the diagonal choice.
For **every** precision $A'$ on this subsequence the original
approximant equals
$$
 \sum_{j<D} \frac{z_j}{R_D}
 \left(R_D P_{ij,A'}-R_jP_{iD,A'}\right).
$$
The new rational weights have height $O(n)$ independently of $A'$ and
the parentheses belong to $\mathcal R$. This contradicts minimality
of $D$ and proves the weighted field statement.

## Scope of the control

The independent decimal blocks $11$ and $12$ pass the two quantitative
span tests by the [stride argument](20261227-occurrence-streams.md#scope-of-the-decimal-control). They
also pass the fixed weighted test using $r=0$. To see that the same
dimension argument applies to the larger $K$, fix base, order, bound
and threshold, rounding comparison bounds up to integers.
The possible prefixes of length $M$ of the generators'
input streams number $\exp(o(M))$. Their weighted tails are
$O_r(M^r a^{-M})$, so the set of generator values still has upper box
dimension zero. Finite products retain that property and countably
many Lipschitz charts of simple real algebraic roots cover the real
algebraic closure over $K$, as in the original control. The ordinary
stream values of the all-ones tuple and its single-$2$ variants each
have exponentially small cylinder masses by independence along a
fixed stride. Thus they avoid that closure almost surely. Only the
three decimal pairs $11,12,21$ recur in this control. No actual-π
target sign, fourth pair or V1 follows here.

## Late intervals and short intervals of errors

The quantitative statements persist on the [late intervals in the
occurrence-stream note](20261227-occurrence-streams.md#discarding-an-initial-segment).
For the first test this again follows by including the earlier starts
in the complexity bound. Here is a stronger version of the second.

Fix a function $g:\mathbb N_+\to\mathbb N_+$ with $g(i)/i\to0$, for
instance $g(i)=\lceil\sqrt i\rceil$. For $1\le u<M$, $Q=M/u$,
allow a comparison word of length $M-u$ with $p(j)\le Cj$ at every
length. Allow arbitrary errors within at most $A\log Q$ **disjoint**
integer intervals $[i,i+l)$ contained in $[u,M)$, where $l\le g(i)$.
For fixed $S,b,C,A,g$ and all sufficiently large $Q$, the tuples for
which **no** such comparison works affinely span $\mathbb R^k$.

Indeed suppose a fixed finite family admits these comparisons on common
intervals with $Q\to\infty$. Pad each comparator on the left with $u$
zeros, increasing the complexity bound to $(C+1)j$. Apply the dyadic
maximization of the linked proof to the combined multiset of **starts**
of the error intervals. It gives $uQ^{1/4}\le n\le uQ^{1/2}$ with
$O_L(1)$ starts on $[n,Ln)$ for every fixed $L$. At most one extra
interval per stream crosses $n$. After clipping the intervals to
$[n,Ln)$ every such piece has length $o(n)$. To see this, for any
$\epsilon>0$ the maximum of $g(i)$ for $i\le Ln$ is bounded by
$\epsilon Ln$ plus a constant depending on $\epsilon$.

As before the weighted corrections before $n$ are one rational weight
per value. In base $a$, a remaining piece of length $l'=o(n)$ starting
at $s$ contributes $a^{-s}$ times
$$
 \sum_{j=0}^{l'-1}(s+j+1)^r\,\delta_{s+j}\,a^{-j-1},
$$
where $\delta_i$ is the signed digit correction. The rational sum
has logarithmic height $O_{a,r,L}(l'+\log n)=o(n)$. Thus it is an
allowed small factor in $\mathcal R$. The part beyond $Ln$ again
contributes $O_{a,r,L}(n^r a^{-Ln})$. This verifies (2) with the
same independence from the requested precision. The disjointness
and reconstruction arguments therefore give the stated local result.
The initial segment can be arbitrary.

In the 11/12 example the same test still passes. At every sufficiently
large integer $n$, on $[n,2n)$ each selected indicator differs from
**every** linear-complexity comparator on at least $c n$ positions
for some $c>0$. Indeed on the independent stride of the earlier
control proof, any one comparator has probability at most
$$
 \left(\sum_{0\le j\le cn}\binom nj\right)
 q^{\lfloor n/P\rfloor-cn-O(1)}
$$
of at most $cn$ errors, for stride $P$ and larger atom probability
$q<1$. Choose $c$ small so this is exponentially small, using
$\binom nj\le(en/j)^j$ for $j>0$. The comparator count is
$\exp(o(n))$, so the union bound is summable. A comparison on
$[u,M)$ of the allowed kind would supply a scale $n$ as above with
only $O(1)$ intervals meeting $[n,2n)$ and hence $o(n)$ errors there.
The restricted comparator still has linear complexity, a contradiction.
This tests arbitrary fixed offsets with the same three recurrent pairs.
