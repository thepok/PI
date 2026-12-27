# Separation and coverage by sums of shifted digit blocks of π

**Label** — `proof sketch`. The arithmetic input is an external preprint.
There is no local Lean verification or priority claim here.

Let $b\ge2$ be a fixed integer base, $t\ge1$ a fixed integer, and $C>0$
fixed. For $0\le s\le CL$ integral define
$$
 x_s=\{b^s\pi\},\qquad W_s=\lfloor b^Lx_s\rfloor,\qquad y_s=W_s/b^L .
$$
Thus $W_s$ is the integer encoded by the $L$ fractional digits beginning
at zero-based position $s$, with leading zeros allowed. Write $\|x\|$
for distance to the nearest integer.

## Separation

For $0\le\alpha<1/(t+1)$ and every $\epsilon>0$, all sufficiently large
$L$ satisfy the following uniformly. For $r\le t$ and integers $h_j$
with $0<|h_j|\le b^{\alpha L}$, put $T=\sum_{j=1}^r h_j b^{s_j}$.
Unless $T=0$,
$$
 \left\|\sum_{j=1}^r h_j y_{s_j}\right\|
 > b^{-(t\alpha+\epsilon)L}.
 \tag{1}
$$
In integer units the distance from $\sum h_j W_{s_j}$ to $b^L\mathbb Z$
exceeds $b^{(1-t\alpha-\epsilon)L}$. No gap condition is needed in (1).

In particular, for fixed $m$ the sums of $m$ distinct blocks indexed by
different $m$-element subsets of $\{0,\ldots,\lfloor CL\rfloor\}$ are
separated modulo $b^L$ by more than $b^{(1-\epsilon)L}$, for large $L$.
Take $t=2m$, cancel common terms and use uniqueness of expansions with
digits 0 and 1 to rule out $T=0$. This includes pair-sum separation.
The exception in (1) matters. The combination $bW_s-W_{s+1}$ is within
$b-1$ of a multiple of $b^L$ by the shift identity.

**Proof.** Use [Mick Darling, *Linear Forms with Curve-Period Coefficients
and Separation of Digit Blocks*, v1, Theorem B](https://hexagonmath.org/2612.03455v1)
([source, §1](https://hexagonmath.org/api/v1/works/2612.03455v1/source?path=main.tex)).
The preprint derives its bound from OpenAI's
[curve-period Subspace Theorem](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace).
Use the repeated coefficient $\pi$ (a real curve period), the finite set
$S$ of primes dividing $b$ and integer inputs $u_j=h_j b^{s_j}$.
The theorem allows rational dependence among coefficients. For $p$ a
nearest integer to $T\pi$, the form $T\pi-p$ is nonzero by irrationality.
With $H=\max(|p|,\max_j|u_j|)$, for each fixed $\eta>0$ the theorem gives
$$
 |T\pi-p|\prod_j c_S(|u_j|)>H^{-\eta}
$$
for sufficiently large $H$, where $c_S$ removes all prime factors in $S$.
The product is at most $b^{t\alpha L}$ and
$H\le b^{(C+\alpha+1)L}$ for large $L$. Bounded heights give only finitely
many nonzero values, and only finitely many $r$ occur. Taking $\eta$
sufficiently small proves the real-phase bound
$\|T\pi\|>b^{-(t\alpha+\epsilon/2)L}$. This part works for any fixed
$\alpha\ge0$. For (1) we may reduce $\epsilon$ so that
$t\alpha+\epsilon<1-\alpha$. Rounding costs at most
$t b^{-(1-\alpha)L}$, proving (1).

## Simultaneous targets at nearly the average spacing

Fix $\alpha>0$, $0<\gamma<t\min(\alpha,1/(t+1))$, $\sigma>\gamma/t$ and
$B=\lfloor b^{\alpha L}\rfloor$. Choose offsets
$s_1<\cdots<s_t\le CL$ with $s_{j+1}-s_j\ge\sigma L$ and $s_1\ge0$.
Let $y=(y_{s_1},\ldots,y_{s_t})$. There exists $c>0$ such that for every
half-open circle arc $J$ of length $|J|\ge b^{-\gamma L}$,
$$
 \#\{a\in\{0,\ldots,B-1\}^t:\{a\cdot y\}\in J\}
 = B^t |J|\,\bigl(1+O(b^{-cL})\bigr).
 \tag{2}
$$
The estimate is uniform over these offsets and arcs. At each $L$, the
same multiset of weighted sums hits **every** prescribed prefix of
length $\lfloor\gamma L\rfloor$, including words starting with zero.
The number of representations per prefix is asymptotic to
$B^t b^{-\lfloor\gamma L\rfloor}$. One may also prescribe any subset
of positions inside that prefix by summing disjoint cylinders.
The weights may vary with the target. For $\gamma>t\alpha$ there are
eventually more words than coefficient vectors.

**Proof.** Choose $\gamma/t<\beta<\min(\alpha,\sigma,1/(t+1))$ and $H_0=b^{\beta L}$. Use
the determinant-one lattice in dimension $d=t+1$
$$
 \Lambda=\{(a/H_0,H_0^t(a\cdot y-p)):a\in\mathbb Z^t,\ p\in\mathbb Z\}.
$$
For each small fixed $\delta>0$ the shortest nonzero sup norm is at least
$\rho=b^{-\delta L}$ for large $L$. Indeed a smaller vector would have
$a\ne0$ and $|a_j|<H_0$. Then $\sum a_j b^{s_j}\ne0$ by reducing at the
lowest occupied power of $b$ modulo the next power gap, since the first
nonzero coefficient has modulus less than $b^{\sigma L}$. For a single
occupied power the conclusion is immediate. Apply (1) with $\beta$ in
place of $\alpha$ and $\epsilon=\delta$ to contradict the last coordinate.

By [Minkowski's second theorem, §6.3](https://pub.math.leidenuniv.nl/~evertsejh/Minkowski.pdf#page=6)
for the sup norm cube, the product of successive minima is at most one.
Hence there are $d$ independent lattice vectors of sup norm at most
$\rho^{-t}$. The parallelepiped they span has sup diameter at most
$R=d\rho^{-t}$. They need only generate a sublattice. In every coset
of that sublattice the half-open cells tile space, each anchored at one
point of the coset. For an axis-parallel box, expanding and contracting
its faces by $R$ bounds the count times the cell volume above and below.
Summing over cosets cancels that volume against the index, since
$\det\Lambda=1$.

Represent $J$ by $[u,u+|J|)$ on the real line, even across a wrap.
The box $[0,B/H_0)^t\times H_0^t[u,u+|J|)$ counts exactly the vectors
in (2), with one possible integer $p$ per hit. Its volume is $B^t|J|$.
The shortest side is at least
$\tfrac12 b^{L\min(\alpha-\beta,t\beta-\gamma)}$ for large $L$.
Choose $t\delta<\min(\alpha-\beta,t\beta-\gamma)$. The relative volume
change from moving each face by $R$ is then exponentially small, as claimed.

The same argument with $x_{s_j}$ instead of $y_{s_j}$ allows $0<\gamma<t\alpha$ because it uses no rounding. The resulting
circle points are precisely $\{(\sum_j a_j b^{s_j})\pi\}$.

## Edit distance from concatenated fragments of other multiples

**Label** — `proof sketch`. Here $b$ is fixed, in particular $b=10$
is allowed. Fix $0<\delta<1$, an integer $t\ge1$ and $C\ge1$.
At length $N$ put $R_0=N^{1-\delta}$. Allow any nonzero integer
multiplier of the form
$$
 m=\sum_{\ell=1}^{r} c_\ell b^{u_\ell},\qquad
 1\le r\le t,\quad 0\le u_\ell\le R_0,\quad |c_\ell|\le b^{R_0},
$$
where coefficients and exponents are integers. Denote the one-sided
fractional digit stream of $\{m\pi\}$ by $D_m$, indexed from zero.
Fix any such source multiplier $m$, including $m=1$. Form a finite
comparison word $v$ by concatenating nonempty contiguous fragments
of streams $D_{m_j}$ with the same multiplier bounds, where
$m_j/m\notin b^{\mathbb Z}$ for each fragment. This excludes copies
of the source aligned by shifting positions. The choices, lengths
and number of fragments may all depend on $N$. With $a_j$ the start
of fragment $j$ in $v$, allow its start $r_j$ in $D_{m_j}$ to be
any integer satisfying
$$
 0\le r_j\le C(a_j+R_0).
$$
Cuts in the comparison word are arbitrary. Let $J$ count its internal
cuts and let $E$ be the unit-cost edit distance from $D_m[0,N)$ to
$v$ (insertions, deletions and substitutions). Uniformly over all such
data,
$$
 E+J=\omega(\log N).
$$
In particular, even $O(\log N)$ freely placed cuts require
$\omega(\log N)$ edits. The notation means that the infimum of
$(E+J)/\log N$ tends to infinity for the fixed parameters.

To prove this fix any constant $K>0$ and suppose $E+J\le K\log N$.
In each full dyadic band (with $R$ a power of two) $[R,2R)$ with
$N^{1-\delta/2}\le R$ and $2R\le N$, pack $M$ disjoint source
blocks of length $L=\lfloor R/M\rfloor$ for any fixed integer
$M\ge1$. Charge a block if an optimal alignment substitutes or deletes
one of its letters or inserts a letter strictly between its letters.
Each uncharged block matches a contiguous subword of $v$. Charge it
to a cut if this subword crosses an internal cut. Each edit or cut
charges at most one block because the source blocks and intact
matched subwords are disjoint.

An uncharged block would therefore match a single fragment. Write
$i$ for its source start, $a$ for its start in $v$, and
$s=r_j+a-a_j$ for the corresponding start in $D_{m_j}$. Then
$|a-i|\le E$ and $s\le C(a+R_0)=O_C(R)$. Equality of the $L$
digits would imply
$$
 \|(b^i m-b^s m_j)\pi\| < b^{-L}.
$$
The integer multiplier is nonzero by the ratio restriction. Its
expansion has at most $2t$ terms with exponents $O_{C,M}(L)$
and coefficient sizes at most $b^{R_0}$. Uniformly over these bands,
$R_0/L\to0$. Apply the **real-phase** estimate in the separation proof
with $2t$ terms, $\alpha=1/(8t)$ and error exponent $1/4$. The norm
is greater than $b^{-L/2}$, a contradiction. Thus $E+J$ is at least
$M$ times the number of bands, which is
$(\delta/2)\log_2 N+O(1)$. Choose $M$ sufficiently large in terms
of $K,\delta$.

If the start restriction is relaxed to $0\le r_j\le CN$ for all
fragments, the same argument on $[\lceil N/2\rceil,N)$ gives
$E+J\to\infty$ uniformly. It does not yield the logarithmic rate
under this weaker restriction. Completely unbounded starts are
outside both claims.

[Darling's preprint](https://hexagonmath.org/2612.03455v1) treats
mismatches against words of bounded linear factor complexity and
separation of blocks. Here the comparison family consists of
fragments of varying multiples with no low-complexity condition.
This is a different corollary of the linear forms estimate, with
no improvement claimed for Darling's own comparator class. The
argument only needs the real-phase estimate, so the three-pair
control satisfies this edit-distance conclusion as well.

There are two further variants.

* A fragment may also come from any finite or infinite word with at
  most $A k$ distinct length-$k$ words at every length $k$, for fixed
  $A\ge1$. Its starting position is unrestricted. In a length-$L$
  match take $k=\lfloor L/(A+2)\rfloor$. Two length-$k$ subwords
  must agree since $L-k+1>Ak$. This gives
  $\|(b^i-b^j)m\pi\|< b^{-k}$ for distinct source starts $i,j=O(k)$,
  impossible by the same real-phase estimate, since $R_0=o(k)$.
* For fragments of other multiples with near-aligned positions,
  assume additionally [the common multiplier input](20261227-common-multiplier.md).
  If $|r_j-a_j|\le N^{1-\delta/2}$, then $E+J\gg_\delta G(N)$ with
  the other fixed parameters understood. Use $X=N^{\delta/2}$ there,
  so $K\ge8N^{1-\delta/2}$ and $K\le U/20$ on each good band.
  Pack length-$8U$ source windows in $[P+U,2P)$, still obtaining
  $\gg_\delta G(N)$ windows. It suffices to consider $E\le G(N)$.
  A match within one fragment gives $|s-i|\le N^{1-\delta/2}+E
  \le K/4$. Thus $\min(i,s)$ is in the band and
  $b^im-b^s m_j=b^{\min(i,s)}c$ with
  $1\le |c|\le2t b^{2R_0+K/4}\le b^K$. The match gives a distance
  below $b^{-8U}$, contradicting the band exclusion. Every packed
  window costs an edit or a cut. This second variant does not include
  the unrestricted low-complexity fragments of the first one.

## A three-pair control for the full repeated-coefficient estimate

**Label** — `proof sketch`. Let $\xi$ be the decimal with integer part
3 followed by independent equiprobable blocks 11 and 12. Almost surely
the only recurrent decimal pairs are 11, 12 and 21. Yet $\xi$ satisfies
both inequalities of [Darling, v1, Theorem B](https://hexagonmath.org/pdf/2612.03455v1#page=1)
when **every** real coefficient is $\xi$. The argument below proves
these inequalities for this probability law directly. It makes no
claim that $\xi$ is a curve period.

For a finite set $S$ of primes let $s_S(m)$ be the largest divisor
of a positive integer $m$ supported on $S$, and put $c_S(m)=m/s_S(m)$.
Almost surely, simultaneously for every $S$, integer $r\ge1$ and
$\eta>0$, the following holds for all sufficiently large
$H=\max(|p|,|u_1|,\ldots,|u_r|)$. For any nonzero signed integers
$u_j$ and integer $p$, put $T=\sum_j u_j$. If $T\xi-p\ne0$, then
$$
 |T\xi-p|\prod_{j=1}^r c_S(|u_j|)
 >
 H^{-\eta}
 \begin{cases}
 s_S(|p|),&p\ne0,\\
 1,&p=0 .
 \end{cases}
 \tag{3}
$$
The case $p=0$ follows from $\xi>3$ since then $T\ne0$. For $p\ne0$
we will exclude even equality $T\xi=p$ at large height. In particular
the controls are almost surely irrational.

### The measure and the external estimate

The law of $\xi$ is Ahlfors regular of dimension
$d_0=\log 2/\log 100$. Indeed its aligned $j$-block cylinders have
mass $2^{-j}$ and occupy distinct cells of length $100^{-j}$.
At the first cell size below radius $R\le1$, a ball centered on the
support contains the corresponding cylinder and meets at most 202
cells. The map $x\mapsto1/x$ is bi-Lipschitz on $[3,4]$, so the law
$\mu$ of $z=1/\xi$, with support $K\subset[1/4,1/3]$, also satisfies
$$
 \mu(B(z,R))\asymp R^{d_0}\qquad(z\in K,\ 0<R\le1).
$$
The assertion about the three pairs follows since each block occurs
infinitely often almost surely and every block starts with 1.

We use [Kleinbock, *An extension of quantitative nondivergence and
applications to Diophantine exponents*, Theorem 2.2, pp. 9–10](https://arxiv.org/pdf/math/0508517#page=9)
on the Besicovitch space $\mathbb R$. In dimension $k$ choose an open
ball $B$ of radius 1 centered on $K$, so $K\subset B$. The measure is
Federer on $3^kB$ by the mass bounds and compactness. For a continuous
unimodular lattice frame $h(z)$ we need the following for each nonzero
primitive subgroup of $\mathbb Z^k$.

* Its image covolume is uniformly $(C_1,d_0)$-good on $3^kB$.
* Its image covolume has supremum on $K$ at least $\rho$ to the
  power of the subgroup rank, for some fixed $0<\rho\le1$.

The conclusion is that the probability of a nonzero lattice vector
of Euclidean length below $\lambda$ is $O((\lambda/\rho)^{d_0})$
for $0<\lambda\le\rho$. We will use $1\le k\le r+1$ and constants
uniform in the arithmetic data for fixed $r$. A subgroup is primitive
if it contains every ambient lattice point in its real span. Its
covolume means the Euclidean volume in that span, equivalently the norm
of the wedge of a basis. The zero subgroup has covolume one.

### Removing small subgroups without losing a failure

Fix arbitrary positive integers $w_1,\ldots,w_r,P$ and real scales
$H_j\ge1$. Write $V=\prod_j H_j$. For $z\in K$ consider
$$
 A(z)(a,p')=
 \left((a_j/H_j)_{j=1}^r,\
 V\left(zp'-\sum_{j=1}^r (w_j/P)a_j\right)\right).
 \tag{4}
$$
The determinant is $z$. For use on $3^kB$ extend this formula by
replacing $z$ with $\tau(z)=\min(1/2,\max(1/8,z))$, which agrees
with $z$ on $K$. Write $U=\mathbb Z^r\times\{0\}$. The restriction
of $A(z)$ to $U$ is independent of $z$. Taking reciprocals is what
allows this fixed subgroup while retaining the factor $P$ in (3).

Choose a subgroup $\Delta\subseteq U$ of **minimum image covolume**
$D$, allowing the zero subgroup. Thus $0<D\le1$. At each
positive rank the wedges of images of independent vectors of $U$
belong to a discrete exterior lattice. There are finitely many ranks,
so a minimum exists.
Saturating a subgroup in $U$ divides covolume by the index, so a
minimizer is primitive in $U$ and hence in $\mathbb Z^{r+1}$.

Put $F=\operatorname{span}_{\mathbb R} A(z)\Delta$, $E=F^\perp$,
and let $Q$ denote orthogonal projection onto $E$. Set
$k=r+1-\operatorname{rank}\Delta$. These objects are fixed in $z$.
Extend a basis of $\Delta$ to an integral basis of $\mathbb Z^{r+1}$.
The projected images under $QA(z)$ of the $k$ added vectors form a
basis of a lattice in $E$. Indeed they generate the projected group
and are independent because the unprojected images together with the
basis of $A(z)\Delta$ span $\mathbb R^{r+1}$. The kernel on integer
vectors is exactly $\Delta$.

The projected lattice has covolume $\tau(z)/D$. More generally every
primitive subgroup in the quotient lifts to a primitive subgroup
$\Gamma\supset\Delta$ of $\mathbb Z^{r+1}$ and
$$
 \operatorname{covol}(QA(z)\Gamma)
   =\operatorname{covol}(A(z)\Gamma)/D .
 \tag{5}
$$
For primitivity, first quotient by $\Delta$ and then by the given
primitive subgroup. The resulting group is torsion-free. For (5),
extend the basis of $\Delta$ within $\Gamma$ by lifts of a quotient
basis and compute the volume by orthogonal projection along $F$.

The fixed space $W=\operatorname{span}_{\mathbb R}QA(z)U$ has
dimension $k-1$ in $E$. Let $L_D$ act as the identity on $W$ and
multiply its orthogonal complement in $E$ by $D$. This contraction
multiplies every positive-dimensional volume by a factor between
$D$ and 1, since at most one singular value differs from one. Identify
$E$ isometrically with $\mathbb R^k$. Our frame $h(z)$ has columns
given by applying
$$
 \tau(z)^{-1/k} L_D Q A(z)
 \tag{6}
$$
to the $k$ added basis vectors. Its absolute determinant is one,
and we may choose orientation to make it positive. Every vector with
$p'\ne0$ survives since the kernel is $\Delta\subseteq U$. Its final
length is at most 8 times its length in (4).

### Checking the two hypotheses

For the lower bound lift any nonzero primitive subgroup to $\Gamma$
as above. If $\Gamma\subseteq U$, minimality gives
$\operatorname{covol}(A(z)\Gamma)\ge D$.
By (5) its projected covolume is at least one.
It lies in $W$, so the contraction preserves it and the scalar
normalization can only increase it.

Otherwise let $m=\operatorname{rank}\Gamma$. The row recording $p'$
on a basis of $\Gamma$ is nonzero. Since all the integer coordinate
rows together have rank $m$, one can extend this row to $m$
independent rows by choosing $m-1$ of the $a_j$ rows, indexed by $J$.
The corresponding minor of the $A(z)$ images on $K$ is
$$
 \frac{V}{\prod_{j\in J}H_j}\,(nz+c)
$$
where $n$ is a nonzero integer determinant and $c$ is real. Its
absolute supremum on $K$ is at least $\operatorname{diam}(K)/2$,
since the prefactor is at least one. The wedge norm dominates this
minor. Division by $D$ in (5) compensates for the possible loss $D$
in (6). Thus either case gives a supremum at least $\rho^\ell$ for
quotient rank $\ell\ge1$ with
$\rho=\min(1,\operatorname{diam}(K)/2)>0$.

For goodness, before scalar normalization every column in (6) is
affine on $K$ with its varying part parallel to the single vector
$L_D Q e_{r+1}$. By multilinearity the coordinates of every wedge
of subgroup images are affine on $K$ as well. This works also
for arbitrary integral combinations of the frame columns.

On any subball $B'$ of $3^kB$ centered on $K$, with radius $R$,
an affine $f$ with $M=\sup_{B'\cap K}|f|>0$ satisfies
$$
 \mu\{z\in B'\mid |f(z)|<\theta M\}
 \ll_r \theta^{d_0}\mu(B') \qquad(\theta>0).
$$
For $\theta<1/2$, if the sublevel meets $K\cap B'$, the slope
has modulus at least $M/(4R)$. The sublevel then lies in an interval
of length at most $8\theta R$. Apply the mass bounds, extending
them up to the fixed enlarged radius by changing constants. For
$\theta\ge1/2$ the bound is immediate. For a wedge norm choose a
coordinate whose supremum is at least the norm supremum divided by
the square root of the number of coordinates. This proves goodness
uniformly in bounded dimension. The scalar normalization raises
each rank-$\ell$ volume by $\tau(z)^{-\ell/k}\in[1,8]$ and preserves
goodness up to a constant. These are precisely the support-centered
subball and supremum conventions in
[Kleinbock, §1](https://arxiv.org/pdf/math/0508517#page=5).

### Summing the exceptional probabilities

Fix $S,r,\eta$ and take $2^{n-1}<H\le2^n$. For $p\ne0$ write
$$
 w_j=s_S(|u_j|),\quad u_j=w_j a_j,\qquad
 P=s_S(|p|),\quad p=Pp'.
$$
Take $M_j$ to be the least power of two at least
$|a_j|=c_S(|u_j|)$. Choose $0<\delta<\eta/(r+1)$ and put
$H_j=2^{\delta n}M_j$. If the strict inequality in (3) fails
or if $T\xi=p$, (4) has horizontal coordinates of modulus at most
$2^{-\delta n}$ and last coordinate of modulus
$$
 \frac{V}{\xi P}|p-\xi T|
 \le \frac{2^{r+\eta}}{3}\,2^{-(\eta-r\delta)n}.
$$
For all large $n$ this gives a nonzero vector in (6) shorter than
$2^{-\delta n/2}$. The frame depends only on the scales, the
$S$-parts and $z$, with the minimizing subgroup and all basis choices
fixed before varying $z$. For any fixed list the probability is
$O_r(2^{-d_0\delta n/2})$ by Theorem 2.2. There are at most
$(n+1)^{(r+1)|S|+r}$ lists, counting prime exponents and the $M_j$.
The sum over $n$ converges. Borel–Cantelli gives (3). Intersect
over countably many $S,r$ and positive rational $\eta$, then use
a smaller positive rational exponent for any real $\eta>0$.

### Consequences for shifted blocks

For any integer base $b\ge2$ take $S$ to consist of its prime
divisors. For $r\le t$, $0\le s_j\le CL$, $0<|h_j|\le b^{\alpha L}$
put $u_j=h_j b^{s_j}$ and take $p$ nearest to $T\xi$. Then
$\prod_j c_S(|u_j|)\le b^{t\alpha L}$ and
$H\le b^{(C+\alpha+1)L}$ for large $L$. For $T\ne0$, (3) with
sufficiently small $\eta$, together with irrationality for bounded
heights, gives
$$
 \|T\xi\|>b^{-(t\alpha+\epsilon)L}
$$
for every fixed $\alpha\ge0,\epsilon>0$ and all sufficiently large
$L$. No gap condition is needed here. Consequently the rounding
and lattice-box arguments above give both separation (1) and
weighted coverage (2) for the same control and all the stated
parameters. This includes every fixed number of offsets in every
integer base. In decimal a single block of the control never contains
7. Distribution over coefficient vectors cannot by itself force a
particular vector selecting a literal block to reach a chosen word.

## A single control missing a target for every bounded signed sum

**Label** — `proof sketch`. Use independent fair bits $\varepsilon_j$ and set
$$
 \xi=3+\sum_{j\ge1}\varepsilon_j10^{-j^2}.
$$
Almost surely the recurrent pairs are exactly 00, 01 and 10, and the
full repeated-coefficient estimate (3) holds for every finite prime set.
Thus this same number passes the separation and weighted coverage tests
above and the word count tests [averaged over consecutive multipliers](20261227-multiplier-sampling.md).
Yet **for every fixed number of summands**, even allowing both signs,
the limiting set of sums of late decimal shifts is countable and stays
a positive distance from $1/3$. The target is independent of the number
of summands.

### The exact gap

Write $x_i=\{10^i\xi\}$. Almost surely infinitely many of the bits are one.
The gaps between consecutive ones tend to infinity. This gives the pair
claim, and the set of limits of $x_i$ as $i\to\infty$ is precisely
$$
 K_0=\{0\}\cup\{10^{-j}:j\ge1\}.
$$
Indeed, along a subsequence the distance to the next one is fixed or
tends to infinity. Each fixed distance occurs arbitrarily late.

For $q\ge1$ let $A_q(N)$ consist of sums of $q$ terms $\pm x_i$
modulo one, with all $i\ge N$. Then
$$
 F_q=\bigcap_{N\ge1}\overline{A_q(N)}
     =\left\{\sum_{a=1}^q \sigma_a y_a\bmod1:
       y_a\in K_0,\ \sigma_a\in\{-1,1\}\right\}.
$$
This follows by compactness in each coordinate and by approximating
the desired coordinates separately. Requiring distinct indices leaves
the answer unchanged. In particular $F_q$ is countable and compact.
Write $q=3m+\ell$ with $0\le\ell\le2$. For circle distance,
$$
 \operatorname{dist}(0,F_q)=0,\qquad
 \operatorname{dist}(1/3,F_q)
 =\left(\frac13-\frac{\ell}{10}\right)10^{-m}. \tag{7}
$$
Thus even with positive signs alone zero is approached arbitrarily
closely. Any open ball about $1/3$ of strictly smaller radius than (7)
is missed by every sufficiently late sum. Indeed the closures of the
tail sets are decreasing compact sets.

To prove the second formula put $M_m=(10^m-1)/3$, the integer of $m$
threes, with $M_0=0$. Three copies of each $10^{-j}$ for $1\le j\le m$
and $\ell$ copies of $10^{-m-1}$ attain the stated distance. A basic
integer fact is that representing $M_m$ modulo $10^m$ as a sum of
signed nonnegative powers of ten costs at least $3m$ terms. For $m>0$
the net coefficient of the units must be $3+10z$. After deleting
the units and dividing by ten, adding $z$ units recovers $M_{m-1}$
modulo $10^{m-1}$. Induct using $|3+10z|-|z|\ge3$.

If a closer signed sum existed, choose its real lift and multiply by
$10^m$ to obtain $M_m+v$ with $\ell/10<v<2/3-\ell/10$. The terms
at positions $j\le m$, together with the lift's multiple of $10^m$,
give an integer $M_m+z$. They cost at least $3m-|z|$ terms by the
integer fact. The remaining terms have modulus at most $1/10$ each,
costing at least $10|v-z|$ terms. But $10|v-z|-|z|>\ell$ for every
integer $z$, by separating $z\le0$ and $z\ge1$. This contradicts the
budget. The same formula therefore holds with positive signs alone.

### Arithmetic estimates with a varying measure

The support has dimension zero, since there are at most
$2^{\lfloor\sqrt L\rfloor}$ prefixes of length $L$. We verify the
measure hypotheses of the preceding projection argument at each
height instead of assuming a fixed positive regularity exponent.
In fact, for fixed $S,r$, almost surely one can replace $H^{-\eta}$
in (3) throughout $2^{n-1}<H\le2^n$ by
$$
 2^{-a_n},\qquad a_n=A\sqrt n\log_2 n,
$$
for some $A=A(S,r)>0$ and all sufficiently large $n$. This implies
(3) since $a_n=o(n)$. As before $p=0$ is immediate.

Let $L=\lceil 2(r+2)n\rceil$ and $g=2\lceil\sqrt L\rceil+1$.
Couple $\xi$ to $X_n$ by keeping all digits through $L$, then
using independent fair bits at **every** later position.
We have $|X_n-\xi|\le10^{-L}$. For $p\ne0$, replacing $\xi$ by
$X_n$ changes the normalized error
$$
 |T\xi-p|\prod_j c_S(|u_j|)/s_S(|p|)
$$
by at most $r2^{(r+1)n}10^{-L}=o(2^{-a_n})$.
Thus a failure gives normalized error at most $2^{1-a_n}$ for $X_n$.

Every $g$ consecutive positions of $X_n$ contain a free bit.
Write $f(j)$ for the number of free positions through $j$ and
$d_n=(\log_{10}2)/g$. Each allowed level-$j$ decimal cell has mass
$2^{-f(j)}$. If $10^{-j}\le R<10^{1-j}$ and $R\le1$, a ball of
radius $R$ centered on the support contains its level-$j$ cylinder
and meets at most 22 such cells. In particular the doubling constant
is bounded independently of $n$, since changing the level by one
changes a cell mass by a factor at most two. If $0<u\le R$ and $u$
has level $i$ in the same convention, an interval of length $u$ has
mass at most $12\cdot 2^{-f(i)}$. Since
$f(i)-f(j)\ge\lfloor(i-j)/g\rfloor$, its mass relative to that of
the ball is $O((u/R)^{d_n})$ with a uniform constant.

The reciprocal map on $[3,4]$ has absolute derivative between $1/16$
and $1/9$. Consequently both bounds transfer with uniform constants
to the law of $1/X_n$, and extend to radii up to $3^{r+1}$ with
constants depending only on $r$. The diameter of the reciprocal
support is at least $1/160$ from the first free digit. In the
affine sublevel argument above the interval has length at most
$8\theta R$, giving goodness with exponent $d_n$ and bounded constant.
The wedge and scalar normalization factors there are bounded in terms
of $r$, and raising these constants to $d_n\le1$ preserves uniformity.
[Kleinbock's Theorem 2.2](https://arxiv.org/pdf/math/0508517#page=9)
has prefactor $k C_1 (N_{\rm Bes} D_{\rm Fed}^2)^k$, independent of
the goodness exponent, with $N_{\rm Bes}$ the Besicovitch constant
and $D_{\rm Fed}$ the Federer constant.

Use the lists of $S$-parts and dyadic cofactor bounds from (4)–(6),
now with $H_j=2^{\lambda_n}M_j$, $\lambda_n=a_n/(2(r+1))$.
A failure for $\xi$ gives a nonzero vector for $X_n$ with horizontal
coordinates at most $2^{-\lambda_n}$ in modulus and last coordinate
of modulus $O_r(2^{r\lambda_n-a_n})$ in (4). Its image under (6)
survives with length $O_r(2^{-\lambda_n})$. Thus per list the
probability is
$$
 O_r(2^{-d_n\lambda_n})=O_r(n^{-c_r A})
$$
for some $c_r>0$ independent of $A$, since $g=O_r(\sqrt n)$ and
the lower bound $\rho$ is uniform. Choose $A$ large enough to sum
over $(n+1)^{(r+1)|S|+r}$ lists and then over $n$. Borel–Cantelli
and the countable intersection over $S,r$ give the claim.

The estimate does have limits. For $i=j^2$ the next possible one
is at least $2j+1$ places away, so $\|10^i\xi\|\le(10/9)10^{-2j-1}$.
This violates every eventual lower bound $(10i)^{-C}$ with fixed
$C>0$. No assertion about stronger uniform estimates over varying
bases or about target hits for $\pi$ follows here.
