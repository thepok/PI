# Decimal words across powers of a common moving multiplier

Label — proof sketch, conditional on the cited preprint inputs. No Lean replay
or priority claim.

Let $B$ tend to infinity through integers, $N=\lfloor\log_{10}B\rfloor$,
and
$$
  1\le D=D(B),\qquad D^2\log N=o(N).
$$
One can take $D=\lfloor\sqrt N/\log N\rfloor$. For a fixed finite set
$J\subset\mathbb Z\setminus\{0\}$ and $1\le t\le B$ form the array
$$
 X_t(j,d,n)=\left\lfloor10\{10^n t^d\pi^j\}\right\rfloor,
 \qquad j\in J,\quad 1\le d\le D,\quad 0\le n\le C dN .
$$
Here $C>0$ is any fixed constant. The same positive integer $t$ is used
everywhere. Position zero is the first fractional digit.

## Statement

Fix $A,\eta,F>0$, $0<\epsilon<1$, and an integer $b\ge1$. Choose in
advance at most $N^F$ tests. A test specifies a shape of $k$ distinct
cells $(j_i,a_i,c_i)$ with $k\ge1$, and a set $E$ of $L\ge N^\eta$
distinct translations $(u,v)$ such that every shifted cell
$(j_i,a_i+u,c_i+v)$ is in the array. Require the $c_i$ to lie in at
most $b$ intervals of length $W=W(B)=o(N)$. The intervals can be far
apart. Assume $k\le(1-\epsilon)\log_{10}L$.

Except for a fraction $O(N^{-A})$ of $t$, simultaneously in these tests
and in **all** assignments of digits $w_1,\ldots,w_k$,
$$
 \#\{(u,v)\in E:\ X_t(j_i,a_i+u,c_i+v)=w_i\ \text{for all }i\}
   = L10^{-k}\left(1+O(L^{-\epsilon/4})\right).                 \tag{1}
$$
The constants may depend on the fixed parameters. The threshold may
also depend on the rates in the two little-oh assumptions. Tests can
depend on the digits of $\pi$, independently of $t$.

For example, take $D=\lfloor\sqrt N/\log N\rfloor$, $0<\eta<1/2$,
and include $1$ in $J$.

* For **every** $n\le CN$, read down the column of $t\pi,t^2\pi,
  \ldots,t^D\pi$ at decimal position $n$. Every word through length
  $(1-\epsilon)\log_{10}D$ has relative error $O(D^{-\epsilon/4})$
  among its $D-k+1$ starts. The same moment bound below applies since
  $(D-k+1)10^{-k}\gg D^\epsilon$.
* In the horizontal direction this holds for every $d$ and every window
  of $L\ge N^\eta$ starts in the permitted range, with lengths through
  $(1-\epsilon)\log_{10}L$ and the error in (1). At any fixed number
  of distinct rows one gets joint counts with independently chosen
  offsets and **total** word length in this range. This includes
  $\pi,\pi^2,1/\pi$ each multiplied by the same $t^d$ when
  $J=\{1,2,-1\}$.
* In the rectangle $1\le d\le D,\ 0\le n<N$ (take $C\ge1$), choose
  any adjacent pair $ab$ and keep just the columns $n$ where $\pi$
  itself shows $ab$. If there are $m\ge1$ such columns, the count
  of any adjacent pair $ef$ at those starts of $t^d\pi$, summed over
  the $D$ rows, is $(mD/100)(1+O((mD)^{-\epsilon/4}))$.
  This also works for a single prescribed column at a time.

The horizontal linear case has an antecedent in
[multiplier sampling](20261227-multiplier-sampling.md). The vertical
case at $n=0$ also gives the decimal coarse-bin law for the base-$t$
digits of $\pi$ after the first digit. Indeed, putting $x=\{t^d\pi\}$,
the label $\lfloor10\lfloor tx\rfloor/t\rfloor$ equals $\lfloor10x\rfloor$
unless $x$ is within $1/t$ of a bin endpoint. Discard $t\le\sqrt B$.
The single-arc estimate below bounds the remaining exceptional
probability by $O_H(N^{-H})$ for arbitrary fixed $H$, even after the
union over $d$. This reaches the logarithmic word length with leading
constant arbitrarily close to one in the same degree regime as
the coarse-bin conclusion of [Yu, Theorem 1.3 and the remark following Section 6](https://github.com/YinkaiYu/math/blob/2dc0e22ec912eb72687e8a2fbbbebdba36a8d982/papers/04-uniform-vinogradov-multibase/paper/main.md#theorem-1-3).

## The arithmetic input for deep decimal shifts

Use the [Darling linear forms bound](https://hexagonmath.org/2612.03455v1),
Theorem B (1), or the direct argument below.
For fixed $m,C$ there is $\sigma>0$ such that, for all large integers
$P$, a nonzero sum
$$
 y=\sum_{i=1}^{m'}h_i 10^{n_i}\pi^{j_i},\quad
 m'\le m,\quad j_i\in J,\quad 0\le n_i\le CP,\quad
 h_i\in\mathbb Z,\quad |h_i|\le10^{\sigma P}
$$
satisfies
$$
                   \|y\|>10^{-P/8}.                            \tag{2}
$$
Indeed $\pi$ lies in the curve-period field, so the fixed Laurent
powers do too. By transcendence a nonzero sum is irrational. Omit
zero coordinates, allow repeated coefficients, choose $S=\{2,5\}$
and subtract the nearest integer. The product of prime-to-$S$ parts
is at most $10^{m\sigma P}$ and the height at most $10^{(C+2)P}$.
Take $\sigma=1/(32m)$ and the exponent $1/(32(C+2))$ in Theorem B.
Bounded heights give only finitely many nonzero forms. This proves
(2) with room to spare.

For a direct proof use the [integer Subspace Theorem](20261229-reused-coefficients.md#one-product-for-a-common-denominator).
Suppose (2) fails along a sequence. Pass to fixed $j_i$ and take
a rational basis of the coordinate sequences $h_i10^{n_i}$ and
the nearest integer $p$, after diagonalizing so every fixed rational
relation holds eventually or fails eventually. Use basis elements
from those coordinates. In the expression for $y-p$ in this basis
some coefficient is nonzero since $y$ is irrational. In fact for
$p\ne0$ every nonzero coordinate of the rational expansion of
$p$ contributes a nonzero coefficient by independence of $1$ and
the Laurent powers. Thus we can choose such an element of absolute
value $\gg\max(1,|p|)$, passing again to a subsequence.
Use the basis coordinates at the finite places 2 and 5, and
at infinity replace the chosen coordinate by the form for $y-p$.
The product of all absolute values is
$\ll10^{m\sigma P}|y-p|$, exponentially small relative to scale
$P$, at height at most $10^{(C+2)P}$. A single basis element
already makes $y-p$ a fixed nonzero multiple of an integer.
In higher dimension the theorem gives a fixed nontrivial rational
dependence infinitely often, also impossible.

## Sampling boundedly many translated shapes

For any fixed $r$, take at most $2r$ translated shapes as above.
List their cells with repetitions, writing coordinates $(j_i,d_i,n_i)$.
Their total number is $O_r(\log N)$ because
$L\le D(CDN+1)$ by looking at just one cell of a shape.
The $n_i$ lie in at most $2rb$ intervals of length $W$. Write
$n_i=l_i+v_i$ where each $l_i$ is the smallest position assigned
to its interval and $0\le v_i\le W$. Put $m=2rb|J|$.

For any fixed $Q$ and $|h_i|\le N^Q$, $h_i\in\mathbb Z$, form
$$
           f(z)=\sum_i h_i10^{n_i}\pi^{j_i} z^{d_i}.
$$
When $f\ne0$, let $d\ge1$ be its actual degree. Drop all terms of
degrees above $d$, which cancel identically. We claim, writing
$e(x)=\exp(2\pi i x)$,
$$
 \left|B^{-1}\sum_{t=1}^B e(f(t))\right|
     \ll \exp(-c\log B/d^2)                                     \tag{3}
$$
for $c>0$ depending only on the fixed data.

Put $P=\lceil d\log_{10} B\rceil$. For the linear case, group the
coefficient of $z$ by $(j_i,l_i)$ and use (2), since the grouped
integer coefficients are $O_r((\log N)N^Q10^W)=B^{o(1)}$.
The normalized geometric sum is $O(B^{-7/8})$.

For $d\ge2$ choose an integer $T$ sufficiently large that
$1/(8T)+1/(64T)<\sigma/2$, let $K=64T\ge1024$ and
$M=\lfloor B^{1/4}\rfloor$. Use the indices
$(1-1/K)d\le a\le d$, at least $d/K$ of them. At each integer
$1\le t\le B$, outside at most $d^2$ exceptions where one Taylor
coefficient vanishes, put
$$
 \beta_a=f^{(a)}(t)/a!
   =\sum_{d_i\ge a}h_i10^{n_i}\pi^{j_i}\binom{d_i}a t^{d_i-a}.
$$
Dirichlet approximation, reduced to lowest terms, gives
$q\le M^a$, $|q\beta_a-p|\le M^{-a}$. Necessarily
$q\ge M^{d/(2T)}$. Otherwise group $q\beta_a$ by $(j_i,l_i)$.
The remaining integer coefficients are bounded by
$$
  O_r((\log N)N^Q 10^W 2^d B^{d/K+d/(8T)})\le10^{\sigma P}.
$$
Every retained $l_i\le Cd_iN\le CP$. Equation (2) contradicts
$M^{-a}\le B^{-a/5}<10^{-P/8}$ for large $B$.

This replaces the small-coefficient hypothesis in the proof of
[Yu, Theorem 1.1](https://github.com/YinkaiYu/math/blob/2dc0e22ec912eb72687e8a2fbbbebdba36a8d982/papers/04-uniform-vinogradov-multibase/paper/main.md#theorem-1-1).
That theorem as stated does not cover these coefficients. The precise
analytic inputs used here are [Theorem 3.4(2) and Lemma 3.5, (3.4)–(3.7)](https://github.com/YinkaiYu/math/blob/2dc0e22ec912eb72687e8a2fbbbebdba36a8d982/papers/04-uniform-vinogradov-multibase/paper/main.md#theorem-3-4)
in his December 2026 manuscript. To see the deduction, fix $R$ with
$2e^{-R}\le1/(4TK)$, put $s=(R+12)d^2$, and average the translates
$f(t+uv)$ over $1\le u,v\le M$ as in (3.7). The boundary loss is
$2M^2/B$. For each good $t$ the normalized bilinear sum raised to
$2s^2$ is bounded, using (3.5) and (3.4), by
$$
 (2d)^{O_R(d^3)}(33s^2)^d M^{2d^2 e^{-R}-d^2/(2TK)} .
$$
Indeed (3.6) at $Y_a=sM^a$ saves $M^{-d/(2T)}$ on each high
coordinate because $(1+\log q)/Y_a\le M^{-a/2}$ for large $M$.
Use $6Y_a^2$ elsewhere. The $M^{2a}$ factors cancel the mean-value
loss $M^{-d(d+1)}$. Taking roots leaves a bounded prefactor and
$\exp(-c\log B/d^2)$. The $d^2/B$ exceptions and boundary loss are
smaller. This proves (3) for the real polynomial, using no height
hypothesis elsewhere.

Compare with independent uniform circle points $U_{j,d}$, one per
row. The reference phases are $10^{n_i}U_{j_i,d_i}$. Their joint
character average is one exactly when
$\sum_{i:(j_i,d_i)=(j,d)}h_i10^{n_i}=0$ in every row, and zero
otherwise. By transcendence this first case is exactly $f=0$.
Hence (3) compares all the low-frequency characters.

## Comparing many decimal cells with a polynomial loss

In a comparison of at most $2r$ translated shapes, the probabilities
of any assigned digits differ from their reference probabilities
by $O_H(N^{-H})$ for each fixed $H$. Here it matters that the
endpoints are decimal. A separate $O(\log N)$ Fourier cost at each
cell would impose a stronger degree restriction.

Remove repeated cells, rejecting inconsistent assignments. Process
each row in order of increasing decimal position. For a required
digit with interval $[a,a+1/10)$ on the circle, choose a fixed smooth
nondecreasing cutoff $\chi$ which is zero through $1/100$ and one
from $1/3$ onwards. For $s\ge1$ put
$$
 F_s(x)=\chi(10^s(x-a))\chi(10^s(a+1/10-x))
$$
on the interval, extending by zero outside and then periodically.
Take $F_1$ at cost one or one of the two separate endpoint pieces
of $F_{s+1}-F_s$ at cost $s\ge1$. These pieces are nonnegative
and bounded by one. The support at cost $s$ lies in one decimal
cell of length $10^{-s}$ specifying the current and next $s-1$
digits. For an endpoint piece those following digits are all
zeros at the left endpoint and all nines at the right. Thus
discard a branch conflicting with a requirement in that range
and skip all covered requirements on the remaining branch.

Stop at total cost $M_0=\lceil C_H\log_{10}N\rceil$. More precisely
when budget $b_0\ge1$ remains, include only pieces of cost strictly
less than $b_0$, covering $F_{b_0}$ if $b_0>1$. The rest of the
indicator is bounded above by two smooth bumps supported within
distance $2\cdot10^{-b_0}$ of the endpoints, with fixed rescaled
shape and equal to one within $10^{-b_0}$ of the endpoint. For $b_0=1$ this covers the whole interval.
Terminate this error branch, dropping all remaining requirements.

Dominate the factors by indicators of their supporting decimal
cylinders. These use disjoint digit ranges in each row,
allowing for the final bump to meet a bounded number of adjacent
cells at its scale. Under the reference law the total upper error
is $O(4^{M_0}10^{-M_0})$. Indeed each error leaf costs $M_0$ and
has integral at most $4\cdot10^{-M_0}$ by the disjoint ranges.
There are $O(4^{M_0})$ leaves altogether, since for cost $m$
there are at most three choices per positive part of a composition
of $m$, apart from the two final bumps. Take $C_H$ large enough.

Each factor of cost $s$ has Fourier coefficients bounded by
$$
      C\min(10^{-s},10^s/|h|^2)
$$
with the first bound at zero, by scaling and two integrations by
parts. Its absolute coefficient sum is bounded by an absolute
constant. Truncate at $|h|\le N^Q$, incurring uniform error
$O(10^{M_0}/N^Q)$ per factor. Taking $Q$ sufficiently large after
$C_H$ absorbs this error even after all products and leaves, as
their total absolute coefficient norm is at most $\exp(O(M_0))$.
By (3) the total comparison cost for these polynomials is
$$
       \exp(O(M_0)-c\log B/D^2)=O_H(N^{-H}).
$$
Use the same comparison on the error majorants to control their
sampled means. Positivity gives the claimed two-sided comparison.
Exact ties cause no loss because the endpoint bumps cover them.
This proves the claim without any independence assumption on the
sampled rows. A single arbitrary arc also admits this error by
the same construction on its two boundaries, or simply by smooth
upper and lower approximations within width $N^{-H-2}$ and the
same Fourier truncation.

## Concentration and scope

Under the reference law the array digits are independent and uniform.
For a fixed assignment every translated event has probability
$p=10^{-k}$. Two translations can share a cell only if their difference
is a difference of two shape positions with the same $j$. The graph
joining such translations has maximum degree below $k^2$ and admits
a greedy coloring by at most $k^2$ colors. Within each color the
indicators are independent. If a color has $l$ translations, the
$2r$-th moment of their centered sum is
$O_r(\sum_{a=1}^r(lp)^a)$, by expanding and eliminating singletons.
Since $Lp\ge L^\epsilon$, this is $O_r((Lp)^r)$. The full centered sum
therefore has moment $O_r(k^{4r}(Lp)^r)$ by the triangle inequality
in $L^{2r}$. On passing to sampled $t$, expansion and the decimal-cell estimate
add $O_{r,H}(L^{2r}N^{-H})$ for arbitrarily large fixed $H$.
At threshold $L^{-\epsilon/4}Lp$ the reference moment bound costs
$O_r(k^{4r}L^{-\epsilon r/2})$ in probability. Choose $r$ large
in terms of $A,F,\eta,\epsilon$, then $H$ large. The polynomial
number of tests and the at most $L$ assignments per test are absorbed
by the union bound. This proves (1).

There is no selection of $t=1$ and exponent zero is absent throughout.
In particular (1) does not show a fourth recurrent pair of $\pi$.
In fact every fixed $J$ works with $\pi$ replaced by almost every
independent fair concatenation $x=0.11\,12\ldots$ of the blocks
11 and 12, which only admits three pairs. Here are details.
The [multiplier sampling control](20261227-multiplier-sampling.md#why-this-cannot-select-the-original-digits)
has Ahlfors regular law $\nu$ of dimension $\delta=\log 2/\log 100$.
For any nonzero Laurent polynomial $g(x)=\sum_{j\in J}u_j x^j$ with
integer coefficients and $U=\max|u_j|\ge1$, one has
$$
      \nu\{x:\|g(x)\|<v\}\ll_J v^\kappa\qquad (0<v<1/4)
$$
for some $\kappa>0$ depending only on $J$. On $[1/10,1/5]$, which
contains the support, $|g'|\ll_J U$. Multiply $g'$ by a fixed
nonnegative power of $x$ clearing all negative exponents. The
polynomial obtained has degree at most some fixed $h\ge1$ and
coefficient maximum at least $U$, since $0\notin J$. The set
$|g'|\le U\sqrt v$ has $O_J(1)$ interval components by clearing
denominators. Each has length $O_J(v^{1/(2h)})$ by interpolation
at $h+1$ equidistant points on it. Indeed the Lagrange basis has
coefficients $O_J(\ell^{-h})$ on an interval of length $\ell>0$.
Their total measure is $O_J(v^{\delta/(2h)})$. On each remaining
monotone interval the preimages of the individual $v$-neighborhoods
of integers have length $O(\sqrt v/U)$ and mutual separation
$\gg_J 1/U$. At most $O_J(U^\delta)$ of these pieces meet the
support by packing, so their total mass is $O_J(v^{\delta/2})$.

At level $P$ there are
$O((CP+1)^m10^{m\sigma P})$ grouped combinations in (2). Take
$\sigma<\kappa/(8m)$ and sum over $P$, using the sublevel bound
with $v=2\cdot10^{-P/8}$ and ignoring identically zero polynomials.
Borel–Cantelli gives (2) for every fixed integer $C,m$ almost surely.
The law is nonatomic so $x$ is also transcendental almost surely.
The same proof applies with the smaller $\sigma$.
