# Finite binary prefixes with and without multiplicity

**Label** — `proof sketch`. This extends the
[affine diagonal test](20261227-affine-diagonal.md). Write
$$
 d=\log_{10}2,\quad \gamma=d(1-d)/(2+d),\quad
 \alpha=3d+\gamma=0.99453205\ldots,\quad
 K=\left\{\sum_{j\ge1}e_j10^{-j}:e_j\in\{0,1\}\right\}.
$$
For real $x$ use images $y=(ux-w)/v$ with $u,v$ positive integers,
$w$ integral, of height $\max(u,v)$. A triple is primitive when
$\gcd(u,v,w)=1$. Read decimal prefixes on $[0,1)$, terminating
if possible. Binary means that only decimal digits 0 and 1 occur.

## Distinct prefixes

For **every real** $x$, every $n\ge1$ and $H\ge2$ there are
$O(H^\alpha)$ distinct length-$n$ binary prefixes of images of
height at most $H$. The constant is absolute, even when $n$ varies.
For a prefix $Q$ let $L_Q$ be its least witness height. For an
exact image $y\in K$ let $L(y)$ be its least height. Sum over binary prefixes only, omitting missing
witnesses. Whenever $n=n(T)\to\infty$,
$$
 \lim_{T\to\infty}\frac1T\sum_{|Q|=n}
       \left\lfloor\frac{T}{L_Q}\right\rfloor
 =\sum_{y\in K\ \mathrm{image}}\frac1{L(y)}.                 \tag{1}
$$
In fact the left-hand expression before taking the limit differs
from $\sum_{|Q|=n}1/L_Q$ by $O(T^{\alpha-1})$ uniformly in $n,x$.
For irrational $x$ the right side is exactly the primitive series
in the affine diagonal test, since equal images force proportional
triples. The [exact image bound](20261227-exact-images.md) gives
a better exponent for the series tail in this case.

To see (1) from the count, the floor loss through $T$ is at most
the number of prefixes through height $T$ divided by $T$. Dyadic summation bounds
the tail above any height $Y$ by $O(Y^{\alpha-1})$. At bounded
height only finitely many images are in $[0,1)$. For large $n$
their distinct values have distinct prefixes, and every value
outside $K$ fails. This gives convergence at bounded height, the
same tail bound for exact images by taking finite sums, and (1).
The convergence in (1) has no asserted uniform rate in $x$.

## All triples

Let $N_x(T,n)$ count **all** triples of height at most $T$ whose
images in $[0,1)$ begin with a length-$n$ binary prefix. Put
$$
 c_0=4-2d+d^2=3.48855\ldots,\qquad
 \theta=(2-\alpha)/(1-d)=1.43849\ldots .
$$
For every irrational $x$ and $n(T)\ge c_0\log_{10}T$,
$$
 \liminf_{T\to\infty}N_x(T,n(T))/T
     =\sum_{y\in K\ \mathrm{image}}\frac1{L(y)}.              \tag{2}
$$
The same identity holds for the liminf along powers of two.
If $\mu$ is strictly above the finite irrationality exponent of $x$
and $n(T)\ge\max(c_0,\theta\mu)\log_{10}T$, the **limit** exists
with that value. Two choices are useful.

* For $\pi$ take $n(T)=\lceil10.22\log_{10}T\rceil$ using just
  [Zeilberger and Zudilin's irrationality measure](https://arxiv.org/abs/1912.06345)
  and $\mu=7.104$. This does not require the recent linear forms input.
* With irrationality exponent two one can take
  $\lceil3.489\log_{10}T\rceil$ digits. For the original
  $\lceil5\log_{10}T\rceil$ test the liminf conclusion already
  holds for every irrational, including $\pi$.

As in the affine diagonal argument, for $\pi$ the vanishing
of this coefficient would be equivalent to at least three
recurrent digits in every nonconstant rational affine image.
No exclusion of even one fixed ray is obtained here.

## Cells and planes

Use dyadic $D\le v<2D$ with $D\le H$, and put $J=H^\gamma$,
$\rho=1/(100HD^2)$. We count points within $\varepsilon$ of $K$.
For the distinct-prefix count take $\varepsilon=10^{-n}$.
If $\varepsilon\ge H^{-3}$, use $2^n\le H^{3d}$. Otherwise
take a maximal $10\varepsilon$-separated subset of the images
in each class. Each ball of that radius meets only a bounded
number of prefix intervals. For (2) we count all primitive
triples, with $\varepsilon\le H^{-c_0}$. In both cases
$\varepsilon\le100\rho$.

Partition the line into cells of length $\rho$. There are
$O((HD^2)^d)$ relevant cells by decimal subdivision of $K$.
Cells containing at most $CJ$ points, $C$ a large absolute
constant, contribute $O((HD^2)^d J)$, summable over $D$
to $O(H^\alpha)$. For a richer cell, as in the
[determinant argument](20261227-affine-diagonal.md#primitive-incidence-estimate),
every determinant of three triples has absolute value at most
$24HD^2\rho<1$. Distinct values with equal $u/v$ are separated by
at least $1/(4D^2)$, so there is one primitive plane
$$
 aw=\ell u+bv,\quad e=ax-\ell,\quad
 y=-b/a+(u/v)e/a,\qquad 1\le a\le\min(H^2,2HD).
$$
Indeed the normal divides a two-row cross product, in particular
$a\mid uv'-u'v$. All values from this plane in the class lie in
an interval of length at most $H|e|/(Da)$ with spacing at least
$|e|/(4D^2)$. In a rich cell $e\ne0$, since we selected distinct
values in the first problem and $x$ is irrational in the second.

First treat planes where the counted values have spacing at least
$10\varepsilon$. Here and below spacing in the prefix problem refers to the
chosen subset. This covers the entire distinct-prefix problem,
and also all planes with $|e|\ge40\varepsilon D^2$ in the second
problem. At spacing $s\ge10\varepsilon$ an interval of length $L$
contains $O(1+(L/s)^d)$ values by the local covering estimate for $K$.
Use $s=\max(10\varepsilon,|e|/(4D^2))$ for the selected subset.
Apply this both to the cell and to the plane's full range.
Richness forces
$$
 a\le A=C_1HD J^{-1/d},\qquad
 |e|\le V=C_1\rho D^2 J^{-1/d}.                              \tag{3}
$$
Across all cells the plane contributes at most $O((HD/a)^d)$.

The lattice $(a,ax-\ell)$ has determinant one. If its points
in $[-A,A]\times[-V,V]$ span the plane, their number is $O(AV)$.
Indeed rescale the rectangle to $[-1,1]^2$. For a shortest
nonzero vector of length $s$ the parallel lattice lines are
spaced by $1/(sAV)$ by primitivity. Independence makes this
at most $\sqrt2$, so there are $O(sAV)$ lines with $O(1/s)$
points each. For each $(a,\ell)$ the center $-b/a$ is within
$H V/(Da)+\varepsilon\ll1/a$ of $K$, leaving $O(a^d)$
possibilities for $b$. Thus the total in this case is
$$
 \ll AV(HD)^d\ll H^{1+2d}J^{-2/d}(D/H)^{1+d},
$$
which sums to $O(H^\alpha)$.

Otherwise, ignoring the empty case, all relevant projections have
$(a,\ell)=t(q,p)$ for one coprime pair with $q>0$.
Primitivity gives $(t,b)=1$ and the plane equation forces $t\mid v$.
In a dyadic class $R\le t<2R$, $R\le2D$, distinct $(b,t)$ give
distinct centers $-b/(qt)$ spaced by at least $1/(4qR^2)$.
Their distances to $K$ are
$$
 \le HV/(DqR)+\varepsilon\ll1/(qR^2),
$$
using $HVR/D\ll1$ and $qR^2\le2H^3$. Thus there are
$O((qR^2)^d)$ centers. The total is
$\ll(qR^2)^d(HD/(qR))^d=(HDR)^d$, giving $O(H^{3d})$
after both dyadic sums. This proves the prefix count.

## Multiplicity in a thin strip

It remains to bound rich-cell planes with
$0<|e|<40\varepsilon D^2$. Group them by $a\asymp A$ dyadically
and use nested rectangles $|a|\le2A$, $|e|\le 2E$, with dyadic
$E$ comparable to the error under consideration. Put
$$
 B=HD/A,\quad z=\varepsilon D^2/(E B),\qquad f=\min(1,z^{1-d}).
$$
A single plane contributes $O(Bf)$ over all cells. In fact spacing
gives $O(B)$ directly. When $z<1$, the interval of length
$O(BE/D^2)$ occupied by its values meets $O(z^{-d})$ intervals
of length $\varepsilon$ needed to cover the thickened Cantor set
there. Each holds $O(1+\varepsilon D^2/E)=O(\varepsilon D^2/E)$
values by spacing and $E\ll\varepsilon D^2$. Multiplication gives
the stated estimate. In particular $B\gg J/f$ by richness.

For rectangles of rank two the same lattice argument gives
$O(AE)$ choices of $(a,\ell)$ and $O(A^d)$ centers each, since
$HE/D\ll\varepsilon HD\ll1$. Thus the box contributes
$$
 \ll AE A^d B f
   =(HD)^{1+d}\varepsilon D^2 B^{-1-d}f/z .
$$
For fixed $D$ dyadic $A,E$ give dyadic $B,z$ up to fixed
multipliers, with bounded multiplicity. First sum over
$B\gg J/f$. Then sum $f^{2+d}/z$ over $z$, geometrically on
both sides of one because $1-d-d^2>0$. The total over $D$
is at most
$$
 O(H^{4+2d}\varepsilon J^{-1-d})=O(H^\alpha)
$$
by the choice of $c_0$.

For fixed $D,A$ all rank-one rectangles are nested, so they
use **one** coprime pair $(q,p)$ even if errors are arbitrarily
small. As before take $t\asymp R$ with $R\le2D$, $a=qt$,
$\ell=pt$. The $O((qR^2)^d)$ center estimate still holds because
$H(40\varepsilon D^2)R/D\ll1$. Put $e_0=|qx-p|$. Since
$|e|=te_0$, the single-plane bound summed over centers gives
$$
 \ll R^{2d-1}
 \min\left(HD\,q^{d-1},
      (HD)^d(\varepsilon D^2/e_0)^{1-d}\right).               \tag{4}
$$
This already includes all relevant errors for that class.
The power of $R$ is negative.

Suppose first the irrationality exponent is below $\mu$ and
$\varepsilon\le H^{-\max(c_0,\theta\mu)}$. Fix $\mu'<\mu$ still
above the exponent. Then $e_0\gg_{x,\mu'}q^{1-\mu'}$. Choose
$\lambda>\theta$ sufficiently close to $\theta$ that
$\theta+\lambda(\mu'-1)<\theta\mu$. For $q>H^\lambda$ the first
term of (4) saves a power over $H^\alpha$ since
$2-\theta(1-d)=\alpha$. For $q\le H^\lambda$ the second saves
a power since
$$
 2d+(2-\theta\mu+\lambda(\mu'-1))(1-d)
   < 2d+(2-\theta)(1-d)=\alpha.
$$
This absorbs the logarithmic number of $D,A$ classes.

For the liminf, let $Q$ run through convergent denominators
of an arbitrary irrational $x$, and take
$T$ the largest power of two at most $(Q/2)^{1/1.46}$. For $1\le q<Q$, best
approximation gives $\|qx\|\ge1/(2Q)$. For clarity, write the
convergent with denominator $Q$ and its predecessor as an integer
basis of the plane. Any positive denominator less than $Q$ has
nonzero predecessor coefficient. If both coefficients are nonzero
they have opposite signs, so the two signed errors add in absolute
value. The predecessor error exceeds $1/(2Q)$ by the determinant
one identity and the smaller error of the next convergent.
Now use $\varepsilon=10^{-n(T)}\le T^{-c_0}$ at **all** heights
$H\le T$. There can be no such $q<Q$ in (4), because
$$
 e_0\le40\varepsilon D^2\le40T^{2-c_0}=o(1/Q).
$$
For $q\ge Q$ use the first term of (4) with $q>H^{1.46}$
and $1.46>\theta$. This again absorbs the logarithms.

Thus on the stated scales the primitive count is $O(H^\alpha)$
at every $2\le H\le T$. Sum by height bands with upper endpoints
$T,T/2,\ldots$. Each primitive image of height $L$ contributes
$\lfloor T/L\rfloor$ copies when admitted. As in (1), the
normalized tail above $Y$ is $O(Y^{\alpha-1})$. The bounded-height
contribution converges to the corresponding partial sum of the
series. For arbitrary $T$ every exact ray always counts, giving
the opposite liminf inequality and proving (2).

## Why the liminf qualification matters

Take $x=\sum_{j\ge2}10^{-j!}$, and write $p/q$ for the truncation
through $j$, with $q=10^{j!}$. Fix any $c>0$ and use $n(T)=\lceil c\log_{10}T\rceil$.
Take $T=q^{\lfloor\sqrt j\rfloor}$. For large $j$,
$0<T(x-p/q)<10^{-n(T)}$, so every
$(u,v,w)=(qr,v,pr)$ with $1\le r\le T/q$, $1\le v\le T$
counts in the all-zero prefix. Thus $N_x(T,n(T))\ge T^2/q
=T^{2-o(1)}$ on these scales. The full limit can fail even
at arbitrarily large fixed logarithmic precision. The distinct
prefix statistic in (1) counts only the least height for that
prefix.

## Finite calibration at shorter precision

**Label** — `experiment`. Run the
[prefix check](../../../../workflows/experiments/pi_prefix_counts.py)
with `python workflows/experiments/pi_prefix_counts.py 15`.
It uses the [same Machin enclosures and first-pass enumeration](20261227-affine-diagonal.md#experiment)
with $n=\lceil3.5\log_{10}T\rceil$. It checks direct enumeration
through $T=64$, the primitive multiplicity identity at each level
and the exact rational control $x=3$ at small levels.

| $T$ | $n$ | all triples | distinct prefixes | sum of floors in (1) |
|---:|---:|---:|---:|---:|
| 8 | 4 | 1 | 1 | 1 |
| 16 | 5 | 1 | 1 | 1 |
| 32 | 6 | 0 | 0 | 0 |
| 64 | 7 | 1 | 1 | 1 |
| 128 | 8 | 0 | 0 | 0 |
| 256 | 9 | 3 | 3 | 3 |
| 512 | 10 | 10 | 9 | 10 |
| 1024 | 11 | 11 | 9 | 11 |
| 2048 | 12 | 15 | 12 | 15 |
| 4096 | 13 | 13 | 12 | 13 |
| 8192 | 14 | 37 | 34 | 37 |
| 16384 | 15 | 47 | 41 | 47 |
| 32768 | 16 | 105 | 98 | 105 |

At $T=8$, $(5\pi-15)/7$ starts with $1011$ after the point
and fails at the fifth digit. Thus a direct extension of the
all-scale zero-hit conjecture to this precision is false.
For uniform $x$ on a unit interval the expected number of triples
is $T^2(T+1)5^{-n}/2$, summing the probabilities $v/10^n$
over $u,v$ and the binary words. This grows at the shorter
precision even while its ratio to $T$ tends to zero. The finite
values for $\pi$ decide neither (1)'s limiting value nor the
zero-hit conjecture at the original longer precision.
