# Digit changes in higher powers when nonzero digits are sparse

**Label** — `proof sketch`. When forming a power of a sparse
digit series, many sums of sites can contribute at almost the same
position. If all those contributions have one sign, the first
occupied position after an empty stretch still gives a detectable
change. The input for $\pi$ is the [common multiplier estimate](20261227-common-multiplier.md#external-input-and-scope).
A version using only the integer Subspace Theorem follows below.

Fix a base $b\ge2$ and an integer $r\ge2$. Put
$H=\lfloor\log_2 X\rfloor$, $G=H^{3/2}/\log H$ and let $A(X)$
count nonzero digits of $\pi$ in the first $X$ fractional positions.
Fix $0<\alpha<1/r$. Under Anderson's Theorem 4, for all sufficiently
large $X$ for which $A(X)\le X^\alpha$, the first $X$ digits of
$\pi^r$ have $\gg G^r$ digit changes. They contain that many
**disjoint runs of zeros of length at least $\lfloor X^\theta\rfloor$
followed by a nonzero digit**, for any fixed $0<\theta<1-r\alpha$.

In particular, for all large $X$,
$$
  \max\{A(X),\ \#\text{changes of }\pi^r\text{ through }X\}
    \gg_{b,r} G^r .
$$
For $r=2$ this gives order $(\log X)^3/(\log\log X)^2$.
The input to this alternative is a count of nonzero digits in
$\pi$, a different condition from a count of adjacent changes.
The assertion does not imply a bound of this order on either
stream separately.

## Uniform result for rational images

Let $T=\lfloor X^\theta\rfloor$ with $\alpha,\theta$ as above.
Use
$$
      y=(a\pi+c)/d,\qquad
      Q(Z)=D^{-1}\sum_{i=0}^r A_i Z^i,
$$
where all parameters are integers of absolute value at most
$b^T$, $aA_r\ne0$, $d,D>0$. Put $u=\{y\}$, and write $M$
for the count of its nonzero digits through $X$. Set $L=100(r+10)T$.
Substitute $\pi=(d u+d\lfloor y\rfloor-c)/a$ into $Q$ and
fix the support of the nonconstant terms of the resulting polynomial
in $u$. For any such $y$ with $M\le X^\alpha$ there are
$\gg_{b,r,\alpha,\theta} G^r$ disjoint intervals of $8L$ starts,
lying beyond $T$ and ending before $X-T-1$, with the following
simultaneous conclusions.

* For every $Q$ with that support whose nonconstant coefficients
  in $u$ have one sign, the length-$k$ words of $Q(\pi)$ on each
  interval span $\mathbb R^k$ affinely for **every** $1\le k\le T+1$.
  If $M\le c_*G^{r/(r-1)}$ for sufficiently small $c_*>0$,
  one may drop the sign and support restrictions on $Q$ altogether.
* In particular, for each such $Q$ and $1\le p\le T$ there are
  $\gg G^r$ indices in the first $X$ digits at which the digit and
  the one $p$ places later differ. This follows by using the first
  and last coordinates of a length-$(p+1)$ word.
* Write $Z_Q=D|a|^r Q(\pi)$. For every $1\le m\le b^T$, each
  interval gives a run of $T$ zeros followed by a nonzero digit
  in $m Z_Q$ if the leading coefficient in $u$ is positive.
  For negative leading coefficient use runs of $b-1$ followed by
  a smaller digit. In the first assertion about $\pi^r$ take
  $y=\pi$, $Q(Z)=Z^r$ and $D=a=d=1$.

The admissible constants do not depend on the input coefficients,
which may vary with $X$. The smaller threshold gives, for example,
the same change count for **all** the quadratic images if even one
allowed affine image has at most $c_*G^2$ nonzero digits. Negating
the affine image covers few departures from the maximal digit as well.

## Choosing the sums

Choose $r$ disjoint fixed intervals of exponents
$[\lambda_i,\mu_i]\subset(r\alpha+\theta,1)$, ordered from left to
right with strict gaps. Let $S$ be the set of occupied positions
of $u$, numbered from one. Within each
$[X^{\lambda_i},X^{\mu_i}]$ one can select $\gg G$ elements of $S$
with spacings at least $X^{\lambda_i}$. Indeed take dyadic bands
$[P,2P)$ in the interior, trimmed by a fixed positive fraction
in exponent. Use Anderson's exceptional interval cover for
$x=\pi$, $\gamma=2\mathrm i$, and the **one** multiplier $|a|$,
with $h=\lfloor c_1\sqrt H/\log H\rfloor$. The initial cutoff is
at most $b^{O(h\log h)}(1+T)$, below those bands. Only
$O(h^2\log^2 h)$ bands are lost, leaving $\gg H$ in each range if
$c_1$ is small enough. A string of $\lceil4P/h\rceil$ zeros starting
after $e\in[P,2P)$ would give
$$
       \|a b^e\pi\|\le d b^{-4P/h}\le b^{-e/h},
$$
which is excluded. Thus each retained band supplies $\gg h$
separated sites by taking alternate complete intervals of that
width and dropping the edge intervals.

Add one site from each range. This gives $\gg G^r$ sums below
$X/2$ and above $X^{\lambda_1}$, with pairwise spacing at least
$X^{\lambda_1}/2$ for large $X$. The largest range where two tuples
differ dominates all lower ranges.

## The first contribution after a gap

The polynomial for $Z_Q$ in $u$ has integral coefficients bounded
in absolute value by $b^{L/20}$ for large $X$, by the binomial
formula and $|d\lfloor y\rfloor-c|\le(|\pi|+1)b^T$.
Expand each $u^i$ as the convolution of the positive digit series.
The possible nonconstant support through $X$ is contained in the
union of all sets of sums of $1,\ldots,r$ members of $S\cap[1,X]$,
allowing repetition. This union has size at most $r M^r$.
Connect consecutive sites in it at gaps $\le 4L$.
Each component has diameter at most $4LrM^r=o(X^{\lambda_1})$.
Each selected sum therefore belongs to a different component,
all lying well inside $(T,X)$. For unrestricted signs discard
every selected component containing a sum of fewer than $r$ sites.
This costs at most $(r-1)M^{r-1}$, leaving $\gg G^r$ by the choice
of $c_*$. With one sign no deletion is needed.

In each retained component let $s$ be its **first supported site**,
using only degrees in the prescribed support in the one-sign case,
and only degree $r$ after deletion in the unrestricted case.
Put $l=s-L$. Modulo one, $b^l Z_Q$ has the representative
$$
             b^{-L}(C+E),\qquad 1\le |C|\le b^{L/10},
             \qquad |E|<1/2.
$$
Here $C$ includes all contributions in this component, rescaled to
position $s$. They have the same sign as the leading coefficient
in $u$, and at least one nonzero integer occurs at $s$.
The bound follows from geometric summation since at site $v$ the
absolute coefficient is $O_{b,r}(b^{L/20}(v+1)^r)$. This also
bounds the contributions $E$ after the component, which start more
than $4L$ places after $s$, even for terms beyond $X$. Earlier
components give integers since their last sites precede $l$.

Consequently $m b^l Z_Q$ for $1\le m\le b^{8T}$ has a representative
of the same sign with absolute value between $b^{-L}/2$ and
$b^{-L/2}$. Its first nonzero digit after the shift (after negating
if necessary) lies between positions $T+1$ and $L+2$. This gives
the stated runs inside the $8L$ starts beginning at $l$, using
digit complementation in the negative case. They are in disjoint
intervals since the selected sums have much larger separation than
the component diameters. Also
$$
 \| m b^l Q(\pi)\|\ge
   \frac{\|m b^l Z_Q\|}{D|a|^r}> b^{-2L}.
$$

If affine span fails, apply the
[short polynomial argument](20261227-common-multiplier.md#affine-span-and-word-counts).
For clarity, the relation at all $8L$ starts bounds the rank of the
matrix on the first $4L$ starts and $4T$ successive columns of digits
by $k\le T+1$, by solving for its last participating digit and
translating. For $V=(8bT)^2$ two vectors in $\{0,\ldots,V\}^{4T}$
have equal images since $(4bTV+1)^{T+1}<(V+1)^{4T}$ for large $T$,
counting on a row basis. Their difference gives a nonzero polynomial
$P$ with coefficient bound $V$ annihilating the digit stream there.
Divide out every factor $z-b$. Each quotient has coefficients bounded
by $V$ by forward division from the constant term. Its shifted digit
sums are integers bounded by $4bTV$ and multiply by $b$ at each step,
so they vanish on at least the original $4L$ starts. The remaining
polynomial has $1\le m=|P_*(b)|\le 4TV b^{4T}\le b^{8T}$. Hence
$\|m b^l Q(\pi)\|\le4TV b^{-4L}$ by the first $4L$ vanishing
digit sums, a contradiction.

## Version without a quantitative jet estimate

Using the [integer Subspace Theorem](20261229-change-alternative.md)
in place of Anderson, replace the count $\gg G^r$ by $\omega(H^r)$
and the threshold $c_*G^{r/(r-1)}$ by $O(H^{r/(r-1)})$.
Indeed take $h$ arbitrarily large but fixed. The same small-norm
exclusion for $|a|b^e\pi$ holds on every selected band since
$\log_b |a|\le T=o(e)$. There are $\gg h^r H^r$ selected sums
with a constant independent of $h$, whereas at most $O(H^r)$
are lost. Take the lower limit then let $h$ grow. In particular
the maximum in the opening statement is $\omega((\log X)^r)$.

For the [finite rectangle classification](20261229-fixed-rectangles.md)
one sign of $(b^6-1)\pi$ has a bounded number of nonzero digits
per cluster after a finite prefix. Indeed the bounded positive integer
coefficients occupy disjoint digit blocks eventually. Thus a subpower
cluster count $X^{o(1)}$ would already ensure the one-sign result
for every fixed degree applied to a sufficiently large integer translate of this image (choose the translate to make its integer part positive). A bound
$O(G)$ on that count would give the unrestricted conclusion for
all fixed degrees, including for $\pi^r$ itself. Neither the sparse
input nor a specific digit of $\pi$ is proved here.
