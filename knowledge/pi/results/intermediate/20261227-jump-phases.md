# Exact rank for local digit products and jump phases

**Label** — `proof sketch`, using the [interval rank theorem](20261227-interval-rank.md).
Let $d_n$ be the fractional digits of $\pi$ in a fixed base $b\ge2$,
indexed from zero. Fix $C,\epsilon>0$. Take any integer row and
offset sets $I,J$ in $[0,CN]$, each a union of a bounded number
of intervals. Suppose $|I|\ge|J|+\epsilon N$. All assertions below
hold for all sufficiently large $N$.

Root an arbitrary forest on vertex set $J$. For each row $n\in I$
retain a constant 1 and the digit $d_{n+u}$ at each root $u$.
For each oriented edge $e=(u,v)$ use the two digits
$x=d_{n+u}$ and $y=d_{n+v}$ to form one further column. The
principal case is the path $0,1,\ldots,k$ with adjacent edges.
The resulting matrix has $1+|J|$ columns.

## Choosing centered products

Independently on each edge take either
$$
       P_h(x,y)=(x-h)(y-h)
       \qquad\text{or}\qquad
       Q_h(x,y)=(x-y)^2-h(x+y).
$$
The types can be fixed in advance. Choose the parameters in any
order. At every step all but at most one real value are available,
and every sequence of permitted choices gives full column rank.
Thus even restricting to digit centers $0,\ldots,b-1$ gives at least
$(b-1)^{|E|}$ full-rank assignments, where $E$ is the edge set.
These are actual local products. For instance one can ask for each
successive adjacent product either uncentered or centered at 9
in decimal. The permitted choice may depend on earlier choices.

For a **common** parameter $h$ on all the edges, let $l(h)$ be the
loss from full column rank over $\mathbb C$. Then
$$
                    \sum_{h\in\mathbb C}l(h)\le |E|. \tag{1}
$$
Every fixed transcendental $h$ gives full rank, since all the minors
are rational polynomials in $h$.

Indeed subtract the constant term $h^2$ from each centered product.
The coefficient of $h$ is always $-(x+y)$. The roots and all edge
sums recover the original digits by following each tree out from
its root. Hence these columns together with 1 have full rank by the
interval theorem. Choose a nonsingular maximal minor on these rows.
The corresponding minor of the parameterized matrix is affine in
each parameter separately with nonzero coefficient on the product
of all parameters. When selecting one parameter, keep nonzero the
coefficient of the product of those still unselected. This rules
out at most one value. Setting all parameters to the same $h$ gives
a nonzero polynomial of degree $|E|$. At a rank loss of $l$ its
vanishing order is at least $l$, by multilinearity of the determinant
or constant column operations making $l$ columns vanish there.
Summing orders gives (1).

Two real-valued choices without a centering parameter are also
available. Use either the minimum or the maximum, or use either
the upward or the downward jump size $(y-x)_+,(x-y)_+$.
These pairs sum to $x+y$ or differ by $y-x$, respectively.
For each such two-way choice there is a full-rank assignment across
the forest. Expand the determinant giving full rank on the sums or
differences by multilinearity. For the two uniform assignments the
sum of their rank losses is at most $|E|$, since the two column
spaces after quotienting by the roots and constant together contain
the $|E|$ independent sums or differences.

The upper bound in (1) can be reduced to $|E|-u$ if the
uncentered edge columns add $u$ dimensions beyond all the raw
digit columns and the constant. Modulo the root columns and the
constant the family is $A-hB$ with $B$ injective. Every deficient
kernel vector belongs to $A^{-1}(\operatorname{im}B)$, of dimension
$|E|-u$. It is an eigenvector of any linear extension of $B^{-1}A$
from this subspace. Distinct eigenspaces add directly.

## Fixed jump phases

Use the real columns $\sin(\theta(y-x))$ on all edges.
For every real $\theta$ with $\cos\theta$ transcendental, the
matrix has full rank. This includes $\theta=1$ by the
[Hermite–Lindemann theorem](https://isa-afp.org/browser_info/current/AFP/Hermite_Lindemann/outline.pdf#page=22),
since algebraic $\cos 1$ would make $e^{i}$ algebraic.
The same holds for the complex columns
$$
 e^{i\theta(y-x)}=\overline{e^{i\theta x}}\,e^{i\theta y}
$$
whenever $e^{i\theta}$ is transcendental. The phases are genuine
functions of adjacent digits on the path. On a matching of
consecutive pairs the root digits together with the edge phases
give one new independent column per pair.

For the real assertion divide by $\sin\theta$. For any integer
$m$ with $|m|\le b-1$, $\sin(m\theta)/\sin\theta$ is an integer
polynomial in $z=\cos\theta$ of degree at most $b-2$, by the
two-term trigonometric recurrence, with value $m$ at $z=1$.
There the roots and differences give an invertible linear change
of the digit columns. A maximal minor is therefore a nonzero
polynomial in $z$ of degree at most $(b-2)|E|$. For the complex
assertion replace the columns by $(z^{y-x}-1)/(z-1)$ with
$z=e^{i\theta}$, using the constant column. These Laurent polynomials
have the same values at 1.

The real argument also gives, for algebraic $z=\cos\theta$ of
degree $D$ and $\sin\theta\ne0$, rank loss at most
$(b-2)|E|/D$. Indeed a rational polynomial vanishing at $z$ to
order $l$ is divisible by the $l$-th power of its minimal polynomial.
In decimal, for example, $\theta=2\pi/19$ gives $D=9$ since
$e^{2\pi i/19}$ has degree 18 and is quadratic over its real subfield.

For the transcendental phases, the polynomial interpolation assertion
of the interval theorem also transfers. Under the alternative size assumption $|I|\le d|J|-\epsilon N$
for a fixed integer $d\ge1$, the degree-$d$ lifted rows of these
features are independent. Indeed the normalization of each edge is
an invertible affine change at the actual parameter and the specialization
at 1 is an invertible change on the original digit rows. Thus a minor
of the normalized tensor matrix is nonzero at 1 and hence also at
the transcendental parameter.

## Full rank of consecutive jump windows

Fix $0<\lambda<1$, put $k=\lfloor\lambda N\rfloor$ and take $N$
consecutive starts from any $0\le i\le CN$. For an edge function
$f$, consider 1 and the $k$ Hankel columns
$f(d_{n+j},d_{n+j+1})$, $0\le j<k$. Call $f$ deficient if these
columns are dependent. For all sufficiently large $N$ we have the
following conclusions.

* If $\lambda<1/3$, all but at most one real $h$ give full rank
  for $P_h$. The same statement holds separately for $Q_h$.
  Also at least one of the minimum and maximum streams gives full
  rank, as does at least one of the two one-sided jump sizes.
* More generally any list of $m\ge2$ distinct candidate parameters
  contains a full-rank one if $\lambda<(m-1)/(m+1)$. For the
  eighteen signed decimal gaps $h=\pm1,\ldots,\pm9$ in $Q_h$ this
  allows $\lambda<17/19$. A successful parameter may vary with
  the interval.
* The real sine jump with $\theta=2\pi/19$ in decimal has full rank
  for $\lambda<1/17$. The transcendental choices above work for every
  $\lambda<1$.

Indeed choose $K=\lfloor(N+k)/2-\xi N\rfloor$ with small fixed
$\xi>0$, so $K>k$. Take a path with $K$ edges and $N+k-K$ starts
from $i$. The required margin for the interval theorem holds.
Any deficient function on the original window loses at least
$K-k+1$ ranks on the path. Shift its affine relation by
$0,\ldots,K-k$ places to get that many independent relations,
since the shifted nonzero linear parts have distinct first
nonzero indices. The extra root column changes none of them.
Now $m(K-k+1)>K$ for $\lambda<(m-1)/(m+1)$ and sufficiently
small $\xi$, giving the first two claims by (1). For the third
use $K-k+1>8K/9$ when $\lambda<1/17$. For transcendental
parameters take the path with $k$ edges directly.

The possible common-parameter exception matters. On a three-pair
tail with a loop at $a$ and isolated digit $a+h$, $P_a$ is
identically zero and $Q_h$ is constant. The [sparse decimal
control](20261227-sparse-subspace.md) realizes such a tail while
retaining the rank input. No fourth pair or rank gain over the
entire raw digit window follows.

## A simultaneous test for all three-pair tails

For decimal digits $a\ne b'$ let $p(t)=(t-a)(t-b')$ and put
$$
 f_{a,b'}(x,y)=p(x)+p(y)+\sqrt2(x-a)(y-a).
$$
Its zeros on digit pairs are exactly $aa,ab',b'a$. The irrational
part requires one digit equal to $a$ and the rational part then
forces the other to equal $a$ or $b'$. Modulo constants the test is
$$
 x^2+y^2+\sqrt2xy-(a+b'+\sqrt2a)(x+y).
$$
All 90 slopes are distinct. The path argument only requires the
coefficient of the slope to be $-(x+y)$, so at most one test can
be deficient below width ratio $1/3$. At least one has full rank
below width ratio $89/91$.

If a long full-affine interval sees just one such triple and there
is a departure in the interior as in the
[fourth-pair argument](20261227-fourth-rank.md), then the corresponding
$k-1$ shifted test columns are independent even modulo all $k$ raw
columns and the constant. The same holds for each test separately,
since their differences are affine. All 90 tests having full rank at
arbitrarily late starts would force four recurrent pairs. No such
claim follows from the one-exception estimate.
