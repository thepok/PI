# One multiplier for many possible period and rank failures

**Label** — `proof sketch`, conditional on the cited preprint. This
improves the count of disjoint intervals in the
[growing-rank note](20261227-pi-growing-rank.md) and gives an explicit
tradeoff with the length of a real affine predictor. The result controls
the total lag-two weight, leaving its direction open.

## Statement

For $X$ sufficiently large put
$$
 G(X)=(\log X)^{3/2}/\log\log X .
$$
For all integers $N,b\ge2$ and real $X$ with $X_0\le X\le N$,
put $I=[\lceil N/\sqrt X\rceil,N)$. The following assertions hold
for the fractional base-$b$ digits $d_i$ of $\pi$, starting with $d_0$.
There are $B\gg G(X)$ disjoint integer intervals of starts inside $I$
with **all** the properties below. The implied constant and $X_0$
are absolute. Intervals may depend on $N,X,b$, and the digit windows
may extend beyond their interval of starts.

1. For every integer $1\le k\le N/X$ the length-$k$ windows on each
   interval affinely span $\mathbb R^k$. An exact real affine prediction
   of the last digit from the preceding $k-1$ makes at least $B$ errors
   on $I$, even if the rule changes between these intervals.
2. On each interval and for every integer $1\le c\le b^{N/X}$ there
   is a start $n$ with $\|c b^n\pi\|\ge1/(b+1)$, where the norm denotes
   distance to the nearest integer. The start can depend on $c$.

In particular for each fixed $0<\beta<1$ one may take $X=N^{1-\beta}$,
giving $B\gg_\beta G(N)$ with simultaneous span up to $N^\beta$.
For $\beta=3/4$ this uses starts from $\lceil N^{7/8}\rceil$ onward,
hence also inside the [earlier span window](20261227-pi-affine.md).
Taking $X$ sufficiently large but fixed gives a positive constant
times $N$ as a memory range, with only a constant count guaranteed.
Smaller $X$ allows longer windows at the cost of fewer intervals.

## External input and scope

Christopher Anderson, [*Digit changes, binary returns and discrepancy
of radix orbits*, v1.0, 23 December 2026, Theorem 4, p. 5](https://www.alphaxiv.org/abs/2612.digit-changes-binary-returns-radix-orbits.pdf#page=5),
takes $x\in\mathbb R\setminus\{0\}$ and
$\gamma\in\mathbb Z[i]\setminus\{0\}$ with $e^{\gamma x}\in\mathbb Q(i)$.
Use $x=\pi$, $\gamma=2i$, so the exponential equals one. In our
notation for each sufficiently large integer $h$ there are parameters
$$
 m_h=O(h^2\log h),\qquad
 \log R_h=O(\log h),\qquad \log U_h=O(h\log h)
$$
with $R_h,U_h>1$ such that, **for every** integer base $b\ge2$ and
positive integer $D$, the exceptional integer exponents
$$
 i>U_h(1+\log_b D),\qquad \|D b^i\pi\|\le b^{-i/h}
$$
are covered by fewer than $m_h$ intervals $[a,R_h a)$.
The paper allows the repeated-fibre case $e^{\gamma x}=1$ explicitly
in its proof, p. 6. The estimates are uniform in $b,D$. This is an
audit of the statement and its application, not an independent
verification of the interpolation proof. The main digit-change
conclusion of that paper alone would not give the needed uniformity.
The [earlier argument](20261227-pi-growing-rank.md) using Darling
stands separately.

## Choosing the bands and the multiplier

Write $J=\lfloor(\log_2 X)/2\rfloor-1$, $j_*=\lfloor\log_2 N\rfloor$.
Use the $J$ dyadic bands $[P,2P)$ with $P=2^j$ for
$j_*-J\le j<j_*$. Their smallest left endpoint $P_*$ satisfies
$N/\sqrt X\le P_*\le4N/\sqrt X$. All the bands are inside $I$.
Choose $h$ dyadic of order $c_0\sqrt J/\log J$, rounding down, with
$c_0>0$ an absolute constant small enough as specified below.
Enlarge the cutoff $U_h$ to at least $10h$ if necessary and set
$$
 K=\left\lfloor\frac{P_*}{2J U_h}\right\rfloor .
$$
Since $\log U_h=O(\sqrt J)$ and $P_*\ge(N/X)\sqrt X$,
we have $K\ge8N/X$ for all large $X$, uniformly in $N\ge X$.
On each band $U=P/h$ is an integer and $K\le U/20$.
For example $X=\sqrt N$ gives $K=N^{3/4-o(1)}$ on bands starting
at or beyond $N^{3/4}$.

Mark a band if, for some $i\in[P,2P)$ and some integer $1\le c\le b^K$,
$$
 \|c b^i\pi\|\le b^{-6U}. \tag{1}
$$
Choose just one witness per marked band. Let $D$ be the product of
their multipliers $c$, or one for the empty product. All bands now
use the **same** $D$. Indeed $\log_b D\le JK$, so
$$
 U_h(1+\log_b D)\le U_h+P_*/2<P_*,\qquad
 \|D b^i\pi\|\le (D/c)b^{-6U}\le b^{JK-6U}\le b^{-i/h}.
$$
The last inequality uses $JK\le P_*/(2U_h)\le U/20$ and $i<2P$.
An interval $[a,R_h a)$ meets $O(1+\log R_h)$ dyadic bands.
Consequently the number of marked bands is $O(h^2(\log h)^2)$,
at most $J/2$ by choosing $c_0$ small enough and then $X_0$ large.
In each unmarked band pack $\lfloor h/24\rfloor$ disjoint intervals
of $24U$ starts each. Thus $B\gg Jh\asymp G(X)$.

## Affine span and word counts

Here is the Hankel argument to keep track of the multiplier size.
Suppose the $24U$ windows starting from $i$ fail to span affinely,
with $1\le k\le K/8$. Solve a nontrivial affine relation for its
last digit with nonzero coefficient at offset $r\le k-1$.
Then the $12U$ by $m$ matrix $(d_{i+t+j})_{0\le t<12U,\ 0\le j<m}$
with $m=\lfloor K/2\rfloor$ has rank at most $r+1\le k$:
every column from $r$ on is in the span of earlier ones and the
ones vector by translating the relation. This includes $r=0$. All required starts lie in the $24U$ interval.

Put $M=(2bm)^2$. Multiply this matrix by all vectors in
$\{0,\ldots,M\}^m$. On at most $k$ independent rows there are
at most $(bmM+1)^k<(M+1)^m$ images, since $3k<m$ for large $K$.
A collision yields a nonzero integer polynomial $A$ of degree below
$m$ and coefficients bounded by $M$, with $(A(E)d)_{i+t}=0$
for $0\le t<12U$ and $E$ the forward shift.
If $A=(X-b)C$, division from the constant term keeps $C$ integral
with coefficients bounded by $M$. Write $y_t=(C(E)d)_{i+t}$.
Then $y_{t+1}=b y_t$ for $0\le t<12U$ and
$|y_{12U}|\le bmM<b^{12U}$. Thus $y_0=0$ by integrality, preserving
all the row equalities after division. Repeat until $A_*(b)\ne0$.
For $c=|A_*(b)|$ the first $12U$ digits cancel column by column, so
$$
 1\le c\le mM b^m\le b^K,\qquad
 \|c b^i\pi\|\le mM b^{-12U}\le b^{-6U}.
$$
Indeed $\log_b(mM)\le 4+3\log_2 m=o(K)$ uniformly in $b$.
This contradicts the choice of band. The eigenvalue bound in the
affine note follows on the new intervals by the same determinant proof.

For $1\le p\le K$ a period-$p$ block of length $8U$ starting anywhere
in the band would also give (1) with $c=b^p-1$ by repeating that
block's first period. Apply the local-diversity and exit arguments of
the growing-rank note: only periods $p\le k$ need exclusion there.
Thus its clipped sum holds with $B\gg G(N/k)$, and for
$Y=N/b^k$ sufficiently large the $(k+1)$-st largest count on
$[\lceil\sqrt{Nb^k}\rceil,N)$ is $\gg G(Y)/(bk)$.
Indeed take $X=Y$. If the rank is below $G(Y)/(bk)$, the total
number of nonmenu starts is at most $b^kG(Y)=o(P_*/h)$.
Every packed interval then has a menu start in its first half,
and its second half contains a nonmenu start by local diversity.
At most $bk$ different destination words account for the $B$ exits.
The same reasoning allows a common decimal window for
$1\le k\le(1-\epsilon)\log_{10}N$ by using $X=N^\epsilon$.

## Lag-two mass and the remaining gap

Fix a packed interval beginning at $i$ and $1\le c\le b^K$. If
$\|c b^n\pi\|<1/(b+1)$ for all its starts, the signed nearest-integer
errors satisfy $e_{n+1}=b e_n$ within the interval: the difference
is integral and has modulus less than one. Hence
$|e_i|<b^{-(24U-1)}/(b+1)\le b^{-6U}$, again (1).
For $b=10$, take $c=99$ to get, on the whole interval of starts $I$,
$$
 \sum_{n\in I}(1-\cos(2\pi\cdot99\cdot10^n\pi))
 \ \ge\ (1-\cos(2\pi/11)) B .
$$
This strengthens a lower bound for the denominator in the lag-two
[test](20261227-lag-two.md). It gives no cancelling sign in the weighted numerator and
therefore no fourth recurrent pair, prescribed digit or V1.

## Which assumptions drive the improvement?

The same Hankel proof gives a separate improvement under the earlier
[Darling input](20261227-pi-growing-rank.md#arithmetic-input-and-period-exclusion).
In those unmarked bands take $K=U$ in the affine proof, with its own
$h=P/U$. Condition (1) with $1\le c\le b^U$ would give
$q=c b^i\in[b^P,b^{3P}]$, $c\le q^{1/h}$ and
$\|q\pi\|\le b^{-6U}\le q^{-2/h}$, a contradiction.
On the original intervals with $P\ge N^{3/4}$, $h=o(\log N)$,
this allows all $k\le N^{3/4}/\log N$ at the original count
$B\gg (\log N)^{5/4}/(\log\log N)^{3/4}$.
Thus the affine extension itself does not rest on Anderson's theorem.

An arbitrary deterministic rule for the next digit from the preceding
$r$ digits has a different range. If $b^r\le K$, a correct run on
$24U$ starts would repeat a state among the first $K+1$ starts.
Deterministic continuation then gives period at most $K$ on at least
$8U$ digits beginning inside the band, which is impossible. The rule
may include rounding or a nonlinear transformation, but it must stay
fixed within that interval.

## An all-base control with no exceptional exponents

**Label** — `proof sketch`. Even the uniform conclusion about exceptional
exponents in Theorem 4 is compatible with exactly three recurrent
decimal pairs. The control below has an empty exceptional set above
a smaller cutoff. This comparison concerns the approximation bound
alone. It does not impose the exponential identity used to prove it
for $\pi$.

Let $\mu$ be a compactly supported $s$-Ahlfors regular probability
measure on the real line, $s>0$. Thus balls of radius $0<r\le1$
centered on the support have mass comparable to $r^s$. Fix $C>2/s$.
For $\mu$-almost every $x$, for all sufficiently large integers $i$,
simultaneously for all integers $b\ge2$ and $1\le D\le b^i$,
$$
 D\|D b^i x\|>(bi)^{-C}. \tag{2}
$$

Fix $b,i$ and group the multipliers by $A\le D<2A$ with $A$ a power
of two. A failure puts $x$ within $\delta=(bi)^{-C}/(A^2 b^i)$ of
some $p/(D b^i)$. Distinct centers in one group differ by
$$
 \frac{|pD'-p'D|}{DD'b^i}\ge\frac1{4A^2b^i}.
$$
The common factor $b^i$ occurs only once in the denominator of this
spacing bound. Select a support point in each distinct closed
$\delta$-ball meeting the support. For large $i$ the balls of radius
$r=1/(16A^2 b^i)$ around these points are disjoint, so there are
$O(r^{-s})$ of them. Their concentric $2\delta$-balls cover all
bad points on the support. The mass for the group is therefore
$O((bi)^{-Cs})$. There are $O(i\log b)$ groups, and
$\sum_{b\ge2}\sum_{i\ge1}i(\log b)(bi)^{-Cs}<\infty$.
Borel–Cantelli proves (2).

Consequently, for all large $i$ and every integer $h\ge1$,
$$
 i/h\ \ge\ \log_b D+C(1+\log_b i)
 \quad\Longrightarrow\quad
 \|D b^i x\|>b^{-i/h}.
$$
The hypothesis already implies $D\le b^i$. In Theorem 4's notation
one may take $U_h=Lh\log h$ for fixed $L>2C/\log 2$ and all
sufficiently large $h$. Indeed $i\ge U_h(1+\log_b D)$ implies
$\log_b D\le i/(2h)$, and $C(1+\log_2 i)\le i/(2h)$ follows by
checking at $i=Lh\log h$ and using monotonicity of
$(1+\log_2 i)/i$ thereafter.

The coefficient **one** of $\log_b D$ in the empty-set criterion is
sharp with an additive $O(1+\log_b i)$ allowance. Fix $b,h$.
For every real $x$ and every $i$, partition the circle into
$Q=\lceil b^{i/h}\rceil$ equal arcs and place the $Q+1$ points
$j b^i x$ for $0\le j\le Q$. Two share an arc, furnishing
$1\le D\le Q$ with $\|D b^i x\|\le1/Q\le b^{-i/h}$.
For any $0\le\lambda<1$, this $D$ satisfies
$i/h\ge\lambda\log_b D+C(1+\log_b i)$ for all sufficiently large $i$.
Here $D$ may vary with $i$. This sharpness argument makes no claim
about how many exceptional exponents can share a fixed multiplier.

For example, after any fixed prefix take independent fair decimal
blocks $11$ and $12$. The dimension is $s=\log 2/\log 100$.
Almost surely the recurrent pairs are exactly $11,12,21$.
Relabeling the two digits allows any prescribed digit to be omitted.
More generally, for a prescribed word $w$ of length $k+1\ge2$,
choose a digit $a$ different from its first and last digits. Use
independent blocks $u a^{k+1}$ with $u$ uniform over all length-$k$
words. Every shorter word recurs almost surely. A copy of $w$ cannot
fit in $u$, and crossing a separator would put $a$ at an endpoint.
Thus $w$ is absent from the tail, or absent everywhere if the
construction starts at the first fractional digit. Here
$s=k/(2k+1)$. In both constructions level-$j$ cylinders on the
aligned grid of block length $\ell$ have equal positive mass
$10^{-j\ell s}$ when allowed. A ball of radius comparable to the
grid spacing meets boundedly many cells and contains a full finer
cell at its support center, giving the required regularity. Prefixing
is an affine rescaling. By the
[finite-prime packing argument](../negative/20261213-ridout-decimal-separator.md#packing-argument),
the same points almost surely satisfy all the stated finite-prime
inequalities as well.
