# Two rotation slopes shared by the affine images of π

**Label** — `proof sketch`. Use the same
[integer Subspace Theorem for curve periods](https://math.mit.edu/~drew/leopoldt/#CurvePeriodSubspace)
as in [the prescribed rotation exclusion](20261228-prescribed-rotation.md).
The arithmetic input is needed only for a single rotation below.
The rigidity and relative error arguments are elementary.

Fix an integer base $b\ge2$ and let $x$ range over **all**
$r\pi+s$ with $r,s\in\mathbb Q$, $r\ne0$. Index fractional digits
from zero. A rectangular coding is
$$
     F(n\alpha,n\beta),\qquad n=0,1,\ldots ,
$$
on the two circles, with a digit-valued table on intervals of
finite partitions of each circle. Arbitrary phases can be absorbed
in the cuts. Use half-open arcs, allowing a single whole circle.

* **Exact tails.** If any such coding occurs as a tail, there is
  just **one unordered pair** of circle frequencies up to signs
  after the normalization below, shared by every coding of every
  such $x$. In particular the set of possible ordered pairs
  $(\alpha,\beta)$ modulo one is countable. With at most $R$
  arcs per coordinate it is finite. For binary decimal rectangle
  indicators with proper nonempty sides even the original slopes
  agree up to signs and exchange. This leaves open whether a
  single pair works.
* **Changing models.** Fix an arbitrary irrational first slope
  $\alpha$, including $\pi$. For almost every $\beta$, allowing
  the second coordinate saves only a vanishing fraction of the
  errors of the best one-rotation predictor of the first $N$
  digits. The result holds simultaneously for the whole family
  above and all bases. All cuts, phases and labels can change at
  every $N$, with a fixed bound on the number of first-coordinate
  arcs. The number of second-coordinate arcs may grow as
  $o(\sqrt m/\log^4m)$, where $m$ is the one-rotation error count. For
  almost every pair the benchmark is simply the error count of
  the best **constant** digit. A deterministic construction also
  gives a computable $\beta$ algebraically independent of $\pi$
  for the fixed first slope $\pi$.

## Where the arithmetic enters

For fixed irrational $\alpha$ and fixed $R$, let $m_R(N)$ be the minimum number of mismatches
on $0\le n<N$ using just $\alpha$ with at most $R$ arcs. Then
$m_R(N)=\omega(\log N)$. Indeed on any $[L,2L)$ choose
$1\le h\le L/4$ minimizing $\|h\alpha\|$. On intervals of
$\lfloor L/4\rfloor$ indices the orbit points have at least
this spacing, so translation by $h$ changes only $O(R)$ predicted
digits in the window, uniformly in the cuts. Boundedly many errors
along any subsequence would leave identical blocks of actual digits
of length $\gg L$ at starts $i,i+h=O(L)$. This gives
$$
                \|b^i(b^h-1)x\|\le b^{-cL}
$$
for fixed $c>0$. Apply the cited theorem to the nearest integer
and $b^i,b^{i+h}$, using this error and the last two coordinates at
infinity and all coordinate forms at primes dividing $b$. The
power factors cancel and the product saves a fixed power of height.
Here $x$ lies in the curve-period field by
$\pi=4\int_0^1dt/(1+t^2)$. A fixed nontrivial rational dependence
on a subsequence is impossible by division by the largest power
and irrationality, since $h\to\infty$. Summing the diverging
minimum error over dyadic windows proves the claim.

The argument also excludes an exact coding when
$\dim_{\mathbb Q}\langle1,\alpha,\beta\rangle<3$.
In rank two write the slopes as integer multiples of one
irrational $\theta$ plus rational offsets of common denominator
$D$. Use shifts $h=Dq$ minimizing $\|q D\theta\|$ over
$1\le q\le L/(4D)$ and apply the spacing argument on each
residue class separately to its fixed circle partition.
Rank one gives periodic digits. In rank three the table has
essential dependence on both coordinates since otherwise the
coding reduces to one rotation.

## Recovering the two directions

After dropping prefixes and taking fractional parts, the resulting
numbers are still in our affine family. For two of them $x,x'$
there are nonzero integers $q,q'$ divisible by $b-1$ with
$q x-q' x'\in\mathbb Z$. Write $\omega=(\alpha,\beta)$ and
$$
 X(t)=\sum_{j\ge0} b^{-j-1} F(t+j\omega),\qquad
 G_q(t)=e^{2\pi i q X(t)}
$$
and similarly for the second model. Then
$G_q(n\omega)=G'_{q'}(n\omega')$ for every $n\ge0$ by multiplying
the integral relation by $b^n$. The functions are continuous
away from the countably many translates of grid cuts, by uniform
convergence. Every orbit visits a cell with digit below $b-1$,
so $X(t)<1$ and $F(t)=\lfloor bX(t)\rfloor$.

The translation stabilizer of $G_q$ up to null sets is
$$
 H=\{a:X(t+a)-X(t)\text{ is constant modulo one a.e.}\}
$$
independently of the chosen nonzero multiple $q$ of $b-1$.
Indeed a stabilizing translation has difference modulo one in
the finite group of $|q|$-torsion. Under $t\mapsto t+\omega$
this difference evolves by multiplication by $b$. An invariant
distribution on a finite set is supported on cycles, and every
positive power of this rotation is ergodic, so the difference
is constant. Conversely any constant difference is killed by
$b-1$, as the same evolution shows. The constants give a
homomorphism from $H$ to the $(b-1)$-torsion, with kernel exactly
the translations preserving $F$ a.e., by the digit expansion.

In particular $H$ is finite. The first projections of the kernel
preserve the finite nonempty set of vertical cuts of $F$ at which
there is a jump on a positive-length interval. The corresponding
statement holds horizontally. Thus the projection orders $m_1,m_2$
of $H$ are bounded by $b-1$ times the respective numbers of arcs.
For decimal binary values the constant difference must vanish
since $X$ takes values in $[0,1/9]$ and no nontrivial finite
translation orbit fits there. Thus for an indicator of a product
of proper nonempty arcs, $H$ is trivial.

Each direction has a genuine jump of $G_q$ on some translated
grid line for a positive-measure set of transverse coordinates.
Indeed for each fixed transverse coordinate the variation of $X$
in the first coordinate is dominated by a sum of point masses,
putting at every shifted cut the corresponding term's weight
times $b-1$. This measure is finite. The variation of $G_q$
is dominated by $2\pi |q|$ times it. Thus absence of jumps on
a slice makes that slice constant a.e., by the one-sided limits
of the uniformly converging step sums. If no vertical line had
the stated property, countability would make almost every slice
constant, contradicting finiteness of $H$. Likewise horizontally.

Choose $1,\theta_1,\dots,\theta_k$ a rational basis of the span
of $1$ and the four slopes. For a common integer $D>0$ the four
slopes times $D$ are, modulo one, integer row vectors applied to
$\theta$. Within each pair these rows are independent. Compare
the two functions along $n$ divisible by $D$, thus on a dense
orbit in the $k$-torus. A jump on a vertical line for the first
model pulls back to a jump on a hyperplane with normal its first
row. If neither row of the other model is parallel, both its
countable cut families have measure zero on this hyperplane.
Indeed a nonparallel row maps each component of the level set
onto the circle with uniform measure. This applies also to the
first model's transverse coordinate. Choose a point with nonzero
jump off all other directions' cuts. Along dense orbit points
tending to it from the two sides the first model has different
limits and the second a common limit, impossible. The limits
follow first on finite truncations and then by uniform convergence.
Thus after a permutation the slopes agree up to nonzero rational
scalings and rational translations.

## Removing the scale ambiguity

The frequencies of $G_q(n\omega)$ with nonzero Fourier–Bohr
coefficient are precisely $k\cdot\omega\bmod1$ with
$\widehat G_q(k)\ne0$. Indeed approximate $G_q$ in mean absolute
error by trigonometric polynomials, whose errors on the orbit
have the same mean by Riemann integrability and equidistribution.
The characters $k\cdot\omega$ are distinct. Hence the group
generated by these frequencies is the same for the two models.

The integer vectors in the Fourier support generate the annihilator
of $H$. In fact $H$ is exactly the common kernel of the support
characters by Fourier uniqueness, and a subgroup of $\mathbb Z^2$
is recovered from its common kernel by Smith normal form. Its
intersection with the first axis is $m_1\mathbb Z\times\{0\}$.
Consequently the common frequency group, intersected with
$(\mathbb Q+\mathbb Q\alpha)\bmod1$, is the infinite cyclic group
generated by $m_1\alpha\bmod1$. The preceding direction argument
identifies this same rational line for the other model. Generators
of an infinite cyclic group agree up to sign. This proves the
claimed normalization
$$
          \{\,\pm m_1\alpha,\ \pm m_2\beta\,\}\pmod1 .
$$
For example among $\beta=\pi^j$ with integers $j\ge2$ and first
slope $\pi$, at most one $j$ can work across all these affine
images in each fixed base, by transcendence of $\pi$.

## Relative error even for moving cuts

Write $E_{R,S}(N)$ for the minimum errors using at most $R,S$
arcs in the two coordinates. For almost every $\beta$, with
$m=m_R(N)$, simultaneously for all $S\ge1$ and all large $N$,
$$
 0\le m-E_{R,S}(N)
   \ll_{b,R} \frac m{\log m}+ S\sqrt m\,\log^4 m .             \tag{2}
$$
In particular $E_{R,S}(N)\sim m$ if
$S=o(\sqrt m/\log^4 m)$. The proof works for any prescribed
target digits and irrational $\alpha$ whenever $m\to\infty$.
Since here $m=\omega(\log N)$, even
$S=\lfloor\sqrt{\log N}/(\log\log N)^4\rfloor$ is allowed.

**Compressing the sample.** Order the $N$ indices on the first
circle and record their target digits in this order. Then $m$
is the least number of deletions leaving at most $R$ changes
around the circle. Indeed an agreeing subsequence has this
property, and conversely one can extend the surviving labels to
the intervening gaps. This includes a constant labeling.

We can keep at most $b^2(R+1)m$ indices while preserving this
minimum exactly. Scan the ordered list backwards, recording
the minimum deletions in the processed suffix given a previous
digit $a$, a required final digit $c$ after the suffix, and
$0\le r\le R$ changes available, counting both boundary changes.
Cap all costs, including infinity, at $m$. For a new digit $d$
take the better of deleting it at cost one or using it at cost
$\mathbf1_{a\ne d}$ in the change budget with new previous
digit $d$. These operations commute with capping. No coordinate
of this cost vector decreases as a suffix is extended to its left,
since removing an extra position cannot increase the number of
changes. Skip a position entirely if the vector stays the same.
Every retained position increases the sum of the vector by at
least one, proving the size bound. At the end take the minimum
for $a=c,r=R$, which closes the circle. The retained list still
requires at least $m$ deletions, and restriction of an optimizer
gives the reverse inequality.

**Random second slope.** Call the retained ordered list $I$
and its size $M$. Define
$$
 D_I(\beta)=\sup_{J,K,c}
 \left|\sum_{n\in J,\ d_n\ne c}
          (\mathbf1_K(n\beta)-|K|)\right|
$$
where $J$ is any consecutive cyclic sublist of $I$, $K$ a circle
arc and $c$ a digit. Each rectangular predictor's error count on
$I$ differs by at most $RS D_I$ from the result of averaging its
second argument uniformly. At every fixed second argument the
first-coordinate predictor alone makes at least $m$ errors on
$I$. Thus $E_{R,S}(N)\ge m-RS D_I$, even for tables chosen after
observing $\beta$.

For Lebesgue measure in $\beta$ we have
$$
                  \|D_I\|_2\ll_b\sqrt M\log^2(2M).
$$
For a fixed $c$ and integer $h\ne0$, replace the centered indicator
by $e^{2\pi i h n\beta}$. The supremum over $J$ of these absolute
sums has norm $O(\sqrt M\log(2M))$. To see this, pad to a power of
two and write each cyclic sublist as $O(\log(2M))$ dyadic intervals.
Cauchy–Schwarz bounds the squared maximum by this factor times
the sum of squares over **all** dyadic intervals. At each level
orthogonality of distinct integer frequencies gives integral at
most $M$. To return to arcs use upper and lower continuous
piecewise linear approximations with transition widths $1/M$.
The mean errors are $O(1/M)$ and their nonconstant Fourier
coefficients are bounded by $O(\min(1/|h|,M/h^2))$ by integration
by parts. For very short arcs use zero as minorant and for long
ones use the complementary construction. Sum the bounds and take
the maximum over the $b$ digits.

**All prefix lengths.** For each large $j$ check just the first
$N$ at which $m_R(N)$ reaches
$\lfloor 2^j(1+k/j)\rfloor$, $0\le k<j$. These prefixes exist
since the minimum increases by at most one per position and
diverges. At each check the probability of
$D_I>2^{j/2} j^4$ is $O_{b,R}(j^{-4})$. Even after summing
over the $j$ checks this is summable. Borel–Cantelli applies.
Between checks $E_{R,S}$ cannot decrease for any fixed $S$,
while $m$ rises by $O(m/\log m)$, proving (2).

The proof with $R=1$ allows any fixed ordering, and compares a
single random rotation with the best constant digit. Apply it
first to $\alpha$, with $R$ fixed arcs on that new coordinate,
then (2) to $\beta$. Fubini gives the stated almost-every-pair
conclusion. All simultaneous assertions over bases, rational
affine images and fixed arc bounds use only countable intersections.

## A computable second slope

For precision, one can select a single computable $\beta$ for
$\alpha=\pi$ satisfying (2) for the entire indicated family,
and with $P(\pi,\beta)\ne0$ for every nonzero
$P\in\mathbb Z[X,Y]$. This selection uses the target digits.
It does not identify a familiar constant as a valid second slope.

Enumerate the choices of base, rational affine map and $R$ by
$i=1,2,\ldots$. The finite checks above are computable. All
ordered comparisons and digits are decidable by enclosing $\pi$
to sufficient precision, since no relevant rational equality is
possible. The searches for the first prefix reaching each required
cost terminate by the arithmetic argument. For a fixed retained
list the bad set $D_I>2^{j/2}j^4$ is a finite union of intervals
and points with algebraic endpoints. Indeed order the fractional
parts of $n\beta$ on finitely many rational parameter intervals.
For each filtered list the extreme arc discrepancies are obtained
as limits with endpoints at sampled points, so they are piecewise
linear there. The probability bounds above have computable
constants by the dyadic and linear approximation estimates.

For each $i$ drop enough initial scales that the remaining sum
of bad probabilities is below $2^{-i-2}$. The union of the
**interiors** of the remaining bad sets has computable measure
also inside any rational interval, by finite unions and the
summable tail bounds. Start in $[0,1]$. At stage $l$ take the
first closed rational subinterval certified by the dovetailed search
below, of length below $2^{-l}$ certified to have positive remaining
measure and with $|P_l(\pi,t)|$ certified bounded away from zero
throughout, by dovetailing the tests. Here $P_l$ enumerates the
nonzero integer polynomials in two variables. Such intervals
exist by transcendence of $\pi$, since each polynomial removes
only finitely many points. Use nested intervals, breaking ties
by enumeration order. The computable limit avoids the open union
and is transcendental over $\mathbb Q(\pi)$, so also avoids all
algebraic boundary points. This proves the construction.
