# Three digits in one of logarithmically many powers, in a finite window

**Label** — `proof sketch`. Fix $\epsilon>0$. The following is uniform in integers $b\ge2$. Use zero-based
fractional positions of $\pi$ in base $b$. For every sufficiently large
integer $T$, for at least one
$$
      1\le m\le (1+\epsilon)\log T
$$
there are **three different aligned length-$m$ blocks** wholly in
$[T,256T)$. Equivalently, three different digits occur in base
$b^m$ on this window. One need only try $1,2$ and the odd primes.
The logarithm is natural. The base may vary with the window.
This does not prove three recurrent digits in any one base.

The proof uses only the [irrationality measure for π](20261227-ternary-order.md#how-much-arithmetic-input-is-needed)
and the [prime number theorem](https://mathworld.wolfram.com/ChebyshevFunctions.html).
More generally any fixed finite irrationality exponent suffices if
256 is replaced by a sufficiently large constant. The conclusion
concerns the actual finite window, without an assumption about how
quickly transient patterns disappear.

## Proof

Write $H=\lfloor(1+\epsilon)\log T\rfloor$. The two intervals
$$
                    [3T,26T),\qquad [28T,230T)
$$
cannot be periodic with any period $p\le 2H$. Indeed if $l$ digits
starting at $i$ were periodic with this period,
continuation would give a rational approximation with denominator
$q=(b^p-1)b^i$ and error at most $b^{-i-l}$. In both intervals
$l>6.104 i+7.104p$ for large $T$, contradicting the cited bound.
For a larger irrationality measure choose the endpoints of the
two interior intervals successively with ratio larger than the
measure, leaving gaps of length at least $T$.

Suppose on $[T,256T)$ there are at most two templates at each tested
size (aligned blocks start at multiples of the size). At each size
both must occur even among complete blocks in $[2T,240T)$,
by nonperiodicity. Relabel the two digits as bits. At size two
either one coordinate is fixed, or both templates obey the same
internal rule of equality or alternation.

Consider complete blocks of an odd tested size $m$ in $[2T,240T)$.
All their coordinates and neighboring positions obey the size-two
constraints. If a coordinate was fixed, relabel its digit zero.
Any $m$-template containing a one then prescribes the parity of
its start. Under the equality or alternation rule a template with
an internal violation also prescribes the parity of its start, as
violations can occur only across even boundaries. In either case,
if both templates prescribe a parity in this way, the sequence of
blocks must be periodic of period two, which is impossible on either
interior interval. So at least one template is clean, meaning all
zeros in the fixed-coordinate case and satisfying the rule internally
in the other cases.

For alternation both templates must be clean. Otherwise the one
with a violation can start only on one parity. On any two successive
clean blocks the first and last bits of the common clean template
are equal since $m$ is odd. Hence the boundary between the two
blocks must be even. Each interior block of the parity eligible for
the violating template has clean neighbors on both sides, with
one boundary odd. It cannot itself be clean. Thus again we have
period $2m$ away from the endpoints, a contradiction.
Consequently any failure of alternation in either interior interval
is at a multiple of every tested odd $m$, since it must cross
a block boundary. Take one such failure in each interval.

In the remaining cases, at each odd size both templates are
constant, or one is constant and the other nonconstant. In the
latter situation nonconstant blocks cannot be adjacent, because
they require a fixed start parity. If all odd sizes have only
constant templates, take an ordinary digit change in each interior
interval. Both changes occur at multiples of every tested odd size.

Otherwise let $m_0$ be the largest tested odd size with a nonconstant
template and let $a$ be its constant digit. Choose in each interior
interval a complete nonconstant $m_0$-block (otherwise period one
on the interior except for the two end fragments, which is likewise
excluded by the same strict length margin). Mark the first position
$t$ in that block whose digit differs from $a$. Since the preceding
block was constant, at least $m_0$ copies of $a$ precede that mark.

At any other odd size with both templates constant, this mark is
a boundary. At an odd size $m\le m_0$ having a nonconstant template,
the $m$-block containing the mark cannot be constant, as the mark is
a change and the $m$ preceding digits are all $a$. Indeed if its
preceding digit lies in the same block this is immediate. Otherwise
the preceding complete block is $a^m$, so the constant template is
$a^m$. Thus in either case the marked block is nonconstant.
The preceding block must now be constant, and its final digit is
among the preceding $m_0$ digits. Hence the constant digit at size
$m$ is also $a$. The mark is at the first deviation from $a$ in
the unique nonconstant template. Its residue modulo $m$ is fixed.

In every case the distance between the two chosen positions is
positive, at most $256T$, and divisible by all tested odd primes.
Their product through $H$ is $\exp((1+o(1))H)>256T$, a contradiction.
In fact if sizes one and two have at most two templates, the
product of **all** odd primes through $H$ with at most two templates
is at most $256T$ by the same argument. Thus at least
$(\epsilon-o(1))\log T/\log\log T$ odd prime sizes then have three
or more templates.

## Full least common multiple bound

Call a size good if it has at most two templates. Suppose one and
two are good, and now include **all** good odd sizes through $H$.
Set $Q$ equal to their least common multiple. We claim the least common multiple of good **prime powers** through $H$
is at most $256T$. When $Q\le8H$ this follows from $8H^2<256T$.

When $Q>8H$, all the chosen marks throughout the buffered interior
$[2T+4H,240T-4H)$ are congruent modulo $Q$ by the same reasoning.
In the clean cases use every change of the applicable rule. Each has
long clean runs on both sides. For a good even size, each of these
runs contains a full aligned block, and the two templates seen on the
two sides are different. This also holds for alternation since the
phase flips and the aligned starts are even. Hence no block of that
size can cross a mark in its interior.

In the nonconstant case use the first deviations of all the
nonconstant $m_0$-blocks as marks. At each chosen interior mark
there are at least $3H$ preceding copies of $a$, since another
nonconstant $m_0$-block has its mark at distance at least $Q$.
For any good even size at most $H$, one template is thus entirely
$a$. The other one containing the mark has its first deviation at
the mark, forcing the residue just as before. Thus in either case
every good size divides the common distance. This proves in particular
that if $\operatorname{lcm}(1,\ldots,H)>256T$, at least one size
through $H$ must have three distinct blocks.

## Many exceptions to every two-symbol choice

For any fixed $\rho>0$, on the larger window $[T,T^{1+\rho})$ some
single size $m\le(1+\epsilon)\log T$ has $\gg_{\rho,\epsilon}\log T$
aligned blocks outside **any** two chosen values. Pack disjoint
windows $[U,256U)$ with $U=256^jT$, up to
$T^{1+\min(\epsilon/2,\rho)}$. There are $\gg_{\rho,\epsilon}\log T$
of them. Use the same cutoff $H$ throughout. On any window with
sizes one and two good, the tested odd primes having three or more
blocks have log product at least
$$
          (1+o(1))H-\log(256U)\ge(\epsilon/3)\log T .
$$
Thus they make up a positive fraction of the tested odd primes.
If at least half the windows have both small sizes good, average
over those primes. Otherwise average over sizes one and two.
Some size has three different values on a positive fraction of the
windows. Each such window contributes an exception to any two values.
The exceptions need not all agree with one another.

Under the [external one-term estimate](20261227-shifted-blocks.md#separation)
for a fixed base $b$, the original conclusion holds on every
$[T,(1+\gamma)T)$ for fixed $\gamma>0$. Indeed a periodic interval of
length $\gg_\gamma T$ there with period $p\le 2H$ gives
$\|(b^p-1)b^i\pi\|\le (b^p-1)b^{-\Omega_\gamma(T)}$.
This contradicts the estimate since $b^p-1$ is polynomial in $T$.
One may thus choose any two interior intervals of positive proportional
length separated by a positive proportional gap, with the same argument
and an outer buffer of positive proportional length on each side.
Subdividing a fixed window into arbitrarily many fixed positive
proportions and repeating the averaging proves that the maximum
over these sizes of the number of exceptions to the best two values
tends to infinity there. On $[T,T^{1+\rho})$ it is even
$\omega(\log T)$ by the same subdivision in every packed window.
The proportion found by averaging can be held fixed independently
of the number of subdivisions. For each fixed subdivision the
distance bound is still at most $256U$, so the same prime count applies.

## Scope of the logarithm

For every fixed $c<1$ with $c>0$ the [cutoff construction](20261228-power-cutoffs.md)
gives an irrational of exponent two with at most two templates
at every size $m\le c\log T$ on the entire tail after $T$,
for all large $T$. Thus the leading constant one in this window
result cannot be decreased using finite irrationality exponent alone.
