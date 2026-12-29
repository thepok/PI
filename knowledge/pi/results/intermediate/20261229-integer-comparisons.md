# Strict comparisons for dense sets of offsets with unequal sums

**Label — proof sketch.** Fix an integer base $b\ge2$,
$0<\rho<1/3$ and $0<\theta<1$. Use either $\pi$ or $1/\pi$,
writing $d_i$ for the fractional digits indexed from zero.
Alternatively if just three adjacent pairs recur in a stream,
use **any one** of its three pair indicators. Put
$$
          G=(\log X)^{3/2}/\sqrt{\log\log X},\qquad
          R=\lfloor X^\rho\rfloor .
$$
For all sufficiently large $X$, take any two distinct subsets
$A,B\subseteq[0,R]\cap\mathbb Z$ of equal cardinality. Write
$g=|\sum_{a\in A}a-\sum_{a\in B}a|$. If $g\le cG$ then
$$
                  \sum_{a\in A}d_{i+a},\qquad
                  \sum_{a\in B}d_{i+a}
$$
occur in both strict orders, each at $\gg G/(1+g)$ starts within
$[X^\theta,X)$ with all readings internal. Here $c>0$ is sufficiently
small depending on the fixed parameters. For any prescribed
$0\le g_0\le cG$ there are $\gg G/(1+g_0)$ disjoint intervals
on **each** of which both strict orders occur for **every** comparison
with $g\le g_0$. With $g_0$ bounded this gives order $G$ intervals.

Thus in the three-pair case, either of two such translated sets can
catch strictly more isolated letters, or strictly more occurrences
of the loop. The sets may be dense even at polynomial width.
The sparse-offset assertion of [matched moments](20261229-matched-moments.md)
allows arbitrary real probabilities but requires equal first moments
and only logarithmically many support points. Here the coefficients
are integral and a discrepancy in the sums of offsets is allowed.
No new digit or fourth adjacent pair follows.

The $G$ count uses [asymmetric jets](20261229-asymmetric-jets.md)
and [reciprocal jets](20261229-reciprocal-jets.md), conditional on
Anderson's interpolation lemma. With just the integer Subspace
Theorem one can replace $G$ throughout by a function
$G_0(X)=\omega(\log X)$ depending on the fixed parameters.

## Integral filters and monotonicity

Choose $3\rho<\sigma<1$ with $\sigma>\theta$. Use the
[common intervals](20261229-first-comparisons.md#the-common-intervals-used-in-the-proof)
of length at least $X^\sigma$, numbering $J\gg G$, or
$J=\omega(\log X)$ without jets. In each, every nonzero real filter
of degree at most $R$ has a nonzero output on the first half, with
space for all readings. For the pair indicators this uses their
affine expressions in two consecutive digits, with nonzero linear
part proportional to $1,z$ or $1+z$.

In fact take any nonzero integer polynomial $P$ of degree at most
$R$ with $P(1)=0$, $|P'(1)|\le g_0$ and
$R^2\|P\|_1=o(X^\sigma)$ uniformly over the tested family.
For the sets use $P(z)=\sum_A z^a-\sum_B z^a$, so
$\|P\|_1\le R+1$. Write
$$
 P=(1-z)Q,\qquad Q=Q(1)+(1-z)S.
$$
Partial sums of the coefficients give
$\|Q\|_1\le R\|P\|_1$ and
$\|S\|_1\le R^2\|P\|_1$, while $|Q(1)|\le g_0$.

Take a consecutive group of $k$ common intervals and its entire
span, including all intervening gaps. Suppose $P(E)d_i$ has only
one weak sign there, with $E$ the forward shift. Trim the starts
to leave room for every reading. The integers $Q(E)d_i$ are
monotone. On any subinterval of $L\ge X^\sigma/4$ admissible
starts their mean is
$$
                 Q(1)\,\overline d+O(b\|S\|_1/L)
                  = Q(1)\,\overline d+o(1)
$$
by telescoping the final difference, with $0\le\overline d\le b-1$.
Use one such subinterval in each end tile. Monotonicity puts
all values in the intervening $k-2$ tiles between those means,
in an interval of length at most $(b-1)g_0+o(1)$. But each
intervening tile contains a strict step of size at least one.
Hence $k-2\le (b-1)g_0+o(1)$. Grouping into
$\lceil(b-1)g_0\rceil+4$ tiles at a time proves the claim.

The filter formulation also permits equal-size multisets of
cardinality $O(X^\alpha)$ for $2\rho+\alpha<1$, now allowing
$\rho$ up to any fixed number below $1/2$ by choosing $\alpha$
small and $\sigma>\max(\theta,2\rho+\alpha)$.

## Nearly matched higher sums up to any sublinear power

More generally fix $k\ge1$, $0<\rho<k/(k+2)$ and
$\max(\theta,(k+2)\rho/k)<\sigma<1$. The same result for subsets
holds if additionally for $2\le j\le k$ one has
$$
      \left|\sum_{a\in A}\binom aj-\sum_{a\in B}\binom aj\right|
                     \le X^{(j-1)\sigma}.
$$
For example two dense sets of width $X^{.49}$ may have a
bounded discrepancy of sums and a discrepancy of sums of squares
of order $X^{.99}$, with a suitable choice of $\sigma$.
Each fixed $\rho<1$ is allowed with sufficiently many sums.

Indeed replace the two end means by weighted means on each end
tile with weights the convolution of $k$ uniform laws on
$[0,\lfloor X^\sigma/(4k)\rfloor)$, translated into the first
half. Use the Taylor polynomial of $Q$ at one through degree
$k-1$ and remainder $(1-z)^k S_k$. Repeated partial summation
gives $\|S_k\|_1\le R^{k+1}\|P\|_1$, and the coefficient of
$(1-z)^{j-1}$ in the Taylor polynomial has absolute value equal
to the displayed discrepancy for order $j$. Moving $t\le k$
differences onto distinct uniform factors costs
$O_k(X^{-t\sigma})$ in absolute sum. Thus each end mean is
$Q(1)$ times a digit average plus $O_{b,k}(1)$, since the
remainder costs $O_{b,k}(R^{k+2}X^{-k\sigma})=o(1)$.
Enlarge the constant number of extra tiles per group accordingly.
