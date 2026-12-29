# Three arbitrary cuts in one rotation

**Label** — proof sketch. Use a common left-closed, right-open convention for any partition of a circle
into at most **three** arcs. The three endpoints need have no
relation modulo the rotation. Starting at any phase, record the
arc of each successive iterate under any circle rotation.

There is an absolute integer $C$ such that in every such word of
length $CB$, for any positive integer $B$, two factors at some
distance $q\ge1$ agree for at least $q+B$ letters.

Consequently the disjoint-interval and edit conclusions of the
[two-cut note](20261229-rotation-deletions.md) hold with this larger source alphabet, including
arbitrary local decoding of $r\le N^\theta$ consecutive letters
to strings of one to $A$ digits for fixed $A$. This matters even
for binary outputs, for which a table on successive letters can
use all three families of translated cuts. Unlike the two-cut
proof, counting the total length of the disagreement arcs at a
single convergent would lose the required constant here.

## What failure of the word assertion requires

Suppose there is a sequence of counterexamples of lengths $L$
with $L/B\to\infty$. Add redundant cuts if necessary. Put
$Q=\sqrt{LB}$ and take the last continued fraction denominator
$q_n\le Q$ of the slope $\alpha$. Write
$\delta_j=|q_j\alpha-p_j|$. A terminating expansion with final
denominator at most $Q$ gives an immediate repetition.

For any convergent $q=q_j\le O(Q)$ the number of disagreements
at distance $q$ is at most $3L\delta_j+24$. This is the same
telescoping bound as in the two-cut note. For each cut the
disagreement is confined to one arc of length $\delta_j$.
The centered indicator telescopes at displacement $\pm q\alpha$
to the difference of two sums of $q$ fractional parts, each
within four of $q/2$ by comparison to the $p_j/q$ grid.
Since each disagreement ruins at most $q+B$ starts,
$$
       L-2q-B\le(q+B)(3L\delta_j+24).
$$
It follows from $\delta_n\le 1/q_{n+1}$ that $q_n\gg Q$ and
$q_{n+1}\ll Q$. Repeating, for every fixed integer $s$ the
denominators $q_{n+s}$ exist eventually and are comparable to
$Q$. Indeed, a terminal denominator $O(Q)$ is impossible, the
inequality bounds the next denominator by $(3+o(1))(q+B)$,
and bounds the preceding one from below by applying it one step
earlier. In particular $q_j\delta_j\ge1/3-o(1)$ for $j=n+s$.
The first $L/2$ phases have largest gap $o(1/Q)$. Use the
translated grid for $q_{n+k}$, whose gaps after perturbation
are at most $3/q_{n+k}$, then let the fixed $k$ increase, using
$q_{n+k}\ge F_{k+1} q_n$ for the Fibonacci numbers with $F_1=F_2=1$.

## The gaps of the partition points

For $q=q_j$ with $j=n+s$ as above form the circular multiset
$$
       \mathcal P_q=\{c-i\alpha:\ c\text{ a cut},\ 0\le i<q\},
$$
retaining each of the three colors $c$. All but $o(q)$ of its
successive gaps have length at most $(1+o(1))\delta_j$.
Indeed first include $B$ more points per color, through
$i=q+B-1$. Any gap longer than $\delta_j$ by more than the
largest phase gap just bounded allows a phase in the first
$L/2$ visits whose displacement by $q\alpha$ stays strictly
inside that gap. This gives the forbidden agreement. Removing
$3B=o(q)$ points spoils at most that many gaps.

Orient the circle in the direction of $-q\alpha$ reduced to
the short displacement, and measure lengths in units of
$\delta_j$. Set
$$
    a=a_{j+1},\qquad \rho=q_{j-1}/q_j,\qquad
    \beta=\delta_{j+1}/\delta_j .
$$
For one color its own successive gaps have lengths
$a+\beta$ and $1+a+\beta$, the latter with proportion $\rho$.
Indeed from index $i$ the step to $i-q_{j-1}\pmod q$ goes in
this direction by $\delta_{j-1}$, or by
$\delta_{j-1}+\delta_j$ if $i<q_{j-1}$. These steps make a
single cycle of total length one before rescaling by the
convergent determinant identity.

Both $\rho,\beta$ are bounded away from zero for each fixed $s$.
If $a\ge2$ then, apart from $o(q)$ exceptions, the two types of
single-color gaps require at least three and four gaps respectively
in the merged list. This requires at least $(3+\rho)q-o(q)$
gaps, impossible. Thus $a_{n+s+1}=1$ eventually for every
fixed $s$. By the forward and backward continued fractions
$$
  \rho,\beta\longrightarrow z=(\sqrt5-1)/2,\qquad
  (q\delta_j)^{-1}=a+\rho+\beta\longrightarrow\sqrt5 .
$$

## Two consecutive refinements are incompatible

Use $j=n$, $q'=q_{j+1}=q+q_{j-1}$, and the same orientation
and units for both lists. In $\mathcal P_q$ let $x_i$ run
cyclically over the $M=3q$ points in order, and $g_i$ be the gap
from $x_i$ to $x_{i+1}$. Break ties arbitrarily. In these units
$\mathcal P_{q'}$ adds precisely a point $x_i+1$ for every
point whose next **same-color** gap is long, with no addition
for a short gap. This follows from the index condition
$i_{\rm original}<q_{j-1}$ above.

We may ignore $o(M)$ indices when using the bounds
$g_i\le1+o(1)$ and refined gaps $\le z+o(1)$ in any bounded
neighborhood of $x_i$. Indeed each color has spacing bounded
below in each list and all gaps are bounded above, so any
exceptional gap affects only boundedly many such indices.
For all remaining indices,
$$
                       g_{i-1}+g_i\le1+z+o(1).                 \tag{1}
$$
In fact there is no refined point in the open interval between
$\max(x_i,x_{i-1}+1)$ and $\min(x_{i+1},x_i+1)$.
Its length, if positive, is $g_{i-1}+g_i-1+o(1)$.
Use local lifts of cyclic points throughout.

Let $d_i$ count old gaps from $x_i$ to the next point of its
own color. Thus $\sum d_i=3M$. For a short gap we need
$d_i\ge2$ and for a long one $d_i\ge3$, up to the discarded
exceptions. Call an index tight if it attains its respective
minimum. At least $(z-o(1))M$ are tight. Indeed the average
minimum is $2+\rho$ and each extra gap costs one. Hence there
are at least $(2z-1-o(1))M$ indices $i$ with $i,i+1$ both
tight.

* If $i$ is long and tight, then
  $g_i+g_{i+1}+g_{i+2}=2+z+o(1)$. Applying (1) to the last
  two gives $g_i\ge1-o(1)$.
* If $i$ is short and tight, then $g_i+g_{i+1}=1+z+o(1)$,
  so $g_i\ge z-o(1)$. There is now **no** added point from
  $x_i$. Hence between $\max(x_{i+1},x_{i-1}+1)$ and
  $\min(x_{i+2},x_{i+1}+1)$ there is no refined point.
  The upper endpoint is $x_i+1+z+o(1)$, so the lower must
  be at least $x_i+1-o(1)$. Thus $g_i\ge1-o(1)$ or
  $g_{i-1}=o(1)$.

When $i,i+1$ are tight the second index cannot have a tiny
preceding gap. Thus $g_{i+1}\ge1-o(1)$, and (1) forces
$g_i\le z+o(1)$. The first index consequently has
$g_{i-1}=o(1)$. There are at least $(2z-1-o(1))M$ such tiny
gaps. For each of these indices the sum $g_{i-1}+g_i$ is
at most $1+o(1)$. Averaging with (1) gives
$$
  \frac{2\sqrt5}{3}+o(1)=\frac{2}{M}\sum_i g_i
       \le 1+z-(2z-1)z+o(1),
$$
impossible since the two constants are $1.4907\ldots$ and
$1.4721\ldots$ respectively. This proves the word assertion.

## Passing through the decoder

In the dyadic-band argument of the two-cut note use
$B=\lceil P/h\rceil$ and the new word assertion with parameter
$4B$. Take $4CB$ consecutive complete outputs, so the matching
source length is at least $q+4B$ and $q\le4CB$.
After reading contexts of length $r\le B$ the outputs agree
for at least $q+3B$ strings at shift $q$ in the source.
In digits the shift is some $d\le 4ACB$ with agreement length
at least $d+3B$. Use the short-window estimate with
$\epsilon=1/(100AC)$ and $n=\max(2d,\lceil i/h\rceil)$
at the starting digit $i$. Then $n/2+\epsilon n/4<d+3B$
and $b^d-1\le b^{n/2}$, a contradiction as before.


As in the two-cut argument this also covers every **fixed**
finite partition whose cuts lie on at most three orbits of
one irrational rotation. Pick a representative cut from each
orbit and add a distinct cut if only one was chosen. The three
or fewer representative arcs separate phases at any fixed
positive distance by a finite set of translates, by density and
compactness. In detail the labels of two distinct phases differ
after translating by an open interval of shifts, with the two
images in arc interiors. Use a finite subcover for pairs at
distance at least the shortest arc length. Add the translates
needed to include all partition endpoints. At smaller distances
each translate can have at most one separating boundary, so
equality of all labels implies equality of the desired cell,
also at a cut by the common endpoint convention. The finite
range becomes a fixed forward context after shifting the phase.
