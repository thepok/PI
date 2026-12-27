# Strict gaps for sums of a fixed number of shifts

**Label** — `proof sketch`, using the [two-term separation](20261227-shifted-blocks.md)
from Darling's Theorem B. Fix an integer base $b\ge2$ and an integer $q\ge1$.
Write $q=(b-1)k+r$, $0\le r<b-1$, and put $D=(b-r)b^{-k-1}$.
For every $\epsilon>0$ and all sufficiently large $N$, one can choose
$q$ pairs of candidate starts in $[N,2N)$ with the following property.
In base two only, replace one pair by a triple.
All candidates are distinct, and candidates in different slots
are at distance at least $c_{b,q}N$. For **every** sign pattern,
the sums modulo one of the $q$ signed shifts $\{b^i\pi\}$, one
choice per slot, have maximum circular gap at most
$$
                          D-b^{-\epsilon N}.
$$
Thus the same choices hit all translates of an open target of this
length (use $\epsilon/2$ for the strict inequality).
The theorem also holds uniformly for $x=(A\pi+B)/C$ in place of
$\pi$, for nonzero integers $A,C$ with $|A|+|C|\le b^{o(N)}$ and
any integer $B$. The starts may depend on $x$.

For example, eight positive decimal shifts hit **every** open arc
of width $.2$ and nine hit every open arc of width $.1$ in each
large window. This strengthens the [cylinder result](20261227-shift-choices.md)
for fixed $q$ by allowing moving endpoints, an exponentially small
improvement in width and spacing proportional to $N$. It gives no
explicit growing range of $q$. The binary exception is necessary
since $2^q$ selections cannot have maximum gap below $2^{-q}$.

## Alternation after sorting tails

Write $x_i=\{b^i x\}$. Distinct tails with indices in $[N,2N]$
have circular distance greater than $b^{-\delta N}$ for every fixed
$\delta>0$ and all large $N$. Indeed multiply the difference by $C$
and apply the cited real-phase bound with coefficients $A,-A$.
Consequently no two such starts have the same first
$\lceil\delta N\rceil$ digits.

Take any interval $I\subset[N+q,2N)$ of $\gg N$ integer indices.
Sort the tails $x_i$, $i\in I$, increasingly, labeling them by their
preceding digit. The number $R$ of adjacent label changes tends to
infinity uniformly. Indeed, each length-$t$ prefix is consecutive
in the sorted list, and within its group the number of different
labels is at most one plus its changes. If $p_t$ counts distinct
length-$t$ prefixes in $I$, left extension and shifting back one
position give $p_{t+1}\le p_t+R+1$. Thus
$|I|=p_{\lceil\delta N\rceil}\le1+(R+1)\lceil\delta N\rceil$.
Take $\delta$ arbitrarily small.

Fix $\eta=b^{-q}/(100q)$. In each $I$ we can therefore find arbitrarily
many disjoint adjacent changes in a single cell of a fixed real
partition of mesh $\eta$, sharing the same ordered pair $A_0,B_0$
of preceding **length-$q$ words**, with different final digits.
This follows by dropping changes across cell boundaries and then
using pigeonhole. Take sufficiently many disjoint proportional
intervals separated by proportional gaps, for instance $qb^{2q}$
of them. Keep $q$ intervals having the same ordered pair of words.
Each provides within its own cell an arbitrarily long increasing list
$$
                   A_0,B_0,A_0,B_0,\ldots
$$
where symbols represent the preceding words on the selected tails.

## An ideal grid

At level $j=1,\ldots,q$, use $x_{i-j}$ in place of $x_i$. The two
labels give two inverse branches, differing at a common image by
$d_j$ equal to the difference of the integer values of the last $j$
digits of $B_0,A_0$, divided by $b^j$. We take $B_0$ minus $A_0$.
This difference has order $o_j$ on the circle, with $o_0=1$.
As in the [grid argument](20261227-positive-shifts.md), fill levels
successively, spending $g_j-1$ slots at level $j$, where
$g_j=o_j/o_{j-1}=\gcd(b,o_j)\ge2$, until the budget runs out.
Write $s$ for the last occupied level, $g=g_s$, $h$ for the
number of slots there, and $m=o_{s-1}$. Thus $1\le h\le g-1$.

At each slot replace its two images by a common image inside its
cell, using a separate center per slot. The ideal sums consist up to
translation of a grid of order $m$ and its translates by
$j d_s$, $1\le j\le h$. All ideal gaps are multiples of $b^{-q}$.
Their maximum is at most $(g-h)/(gm)\le D$ by the cited product
bound (when $q<b-1$ the same bound follows by concentrating
$q-h$ units in one factor and using $(b-h)/(1+q-h)\le b-q$).
Each coset corresponds to a unique count $j$ of $B_0$ choices at the
last level. Consecutive ideal points have different such counts,
since the $h+1$ cosets interlace cyclically.

## Shrinking the largest gaps

First take positive signs. Center each slot at its actual $A_0$
image, giving an exact first choice and a second displaced by
$(x_{i'}-x_i)/b^j$ relative to the ideal $B_0$ branch. The total
error is at most $q\eta$. Hence all ideal gaps strictly below $D$
remain below $D-b^{-q}/2$ even after perturbation, and so do gaps
within clusters around one ideal point. It suffices to shorten each
ideal gap equal to $D$, allowing a different representation for each
endpoint.

Here is the freedom in the sizes of the signed errors. Take an integer
$L>100qb^q$. In each list of $L^2$ successive $A_0,B_0$ pairs, let
$u$ be the smallest within-pair separation and $v$ the least span
of $L$ consecutive pairs. Thus $u>b^{-\epsilon N}$ and $v\ge Lu$.
An ordinary slot may use error at most $u$. In the list with largest
$v$, the first and last pairs separated by $L-2$ disjoint groups
of $L$ pairs allow a last-level error of **either** sign of modulus
at least $(L-2)v/b^q$, by choosing opposite labels at opposite ends.
Use this list for the dominant slot. If a second special slot is
needed, choose among the remaining lists one with largest $u$.
Inside its minimizing span of length $v'$ it likewise allows either
sign, with modulus between $(L-2)u/b^q$ and $v'$. Thus each special
error dominates the sum of all smaller errors by more than
$2b^{-\epsilon N}$.

If $h<g-1$, a gap equal to $D$ requires all $g-h-1$ omitted residues
to be consecutive. All extremal gaps then have the same ordered
last-level counts $j\to l$. Place the dominant slot on this level.
For $l>j$ choose its error negative and include its $B_0$ choice at
the right endpoint only. For $l<j$ use positive error and include it
at the left only. This shortens every extremal gap as required.

If $h=g-1$, equality in the gap bound requires all ratios $g_j=b$.
Indeed $o_s=\prod g_j\ge b^k(1+r)$ by product concentration,
strictly greater than $1/D$ for $r>0$, and for $r=0$ equality
requires every factor to equal $b$. Assume $b\ge3$.
Successive counts change by $p$ or $p-b$ for one $1\le p<b$,
because $d_s$ generates the final quotient. Swap the labels
globally if necessary to ensure $p\le b-2$ (the size argument
works unchanged after swapping). Put both special slots on this
level, dominant positive and second negative. For a drop choose
the dominant $B_0$ at the left endpoint only. For a rise by $p$,
include the second $B_0$ at the right only and keep the dominant
choice unchanged. This is feasible because the other $b-3$ slots
can supply the remaining $p-1$ additions. More explicitly, on
a rise $j\to j+p$ add $p$ slots including the second and excluding
the dominant, then choose $j\le b-1-p$ common slots from the rest.
The signed decrease still exceeds $b^{-\epsilon N}$. For any choice
of signs a pair of options changes under negation only by translation,
so the same gaps work simultaneously.

For $b=2$ use the dominant list at the last level with a triple.
Take one $A_0$ in the middle and a $B_0$ near each end, centering at
the $A_0$ image. Both signed displacements dominate all other errors
by the same argument, using at least $\lfloor L/2\rfloor-2$ disjoint
groups on each side. Each gap has one endpoint using this $B_0$,
so shorten it in the appropriate direction. Negating the triple
preserves both directions. Its ideal difference is unchanged
**in the quotient by the preceding grid**, since $2d_s$ belongs to
that grid. The actual difference $d_s$ has order $2^q$. To realize
the same ideal endpoint after negation, absorb the grid displacement
in the preceding choices, whose errors remain dominated.

## Sharp scale

In decimal for positive signs the constant $D$ cannot be reduced by a fixed
amount from this arithmetic input alone. The random square-position
control in the [separation note](20261227-shifted-blocks.md) has that
input in decimal, while each sufficiently late tail is within $o(1)$
of zero or a single $10^{-j}$. The largest fractional part obtainable
with $q=9k+r$ such terms is $1-D$, by carrying and maximizing with
digit sum at most $q$. This leaves a gap $D-o(1)$.

The strict endpoint already fails for irrational inputs when
$q\le b-1$. Use digits $d_i=\lfloor(i+1)\alpha\rfloor-\lfloor i\alpha\rfloor$
for any irrational $0<\alpha<1$. Their average tends to $\alpha$,
so the expansion is irrational and uses only 0 and 1.
For $t=\{i\alpha\}$, summation by parts gives
$$
 x_i=(1-1/b)\sum_{j\ge1} b^{-j}\lfloor t+j\alpha\rfloor.
$$
Thus any finite list of tails has ordinary diameter strictly below
$1/b$ since the floor differences are at most one and at some $j$
zero by density. Its positive $q$-sums leave a circular gap strictly
larger than $1-q/b=D$. The tails increase strictly with $t$, and
$d_{i-1}=1$ precisely when $t<\alpha$, giving at most one label
change in sorted order. No single prescribed decimal digit of
$\pi$ is obtained.
