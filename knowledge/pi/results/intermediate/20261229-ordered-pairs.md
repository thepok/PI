# Four prescribed orders of the three recurrent pairs

**Label** — proof sketch. Suppose just three adjacent pairs recur in
the digits of $\pi$ in a fixed integer base. Relabel the eventual
digits $0,1$ so the markers $1$ are isolated, and write
$A=00$, $B=01$, $C=10$. Index the fractional digits from zero.

For every fixed $0<\theta<1$, for every sufficiently large $N$,
**each** of
$$
                       BCA,\quad CBA,\quad ABC,\quad ACB
$$
occurs on three pair starts in arithmetic progression with step
at least $N^\theta$, using only digits in $[N^\theta,N)$.
The starts and steps may differ between orders.
With the short-window estimate below one may replace $N^\theta$
in both places by
$$
          D=\left\lfloor N\exp\big(-C_0(\log N\log\log N)^{2/3}\big)
                  \right\rfloor                                 \tag{1}
$$
for a sufficiently large fixed $C_0$. These results complement
[double progressions](20261229-double-progressions.md), which has
a proportional step and two starts but leaves their order free.
The two remaining permutations cannot be forced by isolation
alone, since markers on one parity put $B$ and $C$ on opposite
parities, precluding these two labels as endpoints.

In fact in **each** such large window either four distinct pairs are
already present, or the four ordered progressions occur. To see the
relabeling locally, the walk on the graph of its digit pairs cannot
use only simple cycles and transitions between them. There would
then be a subinterval of proportional length of bounded period,
contrary to [two-shift separation](20261227-shifted-blocks.md#separation).
A strongly connected component which is not a simple cycle and
has an internal edge requires at least three edges. With exactly
three, both crossings on two digits and one loop exhaust the graph.

For the three-recurrent-pair tail, inside $[N^\theta,N)$ the count
of occurrences per prescribed order with disjoint supports and
distinct steps tends to infinity. Partition the exponent range
into any fixed number of subintervals and apply the result in
each, with the corresponding power as upper endpoint. Under (1)
this gives at least order $(\log N)^{1/3}/(\log\log N)^{2/3}$,
by taking successive disjoint windows $[D(X),X)$ backwards from
$N$. Each consumes $O((\log N\log\log N)^{2/3})$ logarithmic length
and the steps lie in the same numerical interval as the positions.
One can cycle through the four orders in these disjoint windows.
These results still allow a three-pair tail.

## Local consequences of missing one order

Use $D=\lceil N^\theta\rceil$ or (1). Suppose one order is absent.
Read in the appropriate direction, reversing the line if necessary.
Reversal swaps $B,C$ and reverses the order, so the two cases to
exclude are $BCA$ and $CBA$. Write coordinates increasing in the
chosen direction, using $-i$ for position $i$ when reversed.
All constructions stay inside the test interval.

Given two markers $x<y$ with $y-x\ge D+2$, there must be a marker
$$
                  2y-x+e,\quad
      e\in\{1,2\}\ (BCA),\qquad e\in\{-1,-2\}\ (CBA)              \tag{2}
$$
whenever the tested positions are interior. Otherwise the starts
$x-1,y,2y-x+1$ or $x,y-1,2y-x-2$ respectively give the missing order.

### An alternating stretch cannot persist

This step makes no assumption on marker gaps. For consecutive $A$
starts $U<T$ the gap $g=T-U$ is odd. From $U+1$ through $T$ the
digits alternate from zero to zero, with markers at
$U+2,U+4,\ldots,T-1$ (empty if $g=1$).

If $BCA$ is forbidden and $g\ge4D+3$, take markers
$x=T-1-4D$, $y=T-1-2D$. The starts $x-1,y,T$ give $BCA$ at
step $2D+1$, impossible.

For forbidden $CBA$ put $L=2D+10$. Whenever $g\ge L$ and $U$
has a preceding $A$ start, its gap to that predecessor is at most
three. Indeed a gap at least five gives markers $x=U-1,U-3$.
The two corresponding integers $y=(x+T+2)/2$ are consecutive and
both in $[U+2,T-1]$, so one is a marker. Then $x,y-1,T$ give
$CBA$ at step $(T-x)/2\ge D$.

Now suppose $g\ge L+8$ and let $T'$ be the next $A$ start after
$T$. Its gap $g'=T'-T$ must be below $L$, by the preceding argument
applied to $T,T'$ with predecessor $U$. Take $x=U+2,U+4$ instead.
The two integers $y=(x+T'+2)/2$ are consecutive, and both are
in $[U+2,T-1]$ since $g'+8\le g$. One is therefore a marker,
giving $CBA$ at $x,y-1,T'$ with step $(T'-x)/2\ge(g-3)/2\ge D$.
This contradiction rules out the large gap whenever $T'$ exists.

In particular between the first and penultimate $A$ starts, every
interval of $4D+18$ starts contains an $A$. We only need this
in the interior, with $A$ starts available on both sides.

### No long region with marker gaps at most eleven

Let $J$ be an interval of $L=K D$ digits between those two bounds,
with a marker in every eleven consecutive digits. We show this is
impossible for a sufficiently large absolute integer $K$.

Let $S$ consist of markers $z$ in $J$ for which $z+2$ is missing
in case $BCA$, or $z-2$ is missing in case $CBA$, requiring that
tested position to lie in $J$. Then $S$ has no three-term
progression with step $\ge D+2$. Indeed for markers $x,y,z$ in
progression, $z\in S$ gives $A$ at $z+1$ or $z-2$ respectively,
using isolation. By [Roth's theorem](https://terrytao.wordpress.com/2010/04/08/254b-notes-2-roths-theorem/)
on each residue class modulo $D+2$, we have $|S|\le10^{-5}L$
for large fixed $K$, since each class has at least $K/3-1$ terms.

Between consecutive markers at distance above two, one endpoint
belongs to $S$. There are at most eleven $A$ starts per such gap,
with at most 22 more at the ends. Hence fewer than $0.001 L$
starts in $J$ carry $A$.
Take three intervals between relative positions $0.1,0.2$,
$0.4,0.5$ and $0.7,0.8$ respectively. Each has at least $0.04L$
markers by counting pairs with at least one marker. In two of the
intervals at least $0.02 L$ markers have the same parity.

Follow a marker of that parity in the later interval along its
run of stride two to the right for $BCA$ or left for $CBA$.
Within $4D+22$ steps in position the run must end, since $A$
starts have bounded gaps as above. This gives $z\in S$ of the
chosen parity. In the earlier interval at least $0.01L$ markers
$x$ of that parity have $x+2$ also a marker, since each failure
creates an $A$ at $x+1$.
Both midpoints $(x+z)/2,(x+2+z)/2$ would have to be nonmarkers,
since the steps to $z$ are above $D+2$ for large $K$. This gives
at least $0.01L$ distinct $A$ starts, a contradiction.

## Producing a region of bounded marker gaps

For finite sets of markers $X$ entirely before $Y$, write $W_X$
for the diameter and $G_X$ for the largest gap, zero for singletons.
Whenever (2) is available for all cross pairs, make a set $Z$ of
output markers, choosing one for each distinct nominal point $2y-x$.
They obey
$$
 |W_Z-2W_Y-W_X|\le1,\qquad
 G_Z\le1+\max(G_X,2G_Y-W_X).
$$
Indeed each translate $2y-X$ occupies a span of length $W_X$ with
internal gaps at most $G_X$. Successive such spans either overlap
or have gap at most $2G_Y-W_X$. Perturbing points by the two
allowed errors preserves weak order and increases gaps by at most
one. The midpoint of the extreme markers of $Z$ differs by at most
two from twice that of $Y$ minus that of $X$.

**Small sets to use repeatedly.** There is an absolute constant
$C_1$ with the following property. In an interval of length $T$
with $T/D$ sufficiently large and a marker in every subinterval
of length $\lfloor T/C_1\rfloor$, we can find a set $X$ with
$$
                  41\le W_X\le202,\qquad G_X\le10.
$$
To start, take two markers $x_0,x_1$ near relative positions
$0.1,0.25$ in the interval, to within $0.01$. For $j=1,2,3$ set
$x_{j+1}=2x_j-x_{j-1}+e_j$ by (2). Also take $x'_4=2x_2-x_0+e'$.
All are internal and
$$
 x_4-x'_4=e_1+2e_2+e_3-e'
$$
has absolute value between two and seven. This gives a first pair.
To iterate this construction inside any such interval, use 204
disjoint equal subintervals separated by gaps of the same size
in its first quarter. Apply the previous stage in each. There
are only 203 possible diameters through 202, so take two sets
of equal diameter $W$, in position order, as $X,Y$. Then
$W_Z\in[3W-1,3W+1]$ and $G_Z\le1+\max(G_X,G_Y)$ since
$2G_Y-W_X\le G_Y$. The output lies inside the parent.
After three iterations the diameter bounds are $41,202$ and the
gap bound is ten. The subdivision depth is fixed, so all separations
exceed $D+2$ and all initial pairs can be chosen by taking $C_1$
and then the lower bound on $T/D$ sufficiently large.

Starting with one marker $Y$, choose any such $X$ behind it
with ample margins. Replace $Y$ by $Z$. At each subsequent step
choose a new such $X$ behind the current $Y$. Then as long as
we can continue,
$$
            W_Z\ge2W_Y+40,\qquad G_Z\le11 .
$$
Thus $\log_2 N+1$ available steps suffice to reach diameter at
least $K D$. We stop as soon as this happens. Up to and including
the last step all diameters are at most $2KD+203$.

## How the actual digits provide enough steps

Put $j_0=\lfloor\log_2 N\rfloor$. Use dyadic bands at indices
$$
          j_0-H\le j<j_0,\qquad P=2^j,
$$
taking $H=\lfloor(1-\theta)j_0/2\rfloor$ in the first assertion.
For (1) use $H=\lceil C_2(j_0\log j_0)^{2/3}\rceil$, with $C_2$
large and then $C_0$ sufficiently large in terms of $C_2$.
In particular the smallest $P$ divided by $D$ dominates every
fixed power of $j_0$.

Throughout these bands every fixed positive fraction of the index
scale contains markers and $A$ starts. Otherwise we would get
a constant or alternating interval of proportional length, contrary
to [two-shift separation](20261227-shifted-blocks.md#separation).
In the first assertion take $h$ arbitrarily large but fixed, calling
all bands good. For (1) use the
[short-window estimate](20261228-mask-bases.md#a-short-digit-window)
with $h=\lfloor c\sqrt H/\log H\rfloor$ for sufficiently small $c$.
In both versions at least half the bands are good in the sense that
every interval inside of length $\lceil3P/h\rceil$ contains a marker.
In the second version there are only $O(h^2\log^2 h)$ bad bands.
Indeed a marker-free interval is a constant raw digit run from a
start $i$ and of length $n\ge i/h$, so
$\|(b-1)b^i\pi\|\le(b-1)b^{-n}$ in base $b$, contradicting
that estimate. One could also use just the fixed multiplier
$b-1$ and the [Anderson cover](20261227-common-multiplier.md#external-input-and-scope)
with a constant enlargement of $h$.

Start in the second band from the entering end and move through
the range towards the second band from the other end. This leaves
whole bands for the required exterior $A$ starts. At a given step
let $u$ be the original positive index of the midpoint of the
current set, regardless of direction.

* If $1.25P\le u\le1.75P$ in a good band, place $X$ behind the
  midpoint at distances between $C_3P/h$ and $2C_3P/h$, for
  a sufficiently large absolute $C_3$ depending on $C_1$.
  The small-set construction fits entirely in this band since
  $h$ is sufficiently large.
* Else place $X$ behind it at distances between $u/100$ and
  $u/50$. Two-shift separation supplies the required markers in
  every fixed fraction of this placement interval.

All distances in either placement dominate $KD$, so the operation
has ample room. The new midpoint advances in the chosen direction
by the indicated distance up to two units. In particular no move
exceeds $0.03u$. Crossing the core of each complete good band
therefore requires $\gg h$ moves, since one cannot skip the
central portion from outside and the moves within the core have
size at most $3C_3P/h$. A complete traversal would cost
$\gg Hh$ moves. This exceeds $\log_2 N+1$ by choosing $h$ large
in terms of $\theta$ in the first version, or $C_2$ sufficiently
large in the second.

Consequently the growing set attains diameter at least $KD$ before
leaving the interior. It provides an interval of that length with a
marker every eleven positions, contradicting the dense-region
argument. This proves all four assertions about order.
