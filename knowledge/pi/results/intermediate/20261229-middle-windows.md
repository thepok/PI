# The two middle orders in four prescribed windows

**Label** — proof sketch. For the two orders still missing in [ordered pairs](20261229-ordered-pairs.md)
we prove a one-place tolerance in prescribed windows. The
[final section](#exact-orders-unless-two-different-even-marker-gaps-occur)
gives **all six exact orders** at large steps in the wider power
window if there is at most one even length among the complete
gaps between markers. This gap hypothesis is unknown for $\pi$.

Use zero-based fractional digits of $\pi$
in a fixed integer base. In $[N,2N)$ suppose the only pairs are
$A=00$, $B=01$ and $C=10$ after relabeling, as in
[ordered pairs](20261229-ordered-pairs.md). Call each $1$ a marker.
Use
$$
 h=2+\min\{l\ge2:\text{all length-}l\text{ words wholly in }[N,2N)
                         \text{ have distinct values}\}.
$$
Then $h=o(N)$ by [two-shift separation](20261227-shifted-blocks.md#separation).
The proof below works for any $h\ge4$ with the indicated distinctness
at length $h-2$. In particular every interval of $h$ digits contains
a marker and an internal $A$, since otherwise it is constant or
alternating.

Take four closed windows of radius $H$ centered at
$c_i=a+iP$, $0\le i\le3$, inside $[N,2N)$, with $P\ge2H$.
Their centers and radii can be real. Take $100h\le U\le H$.
One **fixed** $j\in\{1,2\}$ works for every integer
$$
                             |d|\le 2H-U .                       \tag{1}
$$
For each such $d$ there are at least
$$
        M=\left\lceil\frac{1+\lfloor U/(384h)\rfloor}{6}\right\rceil
$$
witnesses. A witness consists of markers $x,z$ in windows $j-1,j+1$
and an $A$ start $u$ in window $j$, with
$$
                  \Delta=x+z-2u-1\in\{d,d+1\}.                 \tag{2}
$$
The pair starts $x-1,u,z$ give $BAC$ and $x,u,z-1$ give $CAB$.
Both have right gap minus left gap equal to $\Delta$.
All their supporting digits lie in the respective windows, so every
gap differs from $P$ by at most $2H$. For fixed $d$ the digit supports
of different witnesses are disjoint, and no numerical gap of either
order in one witness is used by either order in another. The two
orders within a witness share digits.

Thus if $H\ge\epsilon N$ and $U=\eta H$ for fixed $\epsilon>0$ and
$0<\eta\le1$, the multiplicity tends to infinity uniformly. Taking
$d=0,-1$ gives either both exact progressions or both signs of a
one-place error, each sign with both orders. For instance, either
there are at least $M/2$ exact witnesses or there are at least
$M/2$ witnesses at each sign, with the disjointness within each
class. If all markers in each exterior window of the successful
triple have fixed parity, the attainable member of $\{d,d+1\}$ is
determined by those parities. Opposite parities force the exact
progressions at $d=0$.

## Reflection between the two middle windows

First fix arbitrary integers $d_1,d_2$ in (1). We give a local
argument at centers $q_0,\ldots,q_3$ satisfying
$$
                  q_{j-1}+q_{j+1}=2q_j+d_j,\qquad j=1,2,
                                                                    \tag{3}
$$
with the closed neighborhoods of radius $12h$ contained in the
corresponding windows and pairwise disjoint. We claim at least one
middle index $j$ works for $d_j$, with all supporting digits inside
these neighborhoods.

Suppose both fail. For either $j$, let $j'$ be the other middle
index and $k$ the remaining neighbor of $j$, one of $0,3$.
For any $A$ start $u$ near $q_j$ and marker $x$ near $q_k$, the
position
$$
                             2u+d_j+1-x                          \tag{4}
$$
must start an $A$ near $q_{j'}$ whenever the positions and their
one-digit margins fit. Indeed a marker there or one place later
would give (2), using symmetry of the two outer markers.

Consecutive $A$ starts have odd distance. From the second zero of
one to the first zero of the next the digits alternate, with zero
at both ends. In the two neighborhoods of radius $5h$ about the
middle centers, take the smallest gap $g$ between consecutive
$A$ starts **in the same neighborhood**. We have $g\le h$.
Indeed choose an $A$ start within $h$ of a center, then another
using the next $h$ digits beginning one place after that start.

Begin with such a minimum gap. Consider a run of $A$ starts spaced
by $g$, of span $R<2h$ and midpoint $m$ within $5h$ of $q_j$.
In window $k$ choose a marker $x$ within $h$ of
$$
                 2m+d_j+1-q_{j'}=q_k+2(m-q_j)+1.
$$
This is possible by the length-$h$ property. The marker lies within
$11h+1$ of $q_k$, leaving room for both neighboring digits. Formula
(4) sends the run to $A$ starts spaced by $2g$, with midpoint
within $h$ of $q_{j'}$ and span $2R$. All image starts are within
$3h$ of $q_{j'}$, so even testing a marker one place later leaves
ample room. Each gap $2g$ splits into consecutive odd gaps, all
at least $g$ by minimality. It must split into exactly two gaps
of $g$. This gives the next run with twice the span.

Stop on first reaching span at least $2h$. The digits between the
first and last starts repeat with period $g$, since every stretch
between successive starts has the same alternating interior. This
gives equal length-$(h-2)$ words at distinct starts, as $g\le h$.
The contradiction proves the local claim.

## Placement, multiplicity and quantifiers

Set
$$
 t_1=-(2d_1+d_2)/6,\quad t_2=-(d_1+2d_2)/6,\quad
 t_0=d_1/2,\quad t_3=d_2/2.
$$
Each has modulus at most $H-U/2$. For any real $|v|\le U/12$, take
$$
                   q_i=c_i+t_i+(3-2i)v .
$$
These satisfy (3) and leave margin at least $U/4\ge25h$ within each
window. No rounding of the centers is needed. The starts in (4)
are integers and every interval of radius $h$ contains at least
$h$ consecutive integer positions.

Use a grid of $L=1+\lfloor U/(384h)\rfloor$ values of $v$ spaced
by $64h$, beginning at $-U/12$. Keep one witness from each test.
At least $L/2$ have a common middle index $j$. Within each original
window the supporting neighborhoods for different grid values are
disjoint. The two nominal gaps $q_j-q_{j-1}$ and $q_{j+1}-q_j$
each move by $128h$ per grid step, both in the same direction.
Each actual gap is within $24h$ of its corresponding nominal gap.
Thus gaps on the same side cannot coincide across witnesses.
A left gap can clash with right gaps from at most one other grid
value, since $2\cdot48h<128h$. Likewise for a right gap. Greedily
retaining one witness and deleting its at most two conflicting
neighbors gives at least $M$.

For every pair $d_1,d_2$ one index has therefore supplied the
required family at its own offset. If neither index worked for
all offsets, choose a failing offset for each, a contradiction.

## Limits of the digit input

The following comparisons concern the local distinctness input alone.
They do not impose an arithmetic identity for the digit sequence.

* One-place error is necessary. Put markers independently with
  probability $1/2$ at even positions only. Then every $\Delta$ is
  odd, while $h=O(\log N)$ is possible. Indeed in two equal words
  every random digit of the later one must copy a preceding digit.
  Exposing digits in order bounds the probability by $2^{-k}$ for
  $k$ such random digits, even for overlapping words. A union bound
  over pairs suffices.
* A single prescribed triple need not work even for $d=0$.
  In the two exterior windows allow markers only at multiples of
  $32$. In the middle window force markers at positions $15\bmod16$,
  additionally allowing them at $7\bmod16$. Elsewhere allow
  multiples of $32$, deleting any optional site next to a forced
  one. Take independent fair bits at the optional positions.
  Again $h=O(\log N)$ is possible since the gaps between optional
  positions are bounded, for instance for disjoint proportional
  windows separated by proportional gaps. Here $\Delta=0$ is
  impossible by parity and $\Delta=1$ requires $u\equiv15\pmod{16}$.
* For $H\asymp N$ the order $H/h$ of the disjoint count cannot be
  raised in general. Let $p$ be a large odd prime, $N=3p^2$, and
  place just the $p$ markers
  $N+3pi+p+(i^2\bmod p)$ for $0\le i<p$. Consecutive gaps are
  distinct modulo $p$ since they are $2i+1\bmod p$. Every interval
  of $9p$ digits contains two consecutive markers, so two equal
  words of that length would repeat the same gap at different
  starts. Thus $h=O(p)$ while only $p$ markers are available.

### Why the coefficient two in (1) is sharp

For each fixed $0<\eta<1$ there are examples with $h=o(N)$ where
neither triple works at an odd $d=(2+\eta)H+O(1)$. Take $N$ divisible
by $24$, $H=N/24$, $P=4H$, $a=N+2H$ and $d$ the least odd integer
at least $(2+\eta)H$. All markers will be even. In relative
coordinates about their own centers, if the middle start has
offset $t$, each of the two marker offsets in (2) must be at least
$$
                2t+d+1-H\ge t+\eta H+1.                         \tag{5}
$$
Thus the needed markers lie strictly farther right in relative
coordinates. This allows the following construction.

Process the two exterior windows first. Divide the middle windows
from right to left into slabs of $\lfloor\eta H/3\rfloor$
consecutive positions, shortening the last if needed. Process both slabs
at a level before passing to the next. Treat the remaining intervals
outside the windows as separate pieces. There are at most
$T=\lceil40/\eta\rceil$ pieces in total for large $N$.
At an even position $w$ in a middle slab force a marker if either
$u=w$ or $u=w-1$ in that middle window would give (2) with the
already placed outer markers of its triple. By (5) all relevant
endpoint choices are already known. Every feasible $u$ satisfies
$t\le(2H-d-1)/2<0$, so the even position among $u,u+1$ is in that
window. These rules exclude (2) for both triples.

To preserve distinctness put $W=\lceil N^{1-1/(2T+2)}\rceil$ and
$m=\lceil N/W\rceil$. In each piece, after forcing, partition from
the left into blocks of length $W$ and a possible remainder. In
each full block use a fresh fair bit at the first unforced even
position. Leave every other unassigned digit zero. Each exterior
window has at most $m$ markers. If $V$ markers have been placed,
a new slab needs at most $2mV$ forced markers by pairing an exterior
marker with a previously placed one. Over all pieces the number of
markers is therefore $O_T(m^T)=o(W)$, leaving ample room in each
block. Isolation holds by parity.

For two starts at distance greater than zero, split the comparison
of their length-$\lceil 16TW\log_2 N\rceil$ words at every piece
boundary of either word. Some aligned comparison interval has
length at least $8W\log_2 N$ and lies in one piece on each side.
If these pieces differ, condition on everything before processing
the later piece. Its forced and optional sites are determined and
at least $8\log_2 N-2$ fresh bits must match known digits. Within
one piece expose its fresh bits in increasing position order and
use the same bound on the later substring. The union bound over
all pairs gives distinctness at this length, which is $o(N)$.
Thus even with that distinctness, the simultaneous range cannot
be enlarged to $(2+\eta)H$. More precisely, given a proposed
increase by $\eta$, use $\eta/2$ throughout the construction so that
rounding up to the next odd integer still stays in the proposed range.

## Exact orders unless two different even marker gaps occur

Use either threshold $D$ of
[ordered pairs](20261229-ordered-pairs.md) and the same arithmetic inputs, increasing
the absolute constant in its stronger threshold as needed.
In every sufficiently large $[D,N)$ with only three pair labels,
either **all six orders occur exactly at steps at least $D$**,
or there are at least **two distinct even lengths** among gaps
between consecutive markers. In the first alternative $BAC,CAB$
can be required to have common outer markers and a common middle
start. In particular with at most two gap lengths and markers of
opposite parities, the exact conclusion holds. No a priori bound
on the lengths or the number of odd lengths is used.

Only the middle orders need proof. Suppose no common witness, and
at most one even gap length $l$ occurs. For two markers $p<q$
with one digit of margin and odd $q-p\ge2D+1$, the pair at
$(p+q-1)/2$ cannot be $A$ since the steps would be $(q-p\pm1)/2$.

### Reflection of gaps

For an odd marker gap $r$ starting at $x$ and any gap $s\ge3$
starting at $y$, put $w=2y-x$. Reflecting $x,x+r$ about each
vacant pair starting at $y+1,\ldots,y+s-2$ shows that the
following offsets from $w$ are vacant.
$$
       3,5,\ldots,2s-3,\qquad 3-r,5-r,\ldots,2s-3-r .           \tag{6}
$$
This works in either direction if the endpoints and images have
one digit of margin and all reflected distances are at least
$2D+1$. In particular if $2s-r-2\ge2$, offsets $2$ through
$2s-r-2$ are vacant. The surrounding gap at offsets $k,k+t$
then satisfies
$$
          k\le1,\qquad k+t\ge2s-r-1,\qquad t\ge2s-r-2.        \tag{7}
$$
We work in the interior with markers available on both sides.

We will use the acceleration in ordered pairs. Suppose starts of
odd gaps reflect in pairs to another such start at $2y-x+e$ with
$e$ odd and $|e|\le E$. Take two such starts $x_0,x_1$ near
relative positions $0.20,0.31$ (within $0.005$) in a working
interval, with $E$ negligible compared to its length. Generate
$x_{j+1}=2x_j-x_{j-1}+e_j$ for $j=1,2,3$ and
$x'_4=2x_2-x_0+e'$. All pairs have proportional separation and
the points stay well inside. Then
$$
      x_4-x'_4=e_1+2e_2+e_3-e'
$$
is odd, nonzero and of absolute value at most $5E$.

### Localizing to bounded lengths

We give details of the band budget, since a gap chosen by size
need not be typical of its band. Use the $H$ dyadic bands $[P,2P)$,
the parameter $h$ and the good cores $[1.25P,1.75P]$ of ordered
pairs. Here $h$ denotes that note's parameter. In the power version
$H\asymp_\theta\log N$ and $h$ can be arbitrarily large but fixed.
In the stronger version
$$
 H=\lceil C_2(j_0\log j_0)^{2/3}\rceil,\quad
 j_0=\lfloor\log_2N\rfloor,\quad
 h=\lfloor c\sqrt H/\log H\rfloor .
$$
Given any fixed constants $\delta>0$ and $B>0$, make at most
$\delta H$ bands bad, and $Hh>B\log N$, by choosing $h$ in the
first version, or $c$ small then $C_2$ large in the second.
Choose the threshold constant last so $\min P/D$ dominates every
fixed power of $\log N$.

Every interval of fixed positive relative length at these scales
contains an odd gap. Indeed every tenth contains a marker, and
the first tenth contains at least two by two-shift separation.
If all intervening gaps are even, they all have length $l$, at most
a tenth of the interval. From first to last marker the word has
period $l$, contradicting the same separation, which permits varying
offsets. In a good band the same conclusions hold for every interval
of length $\lceil1000P/h\rceil$. In the stronger version the
[short-window estimate](20261228-mask-bases.md#a-short-digit-window)
excludes a constant run of length $\lceil3P/h\rceil$ using
the multiplier $b-1$ in base $b$. Thus the first-to-last marker
stretch has length $n\ge 800P/h$ and $l<n/4$ in the periodic case.
Then $b^l-1\le b^{n/2}$ and
$\|(b^l-1)b^i\pi\|\le(b^l-1)b^{-n}\le b^{-3n/4}$, contradicting
the estimate at its start
$i$. The loss is $O(h^2\log^2 h)$ bands.

Set $M=10000$. We claim every gap starting in the middle third of
the band range has length below $M$. Suppose there is one of
length $G\ge M$ starting at $v$. At any current start $v$ in a
good core put $T=C P/h$ for a sufficiently large absolute $C$
and otherwise put $T=v/1000$. Choose $h$ sufficiently large that
$10T\le v/50$ in both cases. In $[v-10T,v+10T]$ the local marker
gaps are smaller than $10^{-4}T$, and every interval of length
$10^{-3}T$ contains an odd gap, by the preceding estimates. For
example take $C=10^9$ and then $h>1000C$. Rounding is harmless.
Also $T/D$ tends uniformly to infinity.

There must be a new gap larger than $1.001G$ starting in this
neighborhood. Otherwise take $s=G,y=v$ in (6) and any odd gap
$r$ starting in $[v+T,v+2T]$. Its reflection is well inside the
neighborhood. By (7) and $t\le1.001G$ we have
$r\ge0.999G-2\ge0.998G$. Now use any two such odd gaps $r,s$
in this working interval as required by the acceleration.
The surrounding gap satisfies
$$
       -0.007G\le k\le1,\qquad
       0.994G\le k+t\le1.002G .
$$
The second list in (6) rules out even $k$, and the first rules
out odd $k+t$. Thus the output is an odd gap start, with odd
error of magnitude at most $0.01G$. The acceleration gives
two such starts in the working interval at distance at most
$0.05G$, impossible by the lower bound on $r$ there.

Iterate this strictly increasing choice of gap. It must take fewer
than $1100\log N$ moves since the lengths are at most $N$. But to
leave the interior (say the middle four fifths of the bands)
from the middle third requires crossing order $H$ complete good
cores if $\delta$ is small enough. Each requires order $h$ moves
even without monotonicity of the starts. Indeed a move is at most
$0.02v$, and inside the core at most $10CP/h$, so passage through
$[1.35P,1.65P]$ costs at least a constant times $h$. Choose $B$
large enough. This proves the claimed bound.

### Keeping the odd lengths close

Partition the middle third into $M+2$ successive chunks of nearly
equal numbers of bands in increasing order. In some chunk after
the first, the minimum odd gap seen so far does not decrease.
Fix a start $x$ of that minimum $g$ earlier, within the middle
third. In the middle half of the new chunk every gap has length
at most $g+2$. Otherwise reflect that gap $s\ge g+3$ using $x$.
By (7) the output length is at least $s+1$. Repeat with the same
$x$ at most $M$ times. The starts move from $y$ to $2y-x+O(M)$
with $x=o(y)$, so all remain inside the chunk, since the unused
upper quarter has an unbounded number of bands. This contradicts
the bound $M$. Thus in this region all odd gaps have length
$g$ or $g+2$.

There cannot be a positive proportional count of odd gaps in
any interior interval of scale $P$ here. Otherwise pass to one
common odd length and use [Roth's theorem](https://terrytao.wordpress.com/2010/04/08/254b-notes-2-roths-theorem/) on starts in residue
classes modulo $D+2$, whose lengths tend uniformly to infinity.
A progression of starts $p,q,r$ with common gap length $t$
gives outer markers $p,r+t$ with the vacant pair starting at
$q+(t-1)/2$. The same contradiction works in any interval of
length $K D$ with a fixed positive density of odd starts by
taking $K$ sufficiently large in terms of that density and $M$.

It follows that the even length must be two. Indeed in an
interior $[P,1.1P]$ chosen with its doubled image and $5M$ margins still inside the region, a positive proportional count of gaps must
be even by the bound $M$. If $l\ge4$, use each such start as
$y$ with the fixed earlier odd gap at $x$. The two lists in (6)
each contain $l-2\ge l/2$ entries, covering both parities modulo
$l$. Within $5M$ of $2y-x$ there must be an odd gap start, since
otherwise the local markers form a full residue class of period
$l$ through the lists. This gives a positive proportional count
of odd starts near $2P$ by bounded multiplicity, again impossible.

### Producing many odd starts

Write $V$ for the odd gap starts. We show that for $x,y\in V$
with the margins in (6), well inside the new region, there is
a start in $V$ at $w+k$, with $k$ odd and $-5\le k\le1$.
If $r=3$ we may require $k\ge-3$.

For $g\ge7$, apply (7) with $t\le g+2$ to get
$k\ge2s-r-1-(g+2)\ge-5$ and
$g-3\le k+t\le g+3$. The lists in (6) force $k$ odd and
$k+t$ even. For $g=3,5$, the even offsets from $3-r$ through
zero are vacant, except possibly if $r=5,s=3$. The odd offset
three is always vacant. If any odd offset from $4-r$ through one
is a marker, the last such marker starts an odd gap, since the
only even gap is two. In the remaining nonexceptional cases
offsets $3-r$ through one are vacant. Their surrounding gap
starts at $k\le2-r$ and ends at
$j\ge2$. Then $k\ge2-(g+2)=-g$ and $j\le g+4-r\le4$.
Since three is vacant, $j$ is even. The gap length is at least
$r$, so it is odd and $k$ is odd. In the exceptional case
$r=5,s=3$, offsets $-2,3$ are vacant. If neither $-1$ nor one
is a marker, the first marker between them is at zero or two
since the maximum gap is five. Its preceding gap cannot have
length two and therefore starts at an odd offset at least $-5$.
This proves the assertion.

Use the growing-set construction of ordered pairs on the middle
part of this region. The available bands still number a fixed
positive fraction of $H$, so choose $\delta$ sufficiently small
in terms of $M$ and $B$ sufficiently large. Every required
interval for the initial choices contains a $V$ position by the
band properties above, enlarging the fixed placement constants
to allow $1000P/h$ in place of $3P/h$. All cross distances
dominate $D+2M$, with room for the reflections.

Here are the changes to the growth calculation. Acceleration with
$E=5$ supplies an initial pair at odd distance between three and
25. For sets $X,Y$ of odd starts, diameters $W$ and maximum gaps
$F$, their output satisfies
$$
       2W_Y+W_X-6\le W_Z\le2W_Y+W_X+6,\qquad
       F_Z\le6+\max(F_X,2F_Y-W_X).
$$
Indeed after translating all nominal points by $-2$ the errors
are at most three in absolute value. The ordered list moves
entrywise by at most three even if points exchange order.
For equal widths three the rightmost nominal point uses $\min X$,
which starts a gap of length three. The error there is at least
$-3$, while the leftmost nominal point has error at most one.
Thus the output diameter is at least five. Five equal-diameter
pairing rounds with 7000 subintervals per round therefore give
successive lower diameter bounds $5,9,21,57,165$ and upper bounds
$81,249,753,2265,6801$. The last maximum gap is at most 55.
Growing a singleton $Y$ with these sets as fresh $X$ gives
$W_Z\ge2W_Y+159$ and $F_Z\le61$. The midpoint drift error is at
most five. Thus the same traversal works, as every placement
dominates any fixed multiple of $D$ and $Hh$ can exceed any fixed
multiple of $\log N$. This produces a length-$KD$ interval with
a $V$ position in every 61 digits, the Roth contradiction above.

This proves the exact assertion. The gap condition is sharp as
a combinatorial test on the number of even lengths. Concatenate
$1000$ and $10$ with both tiles recurring. The only marker gaps
are four and two, and opposite marker parities never occur.
