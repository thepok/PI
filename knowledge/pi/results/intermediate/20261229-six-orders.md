# All six strict orders on exact progressions of three-digit blocks

**Label** — proof sketch. Use the same input and either threshold $D$
of [ordered pairs](20261229-ordered-pairs.md), increasing the constant
in its stronger threshold as needed. In a fixed base $b$, let $V_i$
be the integer represented by the three fractional digits of $\pi$
starting at $i$, indexed from zero.

In every sufficiently large window $[D,N)$ either four adjacent
pairs occur, or **all six strict orders** of
$$
                        V_i,V_{i+m},V_{i+2m}
$$
occur with $m\ge D$, using only digits inside the window. Thus under
just three recurrent pairs the six actual signed tests hold on every
such window. The same orders hold for the real tails
$\{b^{i+jm}\pi\}$, $0\le j\le2$, with mutual distances at least
$(1-b^{-1}-b^{-2})b^{-3}$, in particular $0.00089$ in decimal.
Indeed, keep two further digits inside the window. After the first
difference of magnitude $g\ge1$ at place $k\le3$, the next two
digits can offset at most $g/b$ in units of $b^{-k}$ since one
cannot use the isolated digit twice. All further digits cost at
most $b^{-2}$ in those units. Each order admits arbitrarily many
disjoint witnesses with distinct steps in the power window, by
subdivision as in ordered pairs.

Use the relabeling with isolated markers $1$ in a background of $0$.
This preserves or reverses all strict orders together. Write
$A=00$, $B=01$, $C=10$. Ordered pairs supplies four orders already,
using a slightly smaller interior window for reading the extra digits.
For example take upper endpoint $N-4$ and use a slightly larger
exponent for the interior power threshold, or a smaller constant
in its exponential cutoff. This keeps the step at least $D$.
For each remaining order the three readings can be required to be
$$
   (010,00*,10*)\ \text{or}\ (001,000,10*),
   \qquad\text{respectively their reversals}.                     \tag{1}
$$
The two cases allow different steps and supports. Width three is
sharp for this separation input. With markers on even positions alone
the first and last labels of a two-digit $BAC$ or $CAB$ would have
opposite parities of start, impossible. Independent fair bits on even
positions give distinct windows already at logarithmic length as in
[middle windows](20261229-middle-windows.md).

## Reflecting a vacant interval

Suppose one orientation of (1) is missing. An anchor $p$ is a marker
preceded by $00$. Use anchors to the left for the displayed orientation
and to the right for the reversed orientation. Suppose digits
$y+1,\ldots,y+s-1$ are vacant, $s\ge4$. For an anchor far enough on
the specified side, all positions
$$
                       q=2y-p+j,\qquad 3\le j\le2s-3             \tag{2}
$$
are vacant. Here and below keep at least three digits of margin on
all tests and require $|q-p|\ge 2D+2$. Indeed for odd $j$, a marker at
$q$ gives the readings at $p-1,(p-1+q)/2,q$ in the first case of
(1), since the middle pair lies in the vacant interval. For even $j$
use $p-2,(p-2+q)/2,q$ in the second case. Read these starts in
increasing order in both cases. Thus we get a new vacant interval
with parameters
$$
                       y'=2y-p+2,\qquad s'=2s-4 .                \tag{3}
$$

### No gap of five or more

Use the $H$ dyadic bands $[P,2P)$ and parameter $h$ of ordered pairs.
Every interval of fixed positive relative length here contains an
anchor. In fact every third of it has both a marker and an $A$ by
two-shift separation, since otherwise it is constant or alternating.
Take the first marker after an $A$ in the first third. In all but
$O(h^2\log^2 h)$ bands every interval of length $\lceil 20P/h\rceil$
has an anchor. To see this, exclude constant and alternating stretches
of length $\lceil 4P/h\rceil$ by the
[short-window estimate](20261228-mask-bases.md#a-short-digit-window)
with multipliers $b-1,b^2-1$, and use the same thirds. For the power
threshold take $h$ arbitrarily large but fixed and use all bands.
As in ordered pairs one can make the bad proportion sufficiently
small and $Hh/\log N$ larger than any specified constant.

If four consecutive vacant digits begin at $y+1$ in the central third
of the ordered list of bands, start (3) at $s=5$. While $y$ stays in the middle four
fifths of this list, set $T=100P/h$ when $1.25P\le y\le1.75P$ in a good band,
and $T=y/1000$ otherwise. Choose $p$ at distance between $T$ and
$2T$ on the required side. Every vacant interval at this start has
length less than $T/10$ by the same separation estimates. Take
$h$ sufficiently large. All tests are interior, since $T\le y/1000$,
$T/D\to\infty$ uniformly, and the band margins are ample.
The motion of $y$ is monotone, of size at most $3T$. Thus exiting
requires $\gg Hh$ steps. Indeed one must cross a positive proportion
of complete good cores, and the central $[1.35P,1.65P]$ cannot be
skipped by a move from outside the core. But $s-4$ doubles at
every step, impossible for more than $\log_2N+1$ steps. Hence there
are no four consecutive vacant digits in the middle third.

### No gap of four

Use the middle fifth of the bands, so the preceding conclusion
applies with ample margins. If $z$ ends a gap of four, (3) with
$y=z-4$ gives three consecutive vacant digits. Both flanking
positions must be markers. The new gap of four therefore ends at
$$
                            F(p,z)=2z-p-2.                       \tag{4}
$$
Its endpoint is itself an anchor.

Start with $x_1=z$, take an anchor $x_0$ on the specified side
with $z/100\le|z-x_0|\le z/50$, and put $r=z-x_0$ of either sign.
Write $(j,u)$ for $x_0+jr+u$. The initial points are $(0,0),(1,0)$.
The following are successive outputs of (4), with the two inputs
indicated by their indices.
$$
\begin{array}{c|c}
 \text{inputs}&\text{output}\\ \hline
 0,1 &(2,-2)\\
 1,2 &(3,-6)\\
 0,2 &(4,-6)\\
 3,4 &(5,-8)\\
 0,3 &(6,-14)\\
 4,5 &(6,-12)
\end{array}
$$
All separations used dominate $D$ and all tests lie within the
middle third. Two endpoints of gaps of four cannot differ by two.
This rules out a gap of four in the middle fifth.

The only remaining interior marker gaps are two and three. Apply
the [one-even-length result](20261229-middle-windows.md#exact-orders-unless-two-different-even-marker-gaps-occur)
inside this region. It gives exact $BAC$ and $CAB$ at steps at least
$D$, the first case of (1) in both orientations. This contradicts
our assumption.

For clarity, the last application can take a dyadic upper endpoint
$X$ near the center of the band range. In the power case choose a
fixed exponent sufficiently close to one that $[X^{\theta'},X)$
lies in the middle fifth. In the stronger version use the threshold
of middle windows at $X$. Its logarithmic width is at most a fixed
constant times $(\log N\log\log N)^{2/3}$, so choose the constant in
$H$ sufficiently large first and that in $D$ last. This leaves room
for all extra digits as well.
