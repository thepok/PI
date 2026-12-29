# Quadratically many rectangle lags between powers, with disjoint witnesses

**Label** — proof sketch. Suppose just three adjacent pairs recur in
the digits of $\pi$ in a fixed base. Fix $0<\delta<\eta<\beta<1$.
Use digits in $I=[\lceil N^\delta\rceil,N)$ and positive lags in
$[N^\eta,N^\beta]$. There is **one choice of two left and two right
pair labels** for which all four links occur at
$\omega((\log N)^2)$ distinct lags. At $\omega(\log N)$ distinct
such lags one can take the witnessing rectangles with mutually
disjoint digit supports across rectangles. The choice may depend on $N$.

Under [Anderson's Theorem 4 as used here](20261227-common-multiplier.md#external-input-and-scope)
the two bounds are $\gg G(N)^2$ and $\gg G(N)$ respectively, where
$G(N)=(\log N)^{3/2}/\log\log N$. Both orders are sharp under the
digit estimates by the [distinct-differences control](20261227-distinct-differences.md).
In that control every rectangle has a link between two pairs other
than $00$, so two of its $O(G(N))$ markers have distance equal to
the lag or differing by one. This upgrade from
[four digit pairs](20261227-lag-distances.md) to four links between
adjacent pairs still allows a different lag each time.

## Windows and deletions

Relabel the tail $0,1$ with isolated markers 1, and its pairs
$a=00,b=01,c=10$. Choose $\eta<\gamma<\beta$. Take three disjoint
closed intervals of exponents of positive length inside
$(\eta,\gamma)$, then a fourth inside $(\beta,1)$, in increasing
order. In each range $[N^u,N^v]$ choose $B$ disjoint windows of
length $200U$ with $U$ varying. Require $U$ much larger than
the upper end of the preceding range, or than $N^\beta$ in the
fourth range, in the sense that their ratio tends to infinity.
In every window exclude periods through $10$ times that preceding
bound on every subblock of length $8U$. In the first range use
$N^\eta$ for the preceding bound.

One can take $B=\omega(\log N)$ by
[two-shift separation](20261229-lag-clusters.md#arithmetic-input-for-the-basic-count).
In each full dyadic band $[P,2P)$ take $U=\lfloor P/H\rfloor$
for $H\to\infty$ sufficiently slowly and pack $\gg H$ windows.
Indeed for any fixed $H$ a prohibited period would repeat a
block of proportional length. Under Anderson use the unmarked
bands of [common multiplier](20261227-common-multiplier.md#choosing-the-bands-and-the-multiplier)
inside each range. Use its endpoint $\lfloor N^v\rfloor$ and
parameter $X=N^{v-u}$, giving $\gg\log N$ bands with
$U=P/h$ and $h\asymp\sqrt{\log N}/\log\log N$. A period $p$
as above is smaller than both $U$ and the exponent budget $K$
there. The multiplier $b_0^p-1$ in the original base $b_0$
violates the unmarked-band bound since $8U-p>6U$.
Pack $\gg h$ windows per band, giving $B\gg G(N)$.

Ban any set of at most $\kappa B$ digit positions, for a sufficiently
small absolute $\kappa>0$. We prove that $\gg B^2$ rectangle lags
remain. Greedily banning each rectangle's at most 16 digits and
its lag then gives $\gg B$ disjoint rectangles at distinct lags.
At each stage choose a type accounting for $\gg B^2$ available
lags. Pigeonholing the nine types among the stages proves both
claims with the same type.

Discard every window touched by a ban. In the first three ranges
also discard windows containing an odd gap between successive
markers if the **total** number of such gaps inside $I$ is at
most $1000(\kappa B+1)$. Call this the few-odd-gaps case.
Then the markers in each retained window have one parity.
Use disjoint pairs beginning on that parity, as a binary sequence
on letters $a,c$ indexed in units of two digits. Choose two of
the first three ranges and $\gg B$ windows per range with a
common parity, by pigeonhole. Within one clean fourth-range
window use its own marker parity, which need not agree. For this
last choice also discard windows containing an odd gap in the
few-odd-gaps case. A link at index lag $q$ anywhere in these
compressed sequences is an actual link at lag $2q$. A period on
a long compressed subblock gives twice that period on the
corresponding original digits.

Otherwise use individual bits everywhere and any two of the
first three ranges. Below use index units for the chosen reading
and test small lags through $R=\lfloor N^\gamma\rfloor$.

## A missing crossing in the fourth range

In the middle half of the clean fourth-range window, suppose
some step $s\le R$ misses a crossing of the binary sequence.
Each residue class is monotone there, with the same direction.
There are two transitions well inside this half at separation
$\gg U$, by period exclusion on two separated subblocks of
original length $10U$. Denote their right endpoints by $x<y$.

Take every index lag $q$ in $[N^\beta/4,N^\beta/3]$ congruent
to $y-x\bmod s$. There are $\gg N^{\beta-\gamma}$ such choices.
Comparing the progressions through the two transitions, which
change at $x,y-q$ on the first coordinate, gives both loops
and the crossing opposite to the monotone direction at $s$.
The other crossing must occur too, since otherwise rotation
by $s$ on each segment of length $s+q$, using steps $+s,-q$,
would force period $\gcd(s,q)$ on this half. These comparisons
can all use a slightly shorter interior half, by choosing the
two transitions with margins of at least $10U$ original digits.
In the compressed case the four links give the result directly.

For individual bits consider a $q$ with no rectangle avoiding
bans. The aligned 11 gives $bb,cc$. At most one of $bc,cb$
occurs. If neither occurs at starts with margin ten from bans
and boundaries at both ends, interior joint states 01 and 10
have 00 on both sides, giving $ab,ac,ba,ca$. Thus $aa$ cannot
occur, and the following global observation applies.

Here and in the next section the precise global observation is
as follows. If $aa$ is absent and $bc,cb$ absent at margin ten,
joint zeros and nonzeros alternate except within distance ten
of a ban at either endpoint or of a boundary. Thus on the
first $|I|-q$ digits there are at most $50(\kappa B+1)$ odd
marker gaps, since both ends of each such gap are nonzero joint
states. The same holds on the last $|I|-q$ digits by the second
coordinate. The overlap contains markers by the fourth range.
This contradicts the many-odd-gaps case.

If $cb$ occurs and $bc$ is absent, a 10 must be preceded by
00 and a 01 followed by 00, giving $ba,ac$. Rectangles now
exclude $ca,ab$. Thus every interior 10 is followed by 01
and every 01 preceded by 10. The other orientation reverses
the matching. Consequently on any subinterval in the interior
of the clean half, the two bit sums at lag $q$ differ by at most
two. Two such exceptional lags $q<q'$ with $q'-q\ge10s$ are
impossible. On a common subinterval extending $5U$ to both
sides of $x$ the sums shifted by $q,q'$ differ by at most four,
but monotonicity at $s$ gives at least ten, from the transition
at $x$ alone. This leaves polynomially many rectangle lags.

## Two translates of the early anchors

Now both crossings occur at every small lag on the clean
fourth-range middle half. In the compressed case one loop
occurs at every such lag as well. Indeed opposite missing
loops at two steps force period their sum by taking the steps
in the order forcing each starting bit to flip twice. Choose
anchors of the other letter, one in the interior of each
selected early window, possible by constant-run exclusion.

In individual bits take one marker per early window whose next
gap is different from three, retaining $\gg B$ of one type
$2,4$ or $\ge5$. These exist by exclusion of periods one and
three in the middle half. Write $E$ for the anchors and $u$
for the bit sequence. At a lag $\ell$ between the chosen early
and later ranges, suppose $u_{p+\ell}$ varies over anchors $p$
for which both endpoints have margin 40 from bans and boundaries.
Then one of $\ell,\ell-1,\ell-2$ is rectangular avoiding bans.
In compressed units $\ell$ itself works by the preceding loops
and crossings.

For bits use the [varying-column proof](20261229-short-lag-intervals.md#a-varying-column-forces-a-nearby-rectangle)
with the following margin details. Variation gives a clean
11, and the fourth window supplies both crossings. Under failure
at all three lags the global odd-gap observation above rules
out the case without $bc,cb$ at margin ten. In the $cb$ case
use $t=\ell$. In the $bc$ case use $t=\ell-1$, where that
transition gives 11 and the previous 11 gives $cb$. Thus at
$t$ there are both witnesses with margin at least eight.
The matching argument above applies there, with $bc$ forbidden.
At $t-1$ an interior 11 would give $bc$ at $t$, and the two
witnesses at $t$ give $cb,ca,ab$ at $t-1$, excluding $aa$.
At a tested anchor $p$ the marker in the second row at $t-1$
is at displacement $d=1$ or 2. Until the next marker of the
first row there is no other marker of the second, by matching.
Thus $1\le g-d\le2$ for the next gap $g$, since equality to
zero would give 11 and a larger gap would give $aa$. For
$g\ge5$ only the first five positions need checking.
This fixes $d$ for each permitted type and therefore fixes
$u_{p+\ell}$, a contradiction.

Choose any $\Delta>0$ in $E-E$. In each selected later window
take a mismatch $t,t+\Delta$ in its middle half by period
exclusion. For each $p\in E$ test $\ell=t-p$ and
$\ell'=t+\Delta-p$. All the translated anchors are in the same
clean later window since the width of the entire early range is
$o(U)$ there. Early anchors have margin 40 by construction.
The translates $E+\ell,E+\ell'$ intersect, but contain the two
different bits at $t,t+\Delta$ respectively. One column varies.
Thus each later window yields $\gg B$ distinct rectangle lags,
since a lag determines $p$ up to at most six choices. Different
later windows give disjoint ranges by their margins. All these
lags after conversion to digit positions lie in the prescribed
range by the strict exponent margins. This completes the count.

## A sharp simultaneous increase for sparse markers

For each fixed $m\ge2$ take $\alpha>0$ sufficiently small in terms
of $m,\eta,\beta$. On every sufficiently large scale at which $I$
contains at most $N^\alpha$ markers, there are ordered sets of
marker positions $P_1<\cdots<P_m$ in $I$, each of size $B$, such
that the following holds for **every** $p_i\in P_i$. Here $B$
again has the two orders above, with possibly smaller constants.

* The positive differences are in $[N^\eta,N^\beta]$. The $B^m$
  vectors $(p_2-p_1,\ldots,p_m-p_1)$ are distinct.
* Simultaneously for $1\le k\le N^{\delta/3}$, translating the
  $m$ positions by a common integer and taking the length-$k$
  word at each gives at least $(m+1)k+1$ distinct joint words
  entirely in $I$. For $m=2$ the count $3k+1$ improves the
  [general $2k+2$ at a four-pair lag](20261229-linked-pairs.md).
* For adjacent pairs these include $a^m,b^m,c^m$ and the $2m$
  words replacing just one $a$ of $a^m$ by $b$ or $c$. Each of
  the last $2m$ has at least $B$ translates. In particular every
  difference between two of the sets gives both rectangles on
  $\{a,b\}$ and on $\{a,c\}$, with only the $bb,cc$ multiplicities
  possibly small.

To see this use $2m$ ordered ranges of exponents strictly between
$\eta$ and $\beta$, leaving gaps of more than $2\alpha$. Use
the windows above, with no bans. In each odd range take a marker
per window with a following empty interval longer than twice the
upper end of the preceding range, using $N^\eta$ for the first.
These are $P_i$. In each even range take markers $Q_i$ with the
analogous preceding empty interval. Indeed there are markers in
the first and last quarters and at most $N^\alpha$ intervening
gaps. Take the window lengths larger than the lower end of the
range divided by $O(\log N)$ as in the construction. The spacing
between distinct choices of $p_2$ exceeds the whole first range,
so the first difference recovers both $p_1,p_2$ and hence the
whole vector recovers the tuple.

Translations by $1,\ldots,B$ give the all-background tuple by
the following empty intervals. Translation by
$-j$ for $0\le j<k$ puts the **last** marker at offset $j$ in
every component. For each $q\in Q_i$ translate by $q-p_i-j$.
This puts the **first** marker at offset $j$ in component $i$.
Every earlier component is in the empty interval before $q$,
and every later one in its own empty interval after $p_l$.
This proves the counts without any restriction on short gaps
within clusters.

The order $(m+1)k+1$ is exact on a variant of the cited control.
At each new marker in a dyadic band $[P,2P)$ insist that its
differences from earlier markers miss all earlier positive
differences by more than $\sqrt P$. The additional exclusions
cost $O(\sqrt P(\log P)^{O(1)})$ per tile, still negligible.
The same tree proof applies. Differences from a common new
marker are separated by the distances of their earlier endpoints.
Thus inside $I$ all marker distances, and separations between
different positive distances, exceed $2N^{\delta/3}$ eventually.
For any tuple of markers at the above spacings a translated
joint word with two active components must therefore use the
original two markers at identical offsets. This fixes the
translation and gives at most $k$ such words. The remaining
possibilities number at most $mk+1$.
