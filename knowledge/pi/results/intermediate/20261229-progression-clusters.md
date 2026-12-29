# Clusters of steps giving three distinct adjacent pairs

**Label** — `proof sketch`. Use the reflected graphs in
[pair progressions](20261229-pair-progressions.md). Let $P_i=(d_i,d_{i+1})$
for the base-$b$ fractional digits of $\pi$, indexed from zero, in
any fixed base. Fix integers $1\le L<W=o(R)$ with $X=W/L\to\infty$.
For every prescribed $r\in[R,2R]$, an interval of length $W$ within
$[r-o(R),r+o(R)]$ contains $\omega(\log X)$ distinct integer steps
$m$ with
$$
              P_p,\ P_{p+m},\ P_{p+2m}\quad\text{all different},
              \qquad L\le p<W .                              \tag{1}
$$
The first positions can be chosen distinct, and likewise the last
positions. Uniformity here uses [interval rank](20261227-interval-rank.md).
With [Anderson's Theorem 4](20261227-common-multiplier.md#external-input-and-scope)
the count becomes $\gg_b G(X)$, $G(X)=(\log X)^{3/2}/\log\log X$.
In particular by taking $L=1$, $W=\lfloor\sqrt R\rfloor$ at arbitrarily
many separated centers, every fixed proportional range $[uR,vR]$
with $0<u<v$ gives $\omega(\log R)$ steps and, with Anderson,
$\omega(G(R))$.
Nothing prescribes a step or residue class.

## What one isolated reflection forces

Use the binary maps and six-bit graphs from pair progressions.
At a center start $a$ the tested earlier pair starts are $p$, the
middle starts $a+t$, $0\le t\le4$. On any run of $p$ with no
success the graph gives a walk in decreasing order of $p$.
The first vertex bit is $d_{p+1}$, the remaining nine are the
digits starting at $2a-p$, all in the binary projection.

If there is no branching strongly connected component call the
word deterministic. Otherwise its common reflection indices either
form the empty set (a blind word) or a singleton $j\in\{2,4,6,8\}$.
In the singleton case mark the integer $Z=a+j/2$. On a piece
staying in a branching component we have $d_i=d_{2Z-i}$ for $i=p+1$.
Other components give period at most 1024, allowing a singleton
piece. Each walk splits into a bounded number of such pieces.

Suppose in a large neighborhood of a mark $Z$ there are neither
deterministic words nor marks different from $Z$. Up to swapping
bits, the digits there, trimming 100 positions from each end, are
$$
           d_{Z+i}=\mathbf1_{|i|\ge h_0,\ |i|\equiv h_0\bmod3},
                           \qquad h_0=1\ \text{or}\ 2 .         \tag{2}
$$
Indeed the finite check below gives this on $|i|\le100$.
Outside the four possible marked starts all six-words are blind,
so period three continues the two wings by the pruning test in
pair progressions.

In particular at $a=Z-2$ the word is $010100$ or $100010$
respectively, both with $j=4$. On a branching piece, read the
last nine bits of each vertex and reflect them back around $Z$.
Away from a fixed number of boundary positions, the gaps of ones
in the earlier piece are **three or four** for $h_0=1$, and
**two or three** for $h_0=2$, with no four successive gaps two.
These are also checked below.

Suppose the earlier positions vary in an interval $J$ short enough
that (2) holds through distance $2|J|+100$. If no success at this
center has occurred yet, consider two consecutive exceptional gaps
(gaps different from three) on a branching piece. Take $x$ the
marker before the first and $y$ the one after the second. Write
$d=y-x$, so $d=8+3k$ or $4+3k$ respectively. For the second case
require that the gap before $x$ be three. This is possible if at
least six exceptional gaps occur in the interior, since at most
three consecutive gaps are two. Keep a margin of ten at both ends.

We obtain (1) at starts $x',Z-(y'-x'+1)/2,2Z-y'-1$. Here is the
entire check, using reflection and (2).

| Case | $x'$ | $y'$ | Three binary labels |
|---|---|---|---|
| $d$ odd, either case | $x$ | $y$ | $10,00,01$ |
| $d$ even, $h_0=1$ | $x$ | $y+1$ | $10,01,00$ |
| $d$ even, $h_0=2$ | $x-2$ | $y-1$ | $00,01,10$ |

Thus unless we have a success, this isolated center also gives
only a bounded number of bounded-period pieces on $J$. This time
the middle start may vary. Every step just used is in $Z-J+[-6,6]$
and its last position belongs to $2Z-J+[-12,12]$. The same bounds
hold for the original graph tests at $a=Z-2$.

## Finite check

Run `python workflows/experiments/pi_progression_clusters.py`
with assertions enabled. It imports the two graph functions from
the pair progression script. On every graph it forms the union of
the branching strongly connected components, checks the reflection
indices and, for the two special blocks, excludes forbidden patterns
among the last nine bits. For $010100$ these are $11,101,0000$.
For $100010$ they are $11,000,101010101$. This proves the claimed
gap restrictions since the reflected nine-bit windows overlap by
eight and the forbidden patterns are palindromes.

For a center at zero the possible reflected starts are $-1,-2,-3,-4$.
Begin at $-1$ with any blind block or a mark at zero. Extend one
bit on each side for 200 rounds, testing the newly formed six-bit
words for blindness or a mark at zero. Require at least one mark.
All four surviving words have (2) or its complement on the central
201 bits. The initial interval can be extended in this test whenever
the distance to any other mark or boundary exceeds 205.

## Fixing the centers independently of the early scale

Take a band near $r$ of width $o(R)$ much larger than the longest
period-three substring within distance $R/4$ of $r$, possible by
two-shift separation. Call a binary projection active if its middle
third has a deterministic or marked word. As in pair progressions,
the active maps span every function on the alphabet. Indeed the
inactive projections have period three on the trimmed middle third.
If a nonzero vector annihilates all active maps, each singleton
indicator at a nonzero coordinate is inactive. Adding any singleton
at a zero coordinate to it also gives an inactive map. Thus the
digit values themselves have period three there, impossible.

Fix one deterministic start per active projection if available
anywhere in the band. For every other active projection fix a mark
$Z$ in the middle third and a nearest distinct mark $Z'$ in the
band if one exists. Let $\Delta=2|Z'-Z|$, or infinity. Retain the
corresponding six-word starts. The number of all reference points
(starts and centers) is bounded in terms of $b$. Each projected
test yielding (1) is a success on the original digits.

Use full dyadic bands $[P,2P)$ in $[\sqrt{LW},W/2)$. There are
$\asymp J_0=\log X$ such bands. Take a sufficiently large integer
$h$. Set $\Lambda\ge h^3$, with $\log\Lambda=o(J_0)$. For each
finite $\Delta$ discard bands with
$$
                    P/\Lambda<\Delta\le100P .
$$
This loses $O_b(1+\log\Lambda)$ bands. By pigeonhole retain
$\gg_b J_0$ bands with the **same** set of small $\Delta$.

Split a retained band into $h$ consecutive nearly equal intervals
$J$. On each, either some successful step belongs to
$A-J+[-10,10]$ with last position in $2A-J+[-20,20]$ and first
position in $J$, for one reference point $A$, or there is a
subinterval of length $\ge c_b P/h$ obeying the recurrence
$$
          Q(E)d=0,\qquad
          Q(T)=(T^{1024!}-1)\prod_{\Delta\ \mathrm{small}}
                                         (T^\Delta-1).         \tag{3}
$$
Here $E$ is forward shift and the assertion holds wherever the
filter fits. For each large or infinite $\Delta$, use (2) on
the required radius. To ensure the band margins, enlarge the
middle band initially to width at least $1000W$, still $o(R)$.
For a small $\Delta$ use the two fixed walks and refine their
component cuts. On each resulting piece either a bounded period
holds or the two reflections give period $\Delta$, by reflecting
$i$ and $i+\Delta$ to the same position. Deterministic words
need just one walk. Refine the boundedly many cuts over all maps,
absorbing endpoint losses into $c_b$. This proves (3) by spanning.

## Counting steps

First take $h$ arbitrarily large but fixed and $\Lambda=h^3$.
The degree of $Q$ is at most $c_bP/(4h)$ for all sufficiently
large $P$, so (3) contradicts interval rank on the indicated
subinterval. This yields $\gg_b h J_0$ successful intervals.

For the quantitative version set $H=\lceil 16h/c_b\rceil$,
$\Lambda=h^3\max(1,U_H)$ in the notation of the common multiplier
estimate, and $h=\lfloor c\sqrt{J_0}/\log J_0\rfloor$.
Then $\log\Lambda=O_b(\sqrt{J_0})$. The single multiplier
$D=|Q(b)|$ is common to all retained bands and
$U_H(1+\log_b D)<P$ there for large $X$, since
$\deg Q\le1024!+2^b P/\Lambda$ and $P\ge\sqrt X$.
If (3) holds from $i$ over the stated subinterval,
$$
   \|D b^i\pi\|\le \|Q\|_1 b^{-c_bP/(2h)}\le b^{-i/H}.
$$
Indeed the first $c_bP/(2h)$ output digits before carries vanish,
and $\|Q\|_1\le 2^{1+2^b}$. Anderson excludes this outside
$O(H^2\log^2 H)$ dyadic bands. Taking $c$ small enough leaves
$\gg_b J_0$ bands and $\gg_b G(X)$ successful intervals.

Finally pigeonhole one reference $A$ over these successes. The
corresponding step intervals fit inside a single interval of length
$W$ and lie within $o(R)$ of $r$. Keep every other successful
interval in position order, making first positions, steps and last
positions separately distinct by the bounded margins. All implied
count constants in the basic proof are independent of fixed $h$,
so its conclusion is $\omega(\log X)$.

## Disjoint progressions and the size on good scales

Take $L=1$, $W=\lfloor\sqrt R\rfloor$. Apply the result to any
fixed number of separated centers inside $[R,2R]$. The three
regions occupied by the first, middle and last pairs can be made
disjoint by keeping the centers in $[1.2R,1.4R]$. The middle
regions for the different centers are disjoint, as are the last
regions. Since each cluster uses distinct first positions we can
choose one progression per cluster greedily so that even the
two-digit blocks of these progressions are all disjoint. Thus
the number of disjoint progressions tends to infinity.

With Anderson, for all large $H$ outside $O_b(H^2\log^2 H)$ dyadic
$R$ we may take the middle band of length $KR/H$ with $K$ a large
fixed constant. Discard $R<H^4$ and the neighboring exceptional
bands needed to cover the centers. Indeed the only test of that
band was exclusion of period three in its trimmed middle third.
If a length-$V$ block at $i$ there has period three, then
$\|(b^3-1)b^i\pi\|\le b^{3-V}$. Take $K$ so large that even
after trimming we have $V\ge i/H+3$. Anderson with $D=b^3-1$
excludes this outside the stated number of bands, including the
$O_b(H\log H)$ initial bands below the cutoff.
Thus there are $\gg H$ disjoint clusters, with $\gg G(R)$ steps
each. On any prescribed fraction less than one of the bands
$R=2^j$ with $J/2\le j\le J$, take
$H\asymp\sqrt J/\log J$ with sufficiently small constant.
There are $\gg H G(R)$ distinct steps and $\gg H$ progressions
with all their digit blocks disjoint, by the same greedy choice.

The [distinct-differences control](20261227-distinct-differences.md)
matches these three upper orders under the digit estimates.
Every progression using three labels needs two markers, since
the labels are $00,01,10$. At least one marker is in the middle or
last region, allowing only $O(H)$ disjoint progressions and
$O(HG(R))$ steps (a pair of markers determines only boundedly many
steps). For steps in one interval of length $W$, with first
positions below $W$, the middle and last regions each have width
$O(W)$ and hence contain at most one marker each, by spacing
$\gg R/H$. This gives the upper bound $O(G(R))$ in one cluster.

## Counting across scales

Fix $0<\delta<\gamma<\eta<\beta<1$. In the first $N$ digits use
$L=\lceil N^\delta\rceil$, $W=\lfloor N^\gamma\rfloor$ and steps in
$[N^\eta,N^\beta]$. There are $\omega((\log N)^2)$ distinct successful
steps with first position in $[L,W)$. Under Anderson there are
$\gg G(N)^2$ such steps and $\gg G(N)$ progressions with **all**
their two-digit blocks mutually disjoint. Both statements can
require one common ordered triple of labels chosen for this $N$.

Indeed take alternate full dyadic bands in the step range. In each
use centers between $1.2R$ and $1.4R$. This leaves a fixed relative
margin for the middle and last blocks even between successive chosen
bands. The basic count follows by summing the uniform cluster bound
on $\gg\log N$ bands. For the other count take
$H=\lfloor c\sqrt{\log N}/\log\log N\rfloor$ with $c$ small enough
that $\gg\log N$ bands remain after the period-three test above.
Here $W=o(R/H)$ uniformly, so the very same middle bands work
with these $L,W$. This gives $\gg H\log N\gg G(N)$ clusters,
each containing $\gg G(N)$ steps. Pigeonhole the ordered triple
inside each cluster and then across clusters. For the disjoint
selection, use one progression from each of a sufficiently small
constant fraction of the surviving clusters. Each earlier choice
excludes at most three first positions in any remaining cluster,
and the other two regions have already been separated.

These scales make the upper bounds for the sparse comparison
especially simple. Every successful progression uses at least two
markers, of which there are $O(G(N))$ in total, so there are at
most $O(G(N)^2)$ steps and $O(G(N))$ disjoint progressions there.
The estimates do not exclude an expansion with just three recurrent
adjacent pairs or give a prescribed decimal word.
