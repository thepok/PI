# Rectangular lags in every short interval for a three-pair word

**Label** — proof sketch. Suppose only three adjacent pairs recur in
the digits of π in a fixed base. As in [fixed rectangles](20261229-fixed-rectangles.md), write
the tail as a nonperiodic binary word with isolated 1s, called markers,
and write $a=00, b=01, c=10$. A rectangle means all four links between
two distinct left and two distinct right adjacent-pair labels at one
lag. Here it is witnessed inside a single window.

In a window of N tail digits starting at most CN, let n be the least
positive length at which all contained words are distinct, and $F=N/n$.
Uniformly $F\to\infty$ by [two-shift separation](20261227-shifted-blocks.md#separation).
For all large $N$, **every interval of $n+2$ consecutive lags inside
$[5,N/8]$ contains at least $\frac13\log_2 F-O(1)$ rectangular lags**.
Thus $\gg F\log F$ occur on any fixed positive proportional subinterval
of this range. In particular every prescribed center in the range
has $\gg\log F$ such lags within distance $n+2=o(N)$.
No fixed lag is claimed.

The finite argument needs only that the markers be isolated and F
sufficiently large. The control below matches both orders even imposing
the full repeated-coefficient estimate and the tested band estimates.

## Choosing the direction

Index the window from 0. No subword of length n+p has period p.
Use the central three quarters as the core. Call a digit crossing
missing at lag s if 10 or 01 never occurs between two core positions
at that distance. For all s up to N/8 the missing crossings have one
common direction. Otherwise at two opposing lags s,t, rotation by s
on each length s+t segment is monotone, using steps s and −t. Each
cycle is constant and sliding gives period $\gcd(s,t)$ throughout the
core, impossible. Reverse the window if necessary so that a missing
crossing forces every marker to carry forward to a marker wherever
both positions are in the core. Reversal preserves rectangles.

Suppose first that the markers are not all on one parity. Use anchors
p among the markers in [N/3,N/2] with next gap g different from 3.
There are at least c F of them. Every subinterval there of length
$2n+10$ contains a marker in its first n+1 positions, then within n+3
positions from it a gap different from 3 must begin to avoid period 3.
Keep one common type g=2, g=4 or $g\ge5$, retaining at least c' F anchors.

## A varying column forces a nearby rectangle

Write u_i for the bit. If $u_{p+s}$ varies over the retained p for
$5\le s\le N/8$, we claim that some lag among $s,s-1,s-2$ is rectangular.
The core has a joint state 11 and a 10, and also 01 by the chosen
direction. Suppose to the contrary none of the three lags works.

At s the links bb,cc occur from 11. At most one of bc,cb can occur,
else we have a rectangle. If neither occurs, each interior joint
state 01 or 10 has a joint 00 on both sides, giving ab,ac,ba,ca.
This excludes aa by the rectangle with cc. Thus joint zeros alternate
with nonzero states throughout the window of joint states. All
markers in the first N−s positions have one parity, and likewise in
the last N−s. The overlap contains a marker, a contradiction.

If cb occurs, bc does not. Then an interior 01 must be followed by
00, giving ac, and an interior 10 must be preceded by 00, giving ba.
The links ab and ca are therefore impossible, since either closes a
rectangle using cb,cc,ac or cb,bb,ba respectively. Hence every 10
is immediately followed by 01 and each 01 preceded by 10, away from
the ends. Put t=s. In the case bc occurs instead, the matching is
reversed. Put t=s−1. At t there is now a joint 11 from a 01 to 10
transition at s, and a 10 to 01 transition from a joint 11 at s.
Both are interior. Thus the same argument applies at t with cb
present. In either case we have a matching at t, with bc absent,
and interior examples of both 11 and 10 followed by 01.

At t−1 there is no interior 11, since it would give bc at t. An
aligned marker at t gives cb at t−1. A marker at x paired with
one at x+t+1 gives ca,ab at t−1, at starts $x,x+1$. Indeed the additional
bits at x+t−1 and x+2 are zero by absence of interior 11 at t−1.
Consequently aa is impossible at t−1.

For every anchor p the next aligned marker in the shifted row at
t−1 is at displacement d=1 or 2 from p. These exhaust that row's
markers locally, in order, by the matching. Thus $g-d$ is positive
(zero would give 11 at t−1) and at most two (otherwise two joint
zeros in succession give aa). This rules out $g\ge5$ and fixes d=1
for g=2 and d=2 for g=4. Hence $u_{p+s}$ is the same at every anchor,
contrary to variation. This proves the claim.

On any n consecutive columns the anchor words are distinct. At least
$\log_2(c' F)$ columns must vary. Each rectangle lag pays for at most
three columns. Taking the columns after the first two places in the
specified lag interval proves the bound.

## Single parity

Read disjoint two-digit blocks on the markers' parity, retaining
complete blocks. These use only a,c. Every length $\ell=\lceil n/2\rceil$
block word has a distinct start. The compressed length M is at least
N/2−1. For compressed lags up to N/16, opposite missing crossings
are impossible by the same rotation argument. Also opposite missing
loops at h,k would give period h+k by taking the two steps in the
order forcing each bit to change twice. Orient and relabel this
compressed word so a missing crossing propagates 1 forward and 00
occurs at every tested lag. Take the 1s in its middle third as
anchors, numbering at least c F by exclusion of constant runs.
Every varying column now has all four binary pairs. Doubling that
lag gives a rectangle on a,c. Each prescribed interval has at least
ℓ consecutive even choices after division by two, so the same
distinct-word count finishes the proof.

## A comparison matching the two orders

For large j let $N=2^j$ and $q=2^{\lfloor j/2\rfloor}$. On [N,2N) in decimal put
independent fair bits at multiples of q and zero everywhere else.
Use integer part 3 and an initial string of zero digits. This gives
diverging marker gaps, hence no fixed recurrent rectangle.

Almost surely for all sufficiently late such windows with $P=N/q$,
n is comparable to q log P. Indeed $q\lfloor(\log_2 P)/2\rfloor$ digits on
grid-aligned starts take at most $\sqrt P$ values. In the other direction
let $k=\lceil4\log_2 P\rceil$. With probability at least $1-O(P^{-2})$ no k
consecutive grid bits are all zero and no two k-bit blocks agree.
Each equality has probability $2^{-k}$ even with overlap, by periodicity.
Thus equal length kq blocks would have the same phase modulo q
from a marker and then the same start from their k bits. This proves
the estimate by summability. In particular P is comparable to F log F.
Each rectangle at lag ≥2 needs a link with a marker on both sides,
forcing the lag to be within one of a multiple of q. This gives
$O(\log F)$ per n+2 interval and $O(F\log F)$ in the window.

The [repeated-coefficient proof](20261227-distinct-differences.md),
from “Separation on a whole height range” onward, applies without
changing its lattice estimate. Use tiles of length q with the single
choice at the first digit. In the height argument with scale $m=2^k$
and cutoff $L=2^{k+\ell}$, the maximal tile length is now $O_r(\sqrt m)$.
The cylinder bounds are identical, the first free digit is fixed
in position, and the final failure probabilities are bounded by
$O(\exp(-c\sqrt m))$, summable. Thus almost surely the full estimate
(3) of [shifted blocks](20261227-shifted-blocks.md) holds for every fixed finite prime
set, including the numerator factor.

For clarity the unmarked-band comparison follows directly too.
For integers i, $2\le b\le i$ and $i^{3/4}\le u\le i/4$, put $\lambda=\log_{10} b$.
An event $\|c b^i \xi\|\le b^{-5u}$ for some $1\le c\le b^{u/10}$ puts ξ
within $b^{-i-5u}$ of a rational $p/(cb^i)$. Distinct candidates are
at least $b^{-i-u/5}$ apart. Conditional on the first $\lceil\lambda(i+u)\rceil$
digits, at most one candidate is possible. Its allowed neighborhood
meets at most two decimal cells of depth $\lfloor\lambda(i+4u)\rfloor$.
The intervening digits contain at least $c_0\lambda u/\sqrt{\lambda i}$ independent
bits, since all relevant grid spacings are $O(\sqrt{\lambda i})$.
Thus these events have probabilities $O(\exp(-c_1 i^{1/4}))$, summable
even over b,u. Rounding U down to u gives the band inequalities (1)
of [the sparse control](20261227-distinct-differences.md) for every fixed B there, since
$U\gg i\log\log i/\sqrt{\log i}$, $b\le i^{1/4}$, $c\le b^{U/20}$, and the required
lower bound is only $b^{-6U}$. The grid comparison concerns these
digit estimates, without an exponential identity for ξ.
