# Separated steps and disjoint witnesses for two prescribed orders

**Label** — proof sketch. Suppose the fractional digits of $\pi$
in a fixed base have just three recurrent pairs. Use the notation
of [ordered pairs](20261229-ordered-pairs.md), with isolated markers
and $A=00,B=01,C=10$. Fix $0<\theta<1$. On $[N^\theta,N)$
**each of $BCA$ and $CBA$ occurs at $\omega((\log N)^2)$
distinct steps at least $N^\theta$, pairwise separated by
at least $N^\theta$ within each order**. With the
[short-window input](20261228-mask-bases.md#a-short-digit-window)
the count for each is
$$
         \gg G(N)^2,\qquad G(N)=(\log N)^{3/2}/\log\log N .
$$
Moreover one can select $\omega(\log N)$ witnesses of each order,
or $\gg G(N)$ with the extra input, with **all** pair starts
across the selection separated by at least $N^\theta$ and
all steps likewise separated.
It suffices to find three-term progressions of pair starts, with
all six digits in the window. There is no sparsity hypothesis.
The same proof works with only three pair labels observed on
the window, using the local reduction in ordered pairs.

Both bounds involving $G$ are sharp under the digit estimates
used here. In that comparison the *opposite* orders $ABC,ACB$ can have only
$O((\log N)^2/(\log\log N)^2)$ distinct steps each, even with no
lower step restriction. One can also prevent the two forward
orders from ever using the same step. A separate comparison
below prevents both forward orders at any proportional step in
infinitely many dyadic windows and both opposite orders in the
others. These limitations concern the arithmetic inputs, leaving
open stronger conclusions for $\pi$.

## Allowing exceptional positions and steps

Fix $\theta<\theta'<1$, write $D=\lceil N^{\theta'}\rceil$
and fix one of the forward orders. Put $\sigma=1$ for $BCA$
and $-1$ for $CBA$.
Write $B_N=\omega(\log N)$ for the number of well separated
markers supplied in each prescribed region below, or take
$B_N\asymp G(N)$ with the extra input. We can keep
$B_N=O((\log N)^2)$. Let $E,F$ be unions respectively of
$m=o(B_N)$ and $f=o(B_N^2)$ integer intervals of radius
$\lceil N^\theta\rceil$. Thus $|E|+|F|=o(D)$.
Suppose along a sequence that every witness with step at least
$D$ has a pair start in $E$ or step in $F$. This suffices for
both claims by contradiction. For the first take $E$ empty and
cover the steps from a maximal separated selection. For the
second choose witnesses greedily alternating the two orders,
excluding the neighborhoods of all starts and steps used so far.
A stop after $o(B_N)$ rounds would give the supposed covering.

For any two markers $x<y$ well inside the window with
$y-x\ge D+2$, the implication
$$
     y-x+\sigma\notin F\quad\Longrightarrow\quad
     2y-x+e\ \text{is a marker for some } e\in\{\sigma,2\sigma\}
                                                               \tag{1}
$$
holds whenever the tested positions are inside the window and
the three pair starts avoid $E$. The starts are $x-1,y,2y-x+1$
or $x,y-1,2y-x-2$, respectively.

## A dense region would propagate to the right

Take fixed $\theta'<\lambda_6<1$. There is no interval of
$KD$ digits below $N^{\lambda_6}$ in the test window with
a marker in every eleven consecutive digits, where $K$ is
a sufficiently large fixed integer.

Suppose such an interval starts at $u$. Let $S$ consist of its
markers $z$ at distance more than four from $E$ and the endpoints,
with $z+2\sigma$ missing. Apply the Roth argument of ordered
pairs on residues modulo some $q\in[D+2,2D+2]$ with
$aq+\sigma\notin F$ for $1\le a\le K$. At most $K|F|$
moduli are lost. A progression in $S$ with step $aq$ would
give the order, as its final marker $z$ gives $A$ at $z+1$
or $z-2$ respectively. Hence $|S|\le10^{-5}KD$. Each gap
above two contributes an endpoint to $S$ apart from $o(D)$
exceptions, so fewer than $0.001KD$ starts in this interval
carry $A$.

Suppose $[u,u+L)$ has fewer than $0.002L$ starts carrying $A$,
initially $L=KD$. Extend it by $\lfloor L/10\rfloor$ starts to
the right. Among markers $x$ at relative positions $0.1$ to $0.3$
choose a parity shared by at least $0.04L$ of them. This is
possible by counting disjoint pairs, and all but $0.002L$ of
these markers have $x+2$ also a marker, since a failure puts
$A$ at $x+1$.

Put $\tau=1$ for $BCA$ and $-2$ for $CBA$. No start $t$ in
the extension outside $E$ with the parity of $x+\tau$ can
carry $A$. Otherwise, for each such $x,x+2$ the two candidate
middle markers are
$$
              y=(x+t-\tau)/2,\qquad y+1.
$$
They are interior to the old interval and at least one is a
marker except for at most $0.002L$ choices, since $y$ runs
injectively and two zeros give $A$. The two tests use steps
$y-x+\sigma$ and $y-x+\sigma-1$, both above $D$. Discarding
both tests whenever either uses an exceptional start or step
loses only $O(|E|+|F|)=o(L)$ more choices by injectivity.
This would give an unexcluded witness.

Successive $A$ starts always have odd gap. Each component of
the extension outside $E$ thus has at most one $A$ start.
Repeat the extension until covering $[u,N/2)$, taking
$O(\log N)$ steps. Across all extensions the number of such
components is $O(m+\log N)$, and the total additional $A$
count is at most $|E|+O(m+\log N)=o(D)$. This justifies the
inductive density bound. But a prescribed fixed power range
strictly between $N^{\lambda_6}$ and $N$ contains $B_N$ starts carrying
$A$ separated by much more than $D$, by the packing below.
Only $m$ can be in $E$, a contradiction.

## Building many choices in every placement interval

Take fixed exponents
$$
 \theta'<\lambda_0<\lambda_1<\lambda_2<\lambda_3<\lambda_4<\lambda_5<
 \lambda_6<1,\qquad
 \lambda_6-\lambda_4<\min(\lambda_0,1-\lambda_5).
$$
Use an initial marker set $X$ of size $B_N$ between $N^{\lambda_2}$
and $N^{\lambda_3}$ with gaps much larger than $N^{\lambda_1}$.
For each of a fixed finite collection of open intervals $J$
inside $[1,2]$, take a marker set $Y$ of size $B_N$ between
$N^{\lambda_4}$ and $N^{\lambda_5}$ with gaps much larger
than $N^{\lambda_3}$ and with $y/2^j$ in the middle half of
$J$ in the dyadic band of $y$. Keep all chosen markers at
distance more than four from $E$.

These are the elementary window packings of
[rectangle count](20261229-rectangle-count.md). Indeed on each
fixed power range use the full dyadic bands it contains.
Two-shift separation gives both a marker and an $A$ start
on every interval of length $P/h$ in $[P,2P)$ for $h\to\infty$
sufficiently slowly. Their absence means a constant or
alternating interval, respectively.
With the short-window input take $h$ a small constant times
$\sqrt{\log N}/\log\log N$, losing at most half the bands and
using length $\lceil3P/h\rceil$. Indeed a constant or alternating
block of $n$ digits at $i$ gives
$\|(b^2-1)b^i\pi\|\le (b^2-1)b^{-n}$ in base $b$.
Packing separated intervals inside each prescribed relative
subinterval gives $\gg h\log N$ choices, allowing for the
loss of at most $m$ to the neighborhoods of $E$. Use a common
sufficiently small constant times $h\log N$ for $B_N$.

For one $J$ at a time use (1) on $X\times Y$. The steps are
separated by much more than $D$, so at most $f$ are lost
to $F$. Also discard any test with nominal point $2y-x$
within ten of $E$, costing at most $m$ by the same separation.
This gives $(1-o(1))B_N^2$ root markers
$z=2y-x+e$ with pairwise spacing much larger than $N^{\lambda_1}$.
Choose two fixed earlier markers $a<b$ at distance more than
four from $E$ in disjoint fixed power ranges strictly between
$N^{\lambda_0}$ and $N^{\lambda_1}$, so $b-a>N^{\lambda_0}$.
From each root branch by repeatedly applying (1) with first
marker $a$ or $b$ and second marker the current vertex. Delete
the branch if the step lies in $F$ or its nominal point is
within ten of $E$. Run to depth
$$
         T=\lceil(\lambda_6-\lambda_4)\log_2 N\rceil+2.
$$
The descendants of $z$ at level $l$ have form
$$
       2^l z-(2^l-1)a-j(b-a)+O(2^l),\qquad 0\le j<2^l,
$$
where $j$ encodes the binary path. The power inequalities
ensure every test fits and $2^T=o(b-a)$. Thus each level
separately has spacing at least $(b-a)/2$, also across roots.
At each level at most $2(f+m)$ child edges are lost over **all**
roots, since for each fixed anchor each interval of $F$ or
enlarged interval of $E$ can catch at most one edge. Normalizing the
number of surviving leaves by $2^T$, the total loss compared
with the root count is at most $2(f+m)$. Some one root therefore
retains at least half the potential descendants at every level.

Each descendant at level $l$ lies in $2^{j_0+1+l}J$ if $j_0$
was the dyadic index of the original $y$, by the uniform
$o(1)$ relative error. Thus on every full dyadic band between
$N^{(\lambda_5+\lambda_6)/2}$ and $N^{\lambda_6}$, every
prescribed relative interval contains polynomially many choices
with separation $\gg N^{\lambda_0}$. The finite collection of
$J$ can be chosen as a fine fixed mesh. This supplies the same
conclusion in every interval of any required fixed fractional
size in the interior of this range.

## Densifying despite the exceptional list

Use the small-set construction of ordered pairs in the increasing
direction. It uses only boundedly many operations (1) on markers
from a bounded number of fixed fractional subintervals. It
produces a set of diameter between 41 and 202 and maximum gap
at most ten. We may also require **every** member of this set
to test outside $F$ against every member of any given later
set of diameter below $KD$ at distance more than four from $E$.
Keep all intermediate and final nominal outputs, including
these last cross tests, at distance more than ten from $E$.

Indeed choose each initial marker independently and uniformly
from the separated choices in its subinterval. Every possible
test step inside the finite construction is an integer affine
form in these choices, with boundedly many possibilities for
the additive errors and the selected subtrees. Each form has
a nonzero coefficient. Along the initial chain the differences
are the original difference or twice it up to fixed errors.
When combining two subtrees the inputs use disjoint leaves
and each output has coefficient sum one. For the final tests
against the given later set each output still has coefficient
sum one, and each forbidden interval excludes an interval of
length at most $2KD+2\lceil N^\theta\rceil+20$ for its location,
even for the nominal points $2y-x$ as $y$ ranges through the
later set. Conditioning on the other
leaves, each such exclusion loses at most one choice because
$N^{\lambda_0}/(KD)\to\infty$. The finite union bound times $f+m$
is negligible compared with the polynomial supply.

Start with a singleton in the interior of the final power range.
As in ordered pairs, repeatedly place the small set behind the
current midpoint $u$ at distances in $[\epsilon u,2\epsilon u]$
and use (1) on all cross pairs. Until reaching diameter $KD$
the new diameter is at least twice the old plus 40, and the
maximum gap is at most eleven. The new midpoint is at most
$(1+3\epsilon)u$. Choose $\epsilon$ fixed sufficiently small
in terms of $\lambda_6-\lambda_5$, and the mesh above afterwards.
Starting near three times the lower end, $\lceil\log_2 N\rceil+1$
steps fit with proportional margins on both sides, since
$\log_2(1+3\epsilon)<(\lambda_6-\lambda_5)/2$.
The resulting dense interval is impossible. This
proves the two forward counts.

## Why the direction and window restrictions matter

In the [distinct-differences control](20261227-distinct-differences.md)
take all markers divisible by four. This costs a fixed fraction
of tile choices and leaves the proof unchanged. For markers
$x\le y$ an order with consecutive $B,C$ needs step $y-x+1$ and
one with consecutive $C,B$ needs $y-x-1$ with $x<y$. Their step sets are
disjoint modulo four. Also $ABC$ or $ACB$ requires $y\le2x+2$
to leave room on the left. There are $O(\sqrt j/\log j)$
markers per dyadic band $[2^j,2^{j+1})$, so only
$O(\sum_{j\le\log_2N}j/(\log j)^2)$ such pairs, ignoring a
fixed initial segment. Both forward counts are at most
$O(G(N)^2)$ by counting all pairs, and disjoint witnesses
number at most $O(G(N))$ by counting markers.

For the dyadic comparison use the same decimal binary tree,
tile lengths $V=P/h'_j$ on $[P,2P)$, $P=2^j$, and centers
$c_i=P+(i+1/2)V$, $0\le i<h'_j$. In each tile use a whole
alternating cluster of markers, at all even positions within
distance $R_i=8^i R_0$ of $c_i+u_i$, with
$R_0=2\lceil P^{3/5}\rceil$ and even $0\le u_i\le R_0/8$.
Here $\max R_i=P^{3/5+o(1)}=o(V)$, so all clusters lie in the
middle thirds. If $x,y$ come from tiles $i<j'$ and
$k=2j'-i$ is still in the band, both $2y-x\pm2$ are in
cluster $k$ since
$$
              2R_{j'}+R_i+R_0/2+2<R_k .
$$
If $k$ is outside, the tested terminal positions are beyond
the band. Thus no $BCA$ or $CBA$ is possible at steps
$\ge P^{7/10}$ inside this band. Reverse the construction on
alternate bands to preclude $ABC,ACB$ there instead.

For clarity, the rational exclusion of that control costs
$O(\sqrt V\log P)=o(R_0)$ choices of translation per tile.
Different candidate clusters differ in a digit of the tile,
so even after arbitrary binary completions their distance is
at least $(8/9)10^{-t-V}$ for a tile starting at $t$.
Consequently each exclusion still loses at most one candidate.
Keep two candidates after every history. The same cylinder
mass bounds and maximal tile lengths give the full
repeated-coefficient estimate almost surely, and the same
unmarked-band inequalities hold. For both comparisons the
short-window test used here requires only $c=b^2-1$ in a
fixed base. Inequality (1) of distinct differences with
$U=i/(16h)$ gives this for $n\ge i/h$ except on
$O(h^2\log^2 h)$ bands. Indeed any large exceptional $i$ has
$\sqrt{\log i}/\log\log i<16h/B$ in that notation. This does
not assert the full varying-cofactor theorem or the exponential
identity for $\pi$.
