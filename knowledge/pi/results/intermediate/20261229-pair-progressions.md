# Three distinct adjacent pairs on a short arithmetic progression

**Label** — `proof sketch`. Index the fractional decimal digits of $\pi$
from zero and put $P_i=(d_i,d_{i+1})$. There is an absolute integer
$C$ with the following property. For every sufficiently large integer
$R$, there are $\omega(\log R)$ distinct moduli $R\le m\le CR$
with three different labels
$$
                   P_i,\ P_{i+m},\ P_{i+2m}                       \tag{1}
$$
at some $i\ge\sqrt R$ with $i+2m+1\le 4CR$. In particular these
three labels occur in one residue class modulo $m$. The class and
the labels need not be prescribed. Under [Anderson's input](20261227-common-multiplier.md)
the count is $\gg G(R)=(\log R)^{3/2}/\log\log R$.
The basic version uses [two-shift separation](20261227-shifted-blocks.md#separation).
The same proof works in any fixed base, allowing $C$ to depend on it.

## A local test

Call a six-digit block at $a$ a witness if it starts with four equal
digits followed by a different one, or alternates between two distinct
digits throughout. For each witness take **all** maps from digits
to bits sending the two named letters to $0,1$ respectively in the
first case, or $1,0$ in the second. These maps jointly separate every
two digits. Each mapped middle block $B$ is one of
$000010,000011,101010$.

Suppose $2R\le a\le CR-10$. Vary an earlier position $p$ in
$[\lceil\sqrt R\rceil,\lfloor R^{3/4}\rfloor)$. For $0\le t\le4$
test the step $m=a+t-p$ from $p$. The three pair starts are
$p,a+t,2a+2t-p$ and are in the required ranges. A success on
mapped labels implies (1).

On any interval of consecutive $p$ with no success, the early digits
are a concatenation of a bounded number of words of period four
(lengths below four are allowed). Here are details of the finite
test. Set $n=a-p-1$, increasing as $p$ decreases. In any one mapped
stream write $A_n=d_{a-n}$ and $D_n=d_{a+n}$ for its bits.
Put $u=A_n,\ v=A_{n+1}$ and $w=D_{n+1}\cdots D_{n+10}$.
The absence of success gives an edge
$$
      (u,w_0\ldots w_8)\longrightarrow(v,w_1\ldots w_9)
$$
whenever the three binary pairs $vu,B_t B_{t+1},w_{2t}w_{2t+1}$
use at most two labels for each $0\le t\le4$. Successive $n$ give
successive edges. The following exhaustive integer test checks that
all edges on cycles form disjoint directed cycles of length dividing
four. The triples of counts are $(449,416,8),(490,416,4),(496,448,14)$
for incident vertices, edges and cyclic edges.

Run `python workflows/experiments/pi_pair_progressions.py` from the
repository root with Python 3.10 or later and assertions enabled.
For each block it enumerates all $2^{12}$ choices of the two bits
and the ten-bit word, retaining precisely the edges above. An edge
is cyclic when its end can reach its start. The check verifies that
on the cyclic edges the successor is unique and its fourth iterate
fixes every vertex.

Every noncyclic edge is used at most once in a walk. Splitting at
these edges gives the claimed bounded number of pieces in each bit
projection. Refining the cuts over all maps gives the assertion for
the original digits since the maps jointly separate them.

Split each full dyadic band in the early range into $M$ equal pieces
up to rounding, for arbitrary fixed $M$. On each piece there must
be a successful test for large $R$. Otherwise a subinterval of
length proportional to the band has period four, violating two-shift
separation. A step $m$ arises from at most five $p$ at this fixed
witness. This proves $\omega(\log R)$.

For the quantitative version take $N=\lfloor R^{3/4}\rfloor$ and
$X=R^{1/4}$ in the common multiplier result. In each of the
$\gg G(R)$ disjoint intervals the five-digit windows affinely
span, so at least one start has $d_i\ne d_{i+4}$. The intervals
lie in the early range. Discard its last four starts. On each
unsuccessful run at most $4D$ starts can have this mismatch, where
$D$ bounds the number of period-four pieces, since only starts
within four positions of a right endpoint can contribute.
Thus there are $\gg G(R)$ successful positions and moduli.

## When there is no witness

Take $Q$ given by [van der Waerden’s theorem](https://mathworld.wolfram.com/vanderWaerdensTheorem.html) for three-term
progressions and $10^6$ colors ($b^6$ in base $b$) and set $C=10Q+100$.
For each integer $R\le q\le2R$, color $j=0,\ldots,Q-1$ by
the six-digit block starting at $3R+jq$. None is constant
or contains four consecutive equal digits. Such a run would have
to end before $CR-10$ by two-shift separation, giving a witness
at its last four positions. None is alternating either.
Thus each block contains three successive distinct adjacent pair
labels. Indeed a doubled letter followed by a different digit and
one further digit gives this, as does the reversed situation.
If there is no double, failure of the claim forces period two.

Take three identical blocks at indices $j,j+h,j+2h$ and read the
first, second and third labels of the same distinct triple on the
three copies respectively. The resulting step is $m=hq+1$.
Each step comes from at most $Q$ choices of $q$, giving $\gg R$
distinct steps. This completes the proof.

## Localizing the three distinct pair labels

Fix $0<u<v$. For every large $R$,
there are $\omega(1)$ distinct $m\in[uR,vR]$ giving three distinct
adjacent pairs on the three-term progression of the local test.
All indices can be required between $cR$ and $CR$, with constants
depending only on $u,v$. Here the arithmetic input is
[interval rank](20261227-interval-rank.md).

Use the same reflected graph for **every** binary middle word $B$ of
length six. Call it usable if some $1\le j\le9$ has the following
property. Every vertex $y$ in every strongly connected component
with internal branching satisfies $y_0=y_j$. The vertex is the bit
$d_{p+1}$ followed by the nine bits starting at $2a-p$, for the
test at $a$ with earlier position $p$. Thus on a walk confined to
one component, either the earlier string has bounded period (at
most $1024$) or we have the exact reflection
$$
                    d_i=d_{2a+j-i},\qquad i=p+1.
$$
This assertion concerns the projected bits. The following finite
test checks that 18 words are unusable and that a word with all
six-windows unusable has period three after trimming 64 positions
at each end.

The same script computes reachability on all 64 graphs. It takes $V$
to be the vertices with at least two cyclic outgoing edges and $S$
to be the union of their strongly connected components. Test positions
$j=1,\ldots,9$ for agreement with position zero throughout $S$.
Collect the failing words. In each of 64 simultaneous rounds remove
words without a remaining predecessor or successor under five-bit
overlap. The remaining set is exactly $\{ww:w\in\{0,1\}^3\}$.


Each pruning step preserves windows with one additional unit of margin.

Put $w=(u+v)/2$, and choose $0<\delta<\min(u,v-u)/20$. Use earlier
positions $p\in[\delta R,2\delta R]$ and middle starts $a$ near
$wR$. Take a middle interval of length $o(R)$ tending to infinity so
slowly relative to $R$ that its longest period-three subinterval
is negligible compared with its length. This is possible since the
longest such run within distance $\delta R$ of $wR$ is $o(R)$ by
separation. For instance use the geometric mean of that maximum
and $R$ for the interval length.

For each binary map on the digit alphabet, call it active if the
same usable six-word occurs at two distinct middle starts in its
projection. The inactive maps give boundedly piecewise period-three
bits on the middle interval, since at most 64 exceptional windows
must be removed before the pruning observation applies.
The active maps span the whole space of real functions on the
alphabet. Otherwise a nonzero vector $\lambda$ annihilates all active
maps. Every singleton $e_i$ with $\lambda_i\ne0$ is inactive.
For $\lambda_j=0$ both $e_i+e_j$ and $e_i$ are inactive for such
an $i$. Thus all singletons are linear combinations of inactive
maps. Refining their boundedly many cuts contradicts the choice of
middle interval.

Suppose only boundedly many steps succeed. For each active map use
its two middle starts $a<a'$. All tested steps $a+t-p$ and
$a'+t-p$, $0\le t\le4$, are in $[uR,vR]$. Delete the boundedly
many earlier $p$ giving any of the successful steps. On the remaining
intervals all the projected graphs give walks. Each walk changes
components at most 1023 times. Refining all cuts leaves an interval
of length $\gg R$ on which each projection has bounded period or
both its reflections hold. In the latter case apply the reflection
at $a$ to $i$ and at $a'$ to $i+2(a'-a)$, using the same index
$j$ for both occurrences of the projected middle word. The right sides coincide,
giving period $2(a'-a)=o(R)$.

The actual digits are a linear combination of the active projections.
The product of $E^p-1$ over their respective periods $p$, with $E$
the forward shift, therefore annihilates this digit interval wherever
it fits. Its degree is $o(R)$, contradicting interval rank.

### Quantitative version

Under the [short-window recurrence exclusion](20261228-mask-bases.md#a-short-digit-window),
for large $h$ the number of successful steps is $\gg_{u,v,b}h$
except at $O_{u,v,b}(h^2\log^2 h)$ dyadic $R$. Discard the bounded
number of neighboring bands needed around the middle and early
locations for each exception, and $R<h^2$. In either location
intervals of length $KR/h$ admit no recurrence of degree at most
one third their length for every sufficiently large **fixed** $K$.
Choose middle length $K_1R/h$, with $K_1$ large enough to retain
one such interval after the bounded cuts for inactive maps. The
active maps again span. If there are $g$ successful steps the
earlier range splits into $O_b(1+g)$ pieces after deletions and
component cuts, the deletions themselves costing $O_b(g)$ sites.
Choose $K_2>10\cdot2^b K_1$. For $g$ less than a sufficiently small
multiple of $h$ at least one piece contains $K_2R/h$ sites. There
the product recurrence has degree at most
$2^b(1024+2K_1R/h)$, giving the contradiction.

The common step varies. This proves neither a fourth recurrent adjacent
pair nor the recurrence of any prescribed label at a fixed step.
