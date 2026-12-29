# Four frequent pairs at many lags in the reciprocal pair

**Label — proof sketch.** Fix an integer base $b\ge2$ and
$0<\epsilon<1/2$. Suppose $\pi$ and $1/\pi$ each have just
two recurrent digits, in particular if each has only three recurrent
adjacent pairs. For **every sufficiently large $N$**, in at least
one of the two streams there are at least $N^{1/2-\epsilon}$
different lags
$$
                N^{1/2-\epsilon}\le d\le N^{1-\epsilon/2}
$$
at each of which **all four ordered pairs of its recurrent digits**
occur at least $c_\epsilon\log N$ times, using positions in
$[N^{1/2-\epsilon},N]$. The stream may vary with $N$ and the requested multiplicity. The witnesses
within a lag can all use disjoint positions, at a constant loss,
since a chosen edge at that lag meets at most two other edges.

Without any digit hypothesis, the same count and lag range hold
for four frequent ordered pairs with multiplicity tending to
infinity, with both positions past a cutoff tending to infinity.
The four labels can be kept common across the selected lags by
pigeonholing, using the power margin in the proof.
There is a complementary bound of **$\gg_m\sqrt N$ lags for
every fixed multiplicity $m$**, also without digit hypotheses,
if the upper lag cutoff is allowed to be a small fixed fraction
of $N$. The tradeoff is given below.

In fact these statements hold for **all but at most one** of
any fixed finite list of nonconstant rational fractional linear
images of $\pi$ with distinct poles, taking infinity for affine
images. For the first assertion the two-digit hypothesis is then
required of each stream on the list. Constants may depend on the
list and base. It suffices to prove the assertions for every pair
on the list, as the change of variable is nonaffine.

The [repeated-differences bound](20261229-reciprocal-differences.md)
gives a heavily repeated marker distance, possibly short, without
the other pairs at that distance. Here the key extra point is that
lags missing a frequent crossing cannot account for most heavily
repeated marker distances. No fourth pair at lag one follows.

## Converting frequent loops to four frequent pairs

Put $H=\lfloor N^{1-\epsilon/2}\rfloor$ and let $I=[L,N]$,
with $1\le L\le 2N^{1/2-\epsilon}$. For each stream there are
$B\gg_\epsilon\log N$ disjoint intervals $W\subset I$ of lengths
$\gg N^{1-\epsilon/4}$, such that in each $W$ every subinterval
of a tenth of its length excludes every period $\le6H$.
Take the whole dyadic intervals in the last power range.
This follows from [two-shift separation](20261229-lag-clusters.md#arithmetic-input-for-the-basic-count),
which applies to the fixed irrational images in $\mathbb Q(\pi)$
by the same integer Subspace Theorem.

Choose a threshold $m$ with $1\le m\le B/(100b^2)$. A lag
$1\le d\le H$ is good if the fourth largest ordered-pair count
inside $I$ is at least $m$. Let $G$ count the good lags. At any
other lag fewer than $b^2m$ starts lie outside its three most
frequent pairs. By the [three-edge argument](20261227-frequent-words.md#the-arithmetic-input-and-three-edge-menus)
these three pairs are on two digits and consist of either

* both crossings and one loop, or
* both loops and one crossing.

Indeed there is a $W$ without errors for any two specified nongood
lags. A graph of any other type gives period $6d$ in its interior.
The alphabets agree by nonconstancy, the one-loop menus have a
common loop by the period-sum argument, and the one-crossing menus
have a common direction by cyclic rotation as in the linked proof.
Designate as $c$ the digit without a loop in the first type,
arbitrarily on the common alphabet if that type is absent. Orient
the interval so a crossing out of $c$ is forbidden in the second
type. Reversal does not change any loop count or goodness.

Write $P$ for the second type of lags and $p=|P|$. We claim
$$
                              p\le 8G.                          \tag{1}
$$
Otherwise take $D$ to be the positive differences of
$P\cup\{0\}$. Every $d\in D$ has at least $m$ occurrences of
$cc$. Indeed for $d=s-t$, take a $c$ in the middle of each
$W$ and shift it by $t,s$. Such a $c$ exists in every interval
clean for both lags, by nonconstancy on its central part.
Both shifts keep the digit $c$ since the opposing crossing is
forbidden. The shift zero is automatic. This leaves at least
$B-2b^2m$ witnesses. Thus $P\subset D$ and $|D\setminus P|\le G$.

Let $a=\max P$, $g=\gcd P$ and let $S$ be the image of
$P\cup\{0\}$ modulo $a$, of size $p$. As $a-P$ lies in
$D\cup\{0\}$, we have
$$
            |S-S|\le p+2G<3p/2.
$$
Indeed positive differences modulo $a$ add at most $G$ to
$S$, and reflecting these differences adds at most $G$ more.
Thus $S-S$ is a subgroup. Each difference has more than $p/2$
representations by intersecting two translates of $S$ in
$S-S$, so two differences add to another by matching the
intermediate element. Hence $a/g\le p+2G$.

By averaging choose a single $W$ clean for at least $0.9p$ lags
$P'\subseteq P$. The elements of $P'/g$ modulo their maximum $q$
occupy more than half of $\mathbb Z/q$ since $q\le a/g<1.25p$.
Two elements therefore give every residue. Adding copies of $q$
shows that every integer at least $2q$ is a sum of elements of
$P'/g$. Thus a $c$ in $W$ forces $c$ at **every** later position
in its class modulo $g$ at distance at least $2H$ inside $W$.

The first quarter of $W$ contains a $c$. If $g=1$ the forced constant ending already gives a contradiction.
For $g>1$ the second quarter must contain a $c$ from another residue class, since otherwise
the middle of that quarter would have period $g$. Here the alphabet
on $W$ is the common pair of digits by cleanliness for a lag in
$P'$. In the last third both classes are filled with $c$. Every
lag through $H$ congruent to their nonzero difference modulo $g$
therefore has $\gg |W|/g>m$ pairs $cc$ and is not in $P$.
All these lags are good. There are at least
$\lfloor H/g\rfloor\ge p$ of them, a contradiction. This proves
(1). In particular, unless all lags are good, the number of
lags with at least $m$ occurrences of $cc$ is at most $9G$.

## Counting distinct heavy differences

First suppose both streams have just two recurrent digits and
$I$ lies in their eventual binary tails. If all lags are good
in one stream we are done. Otherwise use the corresponding $c$
from each stream, with the other digit as background. For every
sufficiently large $X$ the two counts of $c$ through $X$ have
product $\gg X$ by [reciprocal markers](20261229-reciprocal-markers.md).
The bound is uniform over the finitely many background choices,
since either of the two recurrent digits is extreme. Consequently
the sum of the two counts on $[L,X]$ is $\gg\sqrt X$ for all
$X\ge H$, since $L=o(\sqrt H)$.

Take $Y=2^JH$ with $J$ maximal subject to
$Y\le N^{1-\epsilon/4}$. Thus $J\asymp_\epsilon\log N$.
Partition $[L,Y]$ at $H,2H,\ldots,2^JH$, assigning a boundary
to the interval on its left. Write $a_j$ for the combined count
in part $j$ ending at $2^jH$, $0\le j\le J$. Then
$$
       J\ll\sum_{j=0}^J\frac{\sum_{i\le j}a_i}{\sqrt{2^jH}}
         \ll\sum_{i=0}^J\frac{a_i}{\sqrt{2^iH}} .
$$
Let $S=\sum a_j$, and let $R$ be the total number of positive
differences at most $H$ within each of the two sets through $Y$
after the cutoff, counting multiplicity. Subdivide part $j$ into
at most $2^j$ pieces of length at most $H$. Counting pairs inside
pieces separately by stream, then applying Cauchy–Schwarz, gives
$$
             2R+S\ge\sum_j \frac{a_j^2}{2^{j+1}}
                   \gg H\log N+HS^2/Y .
$$
For the second summand use $\sum 2^j\ll Y/H$. The linear term
$S$ is negligible uniformly by the geometric mean of these two
bounds, since $H/\sqrt Y\to\infty$.

Take $m=\lfloor c_\epsilon\log N\rfloor$ with small enough
constant. Removing lag-stream entries of multiplicity below
$m$ costs at most $2Hm$, leaving at least half the lower bound.
Each surviving entry contributes at most $S$, so their number is
$$
                \gg H\sqrt{(\log N)/Y}
                  \gg N^{1/2-3\epsilon/8}\sqrt{\log N}.
$$
In one stream at least half remain, and (1) converts this to
the same order of good lags. Discarding all lags below
$N^{1/2-\epsilon}$ still leaves the asserted number.

Finally a stream with three or more recurrent digits has every
lag through $H$ good for some $m=m(N)\to\infty$ and
$L=L(N)\to\infty$ chosen sufficiently slowly. Otherwise a single
nongood lag confines all but $2b^2m$ positions of $I$ to two
digits, by incidence with its edges. Choose $L,m$ so that three
fixed recurrent digits each occur more often than this in $I$.
One can make these choices simultaneously over a finite list.
For streams with two recurrent digits the preceding proof still
applies with this slower cutoff and smaller threshold. This
establishes the version without alphabet hypotheses.

## Tradeoff for a prescribed multiplicity

For two recurrent digits in each stream take any integer
$1\le m\le c\log N$, put $T=2^{Cm}$ and choose $C$ sufficiently
large first, then $c$ small enough for $T\le N^{1/5}$. There
are $\gg \sqrt{mN}/T^{3/2}$ lags of fourth-pair count at least
$m$ in one stream with
$$
             \sqrt N/T^2\le d\le N/T^2 ,
             \qquad I=[\lceil\sqrt N/T^2\rceil,N].
$$
Indeed repeat the proof with $H=\lfloor N/T^2\rfloor$,
$Y=2^JH$ maximal below or equal to $N/T$, and packed dyadic
intervals above $N/T$. Both $J$ and $B$ have order $Cm$ with
absolute implied constants. The ratio $|W|/H\ge T$ suffices for
all the period exclusions and counts, since $6H$ is less than
half the tested subinterval length and $T$ exceeds any required
constant times $m$. The initial loss is at most $O(\sqrt H/T)$,
absorbed by taking $C$ large. Thus the raw bound is
$2R+S\gg HCm+HS^2/Y$ with constants independent of $C,m$.
The costs $S$ and $2Hm$ are absorbed as before, and the number
of lags discarded at the lower end is negligible as a fraction
by the choice of $C$. All bounds are uniform over this range of
$m$.

For each fixed $m$ and streams with any number of recurrent digits,
use the same argument with the slower cutoff $L(N)$ above.
All streams having more than two recurrent digits have every lag
in range good. The other streams still admit the tradeoff with
that cutoff, giving the square-root count for all but at most
one member of the list.
