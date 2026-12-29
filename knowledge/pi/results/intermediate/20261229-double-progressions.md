# Two progressions of actual adjacent pairs at the same step

**Label** — `proof sketch`. Work in any fixed base $b$ with fractional
digits $d_i$ of $\pi$ indexed from zero. Write $P_i=d_i d_{i+1}$.
There is a constant $c_b>0$ such that in every sufficiently large
$[N,2N)$ one can find **two different starts $i,j$ and the same
step $m\ge c_b N$** for which
$$
              P_i,P_{i+m},P_{i+2m}
       \qquad\text{and}\qquad
              P_j,P_{j+m},P_{j+2m}                              \tag{1}
$$
are each triples of distinct labels. All digits used lie in the
window. The starts can satisfy
$$
                \min_{e\in\{0,1,2\}}\big||i-j|-em\big|\le 12.
$$
In particular, under a three-pair tail the two triples are
permutations of **the same three actual labels**, with no spacing
assumption. The two progressions need not literally overlap.
The [earlier result](20261229-overlapping-progressions.md) gives
literal overlap in every prescribed proportional step range under
extra spacing, and unconditionally uses longer coded words.
Here the step range is a fixed, possibly very wide, proportional
range. No fourth pair follows.

The number of configurations (1) with distinct steps and mutually
disjoint digit supports **across** configurations tends to infinity.
For large $h$, under the [short-window recurrence exclusion](20261228-mask-bases.md#a-short-digit-window),
this number is $\gg_b h$ except on $O_b(h^2\log^2 h)$ dyadic
values of $N$. The qualitative version uses
[interval rank](20261227-interval-rank.md).

## What repeating a short word forces

Project the digits to bits by testing equality to any one letter.
Three distinct projected pairs imply three distinct actual pairs.
Suppose the same binary word $w$ of length $l\le14$ occurs at
$x,y$, with $y-x$ large. Test all steps
$m=y-x+s$, $|s|\le k=\min(l-2,7)$, $l\ge2$.
For each $0\le i,i+s\le l-2$ take the two internal labels at
$x+i,y+i+s$. A third label can be read on the left at
$2x-y+i-s$ or on the right at $2y-x+i+2s$. For fixed $s$,
**two** successful readings already suffice, including two
different offsets on the same side. Their progression starts
are $x+i-m$ or $x+i$, giving the claimed margin of 12.

For a set $V$ of allowed length-$l$ words, consider all binary
left contexts of length $l+2k$ starting at $2x-y-k$, with every
length-$l$ factor in $V$. Disallow a context if any one $s$
already gives two successes on that side. For the others record a
mask of the $s$ giving one success. The right side has the same
test with $w$ reversed, provided $V$ is reversal invariant, by
reflecting the whole configuration and interchanging $x,y$.
The step and its correction $s$ are unchanged. Retain $w$ only
if some left and right masks are disjoint.

Start with all one-letter words. At each new length require the
prefix and suffix at the previous length to survive. Then trim
simultaneously until stable, requiring a predecessor and successor
under one-position shifts and the mask condition above. All sets
are reversal invariant. At length 14 just 56 words survive. They
split into three classes, with no one-position shift between
classes.

* 18 words have all 1s at mutual distances at least 12.
* 18 have the same property for zeros.
* The remaining 20 have period two, three or four.

Thus a long interval of surviving starts gives a separated marker
sequence or a sequence of period 12. The following finite check
generates the masks, discarding a partial reading once its mask
contains a previously completed mask. This cannot lose a witness
to disjointness. Pairs are indexed by their two-bit value. The
counts at lengths two through fourteen are
$4,8,16,32,62,78,84,70,86,110,104,90,56$.

Run `python workflows/experiments/pi_double_progressions.py` with assertions enabled to reproduce the finite check.


## Getting a common language in all four locations

Here are details ensuring the test applies despite inhomogeneity
and previously chosen configurations. Permit at most $K$ banned
steps and $12K$ banned digit positions. Constants below only
depend on $b$. We shall find one further configuration.

Form a tree subdividing $[N,2N)$ into 50 nearly equal intervals
at each level through depth $b2^{28}+1$. For every node, every
one of the $b$ binary projections and every binary word of length
28, count its starts in that node. The counts may use digits
past the node. There is a threshold
$$
    K+1\le U\le C_b(K+1)
$$
such that all counts are either below $U$ or at least $D U$,
where $D=10^6 b2^{28}$. Indeed take successive powers of $D$
times $K+1$. The disjoint half-open gaps outnumber the fixed
number of counts after a bounded number of choices. Call the
second kind frequent. Some node $I$ has exactly the same set of
frequent projected 28-words as each child. Otherwise descend to
a child losing a type until impossible. Write $M=|I|\gg_b N$.
At most $b2^{28}U$ positions of $I$ are exceptional, meaning
that in some projection the 28-word there is not frequent.

For a fixed projection let $F_l$ be the length-$l$ prefixes
of its frequent 28-words. Suppose there is no further configuration
as claimed. We verify inductively that $F_l$ survives each trim.
For any $w\in F_l$ use a frequent 28-word extending it and take
occurrences $x,y$ in children 20 and 29 of $I$, counting from zero.
Both $2x-y$ and $2y-x$ have margins $\gg M$ inside $I$.
Require all positions within 40 of $x,y,2x-y,2y-x$ to avoid
the exceptional and banned digit sets, and all tested steps to
avoid the banned steps. This is possible by choosing $x$ and
then $y$. For fixed $x$, the three varying locations are injective
functions of $y$, so the exclusions cost fewer than $DU$ choices.

In particular $w$ has both neighboring length-$l$ words in $F_l$
and its suffix is in $F_{l-1}$. All length-$l$ factors of both
outer contexts belong to $F_l$ as well. If the current trim set
contains $F_l$, both actual contexts are therefore allowed. Their
masks must pass the test since a failure produces the required
configuration at a step $\gg M$. This proves the induction. In
particular every stretch without exceptional positions has the
three-class description simultaneously in all projections.

## The separated-marker alternative

Use the [rigidity lemma for separated markers](20261229-overlapping-progressions.md#a-rigidity-lemma-for-separated-markers)
in its local form. It only needs separation in the tested layers.
In fact each use of spacing compares positions a bounded distance
from one another within a single layer. If the same projection
(possibly complemented) gives markers of spacing at least 12 in
all layers, absence of the four patterns there gives period
$2|x-x'|$ near layer 1 for any two markers $x,x'$ sufficiently
near the center of layer 0. Each of the four patterns in that
lemma gives (1) at starts exactly one or two steps apart.

Put $Q$ equal to the [van der Waerden number](20261229-pair-progressions.md#when-there-is-no-witness)
for $(b+1)5^b$ colors and 12 terms. Choose a trial grid of $Q$ centers in the middle half
of $I$, starting at $s_0$ with spacing
$M/(10Q)\le q\le M/(8Q)$. Within distance $200r$ of each center
avoid all exceptional and banned positions. Also keep every
$dq$, $1\le d\le Q$, more than $100r$ from every banned step.
This is possible when $r$ is large and $(K+1)r\le cM$ with a
sufficiently small fixed $c=c(b)>0$. First choose $q$, then $s_0$.
The exclusions at each choice cost $O_b((K+1)r)$, and we take
$r<M/(10^5 Q)$. Each grid location and its $200r$ neighborhood
are then in the middle half, by starting in a fixed interval of
length $M/20$ just after the first quarter of $I$.

At each grid point the $b$ projections each either have period
12 throughout the neighborhood or give separated markers of a
specified polarity. Count the markers in the central interval of
length $l=\lfloor r/200\rfloor$. With $B=1000b^2$, some
$t\in\{1,B,\ldots,B^b\}$ makes each of these counts either
below $t$ or at least $Bt$, by pigeonhole. Color by $t$ and
the list of projection types (periodic, or one of two polarities
and one of two count ranges). Take a monochromatic 12-term
progression of grid points, as layers $-5$ through 6 with spacing
$T=dq$. Its layer 0 center is greater than $6T$ since all centers
are at least $N$ and $T\le M/8$.

For each high-count projection use two markers in the central
interval of layer 0 at distance at most $2l/(Bt)$. In the absence
of (1), the lemma gives period $p_j\le4l/(Bt)$ for this projection
on the central interval of layer 1. Delete the at most $bt$
low-count markers from that interval. A remaining piece of length
at least $l/(3bt)$ has constant low-count projections. Consequently
the original digits there satisfy the nonzero recurrence
$$
                   (E^{12}-1)\prod_j(E^{p_j}-1),
$$
with $E$ the forward shift. Each indicator is killed by one
factor and the digits are their linear combination. The degree
is at most $12+4bl/(Bt)$, less than one third the piece length
for large $r$. The piece has length at least $\eta_b r$ with
$\eta_b>0$ fixed.

For any fixed $K$ take $r$ a sufficiently small fixed fraction
of $N$ to satisfy the stated restrictions, possible since $M\gg_b N$.
Interval rank excludes this recurrence. For the quantitative
version take $r=C'_b N/h$ with $C'_b$ sufficiently large and
$K=\lfloor c'_b h\rfloor$ with $c'_b$ sufficiently small. The
short-window exclusion applies on the piece since its length
is at least $2N/h$ and at most $N$. Discard the indicated
exceptional bands and $N<h^2$. Both constructions give steps
$\gg_b N$ uniformly in $K$, since the trial grid spacing has
this lower bound. Greedily banning each previous step and all
digits used in earlier configurations now proves the claims.
