# Two overlapping progressions at one step

**Label** — `proof sketch`. Suppose the decimal tail of $\pi$ has
only three adjacent pairs, relabeled $A=00$, $B=01$, $C=10$ with
the 1s isolated. Suppose also that eventually their distances
are at least nine. In **every** fixed proportional step interval
$[uR,vR]$, $0<u<v$, for all large $R$, some step gives one of the
following strings of consecutive readings of the pair label at
that step.
$$
                 ABCA,\qquad ACBA,\qquad ABCBA,\qquad ACBCA.       \tag{1}
$$
The starts are between $cR$ and $CR$, for constants depending on
$u,v$. Thus the **same step** gives two overlapping progressions
of three different labels. In the four-letter patterns they share both crossing
positions. In the five-letter patterns they share just one position
and the crossing labels occur in reversed order. No fourth pair is assumed.
The bound nine concerns the *spacing* of the 1s, with no bound
on their multiplicity at any one distance.

Without either digit hypothesis there is a fixed finite length
$k$ and a fixed finite list of three-valued functions of actual
length-$k$ words such that one of these functions gives (1).
Thus some two overlapping progressions at the same step have
three different actual length-$k$ words each. This conclusion
allows different words sharing a label.

In either assertion the number of such distinct steps with
**disjoint sets of digit positions across configurations** tends
to infinity. For large $h$, under the [short-window recurrence
exclusion](20261228-mask-bases.md#a-short-digit-window), this
number is $\gg h$ outside $O(h^2\log^2 h)$ dyadic values of $R$.
The qualitative assertion uses [interval rank](20261227-interval-rank.md).

## A rigidity lemma for separated markers

Use an arbitrary binary marker sequence with spacing at least nine,
and label its adjacent pairs as above. Put layer centers at
$s+jT$ for $-5\le j\le 6$, with $s>6T$, and take a large radius
$r<T/1000$. Suppose there is no (1) with steps in
$[T-100r,T+100r]$ using the layers (allow margins $100r$).

Consider markers $x<y$ in neighboring layers with $d=y-x$.
Write the two extrapolated positions as $x-d$ and $y+d$.
Unless $ABCA$ occurs at step $d+1$, one of the two ends of
$$
           x-d-2,\quad x-1,\quad y,\quad y+d+1
$$
must carry a non-$A$ label. Thus there is a marker at $x-d-2$
or $x-d-1$, or at $y+d+1$ or $y+d+2$. Similarly failure of
$ACBA$ at step $d-1$, starting at $x-d+1$, requires a marker
at $x-d+1$ or $x-d+2$, or at $y+d-2$ or $y+d-1$. Spacing
therefore forces **both** extrapolations to be markers after
adding errors of the same sign, each of absolute value 1 or 2.

In fact both errors are the same $e=\pm1$. Suppose the right
marker is $z=y+d+2$. Applying the preceding argument to $y,z$
gives its left error $+2$ since $x$ is there, hence its right
error is positive. Consequently step $d+1$ gives $ABCBA$ from
$x-d-2$ through $z+d$. The first and last labels are $A$ by
spacing from the known exterior markers. If $z=y+d-2$, the
same reasoning gives $ACBCA$ at step $d-1$ from $x-d+1$ through
$z+d-1$. A left error of size two is excluded by reversing
positions, interchanging $B,C$. Errors agree for successive
pairs along an extrapolation since they have a common three-term
second difference.

For all marker pairs in the radius-$r$ parts of layers 0 and 1,
the sign $e$ is **constant**. To see it fix $x$ in layer 0,
and let $x+d,x+d+h'$ be markers in layer 1 with signs $e,f$.
The first trajectory has a marker $x-2d+3e$ in layer $-2$.
The second has markers $x-d-h'+f$ and $x+2d+2h'+f$ in
layers $-1,2$. Extrapolate the first two displayed markers
forwards, and the pair $x+d,x+2d+2h'+f$ backwards. This
produces markers
$$
       x-2h'+2f-3e+\epsilon,\qquad x-2h'-f+\epsilon',
                  \qquad |\epsilon|=|\epsilon'|=1 .
$$
The distance is at most eight, so they coincide. Hence
$3(f-e)=\epsilon'-\epsilon$ and $f=e$. Reversing the argument
shows constancy with the second point fixed as well.
All these tests fit the stated margins. The crossed pairs start
within $6r$ of their centers, have step within $12r$ of $T$, and
need at most two further positions on either side to test the
unit errors.

Suppose $x,x'$ are markers in layer 0 within $r/100$ of its
center. Then the marker sequence has period $2|x'-x|$ in
the radius-$r/10$ part of layer 1. Indeed reflect each marker
$y$ there first about $x$, obtaining $z=2x-y+e$, then about
$x'$, obtaining $y'=2x'-z+e'$. The pair $x',y'$ lies inside
the original radius-$r$ region, and $z$ is its extrapolation
to the left, so $e'=e$. Thus $y'=y+2(x'-x)$, and the reverse
implication follows by interchanging $x,x'$.

## Application to digits

Take $T=(u+v)R/2$, $s=8T$ and a sufficiently small fixed multiple
of $R$ for $r$. Under the spacing hypothesis use the isolated
letters themselves as markers. Within any fixed fraction of
layer 0 there are arbitrarily many markers for large $R$, since
a constant run of proportional length contradicts two-shift
separation. Pick two at distance $o(r)$ near its center. The
period obtained on layer 1 contradicts the same separation.

Here is how to obtain the unconditional version. Take $k_0=24$.
Call a position eligible if its length-$k_0$ digit word has no
period at most ten. Process these eligible word types in a fixed
order. For each type mark all its occurrences at distance at least
11 from every previously placed marker. Occurrences of the same
type are already that far apart. Membership in the resulting
marker set $M$ is a fixed finite local rule by induction over types.
Every eligible position is within ten of a marker.

Put $Q=\operatorname{lcm}(1,\ldots,10)$. If no eligible position
lies in $[i,i+Q]$, then $d_i=d_{i+Q}$. Indeed the length-24
words there are periodic with periods at most ten, and
consecutive words overlap in 23 digits. Their periodic extensions
are identical by the Fine–Wilf bound, or by propagating the
smaller period across the overlap by the larger one. Hence any
long marker-free interval has period $Q$ after constant trimming.

Along with $M$ use a finite family of marker sets, one per
offset $j\in[-Q-10,Q+10]$ and digit $a$. Move each marker $t$
one position to the right if $d_{t+j}=a$, otherwise keep it.
All these local rules preserve spacing at least ten. They and
the associated pair labels can be read from a common fixed-width
word by translating the reading origin by a constant.

In the central $r/200$ of layer 0 choose two markers $x,x'$
with identical digit neighborhoods through these offsets and
with $0<|x'-x|=o(r)$. This is possible by pigeonhole and
the marker-free interval observation. In each variant the two
markers move by the same amount, so if none of these rules gives
(1), every marker set has the **same** period $p=2|x'-x|$
on layer 1. A marker and all its offset digits can be recovered
from the family by checking which variants moved it, since
neighboring markers cannot interfere.

Thus $(E^Q-1)d$ has period $p$ on a slightly trimmed part of
layer 1, with $E$ the forward shift. Indeed at each $i$ either
there is no marker in $[i-10,i+Q+10]$, giving a zero difference,
or a marker there supplies both digits. The same applies $p$
positions later by periodicity. The nonzero recurrence
$(E^p-1)(E^Q-1)$ of order $o(r)$ is impossible by interval rank.

## Disjointness and quantitative size

In the last arguments $o(r)$ can be replaced by a sufficiently
small constant multiple of $r$. Only a fixed number of markers
in the central part of layer 0 are needed. Their absence forces
a period-$Q$ interval of length at least $c r$ there, for a
fixed $c>0$ (use period one for the original isolated digit).
The alternative forces a raw recurrence of degree below one
third of a fixed fraction of $r$ in layer 1. Thus the same proof
works with $r=K R/h$ under the cited short-window estimate,
for sufficiently large fixed $K$, excluding the neighboring
exceptional dyadic bands meeting the layers and $R<h^2$.

Vary $T$ in a small fixed interval around $(u+v)R/2$ and always
put $s=8T$. Choose the interval short enough that the ranges
of $(8+j)T$ for distinct $j$ are disjoint. Choosing centers
separated by $300r$ keeps all corresponding layer neighborhoods
disjoint even with the fixed local reading margins. This gives
the stated quantitative count, or any fixed count in the
qualitative version by making $r/R$ sufficiently small.

The [distinct-differences control](20261227-distinct-differences.md)
limits disjoint configurations of actual adjacent pairs at
proportional positions to $O(\sqrt{\log R}/\log\log R)$, as each
uses a marker. It bounds the multiplicity of any particular
crossing-to-crossing link at a fixed lag by one. The two
progressions in a four-letter pattern in (1) can share that link.
