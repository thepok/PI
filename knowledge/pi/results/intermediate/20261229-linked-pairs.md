# Lifting four-pair lags to linked short words

**Label** — `proof sketch`. Use the notation and hypotheses of
[lag clusters](20261229-lag-clusters.md). For all
large R, every good lag s in its clusters has the following property
simultaneously for **every** integer m with 1 ≤ m < s. On starts
L ≤ i < L+64R there are at least 2m+2 different ordered pairs
of length-m blocks starting at i and i+s. The observation range of
digits may extend beyond the starts, but stays inside [L,L+71R).
In particular at least six ordered pairs of adjacent pairs occur
at every such lag. The original common anchor and pair label also
give a common ordered pair of adjacent pairs at a fraction at least
1/b² of the lags by pigeonholing the two following digits.

More generally take $0\in T\subset\{0,\ldots,s-1\}$ with trivial translational
stabilizer modulo s, and $A=T\cup(s+T)$. The number of words on A is
at least $|A|+2$. Indeed the constant and digit columns on **any**
subinterval of offsets in [−s,2s] on common admissible starts have
full affine rank whenever we compare identities below. This follows
from the one-window case of [mixture rank](20261229-mixture-rank.md) with start L,
contiguous width 3s+1 and at least 64R−s rows, since s ≤ 3R.

Suppose there were only $|A|+1$ words, the minimum allowed by affine
rank. Every function on these words is then affine in their digits.
Choose a scalar function f on pairs which is not affine on the four
witnessed labels. For each j ∈ T, write $f(d_{i+j},d_{i+j+s})$ as an
affine expression in the digits at i+A on all starts. Change variable
to n=i+j. On L+s ≤ n < L+64R all these expressions agree. Full rank
on n+[−s,2s] makes their coefficients identical, including the
constant. Hence the common digit support lies in the intersection of
A−j over j ∈ T. A point u in this intersection satisfies u+T ⊂ A,
so u modulo s stabilizes T. Since 0 ∈ T, only 0 and s are possible.
The original expression at j=0 now gives an affine formula on **all**
starts, including the four witnesses, a contradiction. A proper
initial interval of residues has trivial stabilizer by its unique
left endpoint.

The bound for intervals is exact for a purely local rank argument.
For the binary rotation word d_i = floor((i+1)θ)−floor(iθ) with
irrational 0<θ<1/2, choose any s with 0<{sθ}<θ. All four labels
occur, but an m-block changes only at the m+1 boundaries −jθ modulo
one, j=0,...,m. The two m-blocks therefore have at most 2m+2 values.
Every fixed width has full affine rank on sufficiently many starts,
since the jumps of the individual digit functions at consecutive
boundaries are the independent edge differences of a path. This
example concerns fixed shapes and does not assert π's arithmetic
separation. This count gives no fourth adjacent pair by itself.

In particular for any m in this range either at least m+2 ordinary
m-blocks occur in the observation range, or the bipartite graph of
left and right m-blocks linked by lag s is connected and contains a
cycle. In the latter case each side has m+1 vertices by affine rank.
A component indicator on each side is an affine function of that
side's m digits, and the two indicators agree on all starts. Full
joint affine rank forces them constant, giving connectivity. The
edge count is at least the vertex count, giving the cycle.

For m=2 this yields an adjacent-pair alternative. If there are only
three recurrent adjacent pairs, take L tending to infinity so only
these labels remain. At each clustered lag, either two distinct
adjacent pairs on the left link to the same two on the right in all
four combinations, or the nine possible links occur except for a
perfect matching. Indeed a bipartite graph on 3+3 vertices containing
a cycle but no four-cycle must be a six-cycle with no chord. In
particular some distinct adjacent pairs can be matched on both sides
in two different ways at that very lag.

## Rectangles under the three-pair hypothesis

Write $b_0$ for the original base. Suppose just three adjacent
pairs recur in $\pi$, and fix $L$ after
their eventual onset. **For every sufficiently large $R$**, inside
every fixed interval $[uR,vR]$ with $1\le u<v\le2$, some lag $s$
links two different adjacent pairs to two different adjacent pairs
in all four combinations. Both pairs in each link can be taken from
$[L,L+64R)$. Hence the number of such lags tends to infinity, by
using arbitrarily many disjoint fixed subintervals. The pairs on
the two sides need not be the same. In particular either a fourth
pair recurs or these rectangles occur beyond every cutoff.
The proof also gives a quantitative spacing below.

Relabel the tail by $0,1$ so the markers 1 are isolated. Write
$a=00,b=01,c=10$ for the three labels in this section only.
If eventually all markers have the same parity, group into blocks
of two beginning at the markers' parity. The blocks take values
$a,c$. This is an ordinary base-$b_0^2$ digit stream, where $b_0$
is the original base, possibly after shifting the origin by one.
For the shifted alignment one can equivalently use the digits of
$b_0\pi$ in that base. Equality of two long grouped words would also give equality
of the doubled length words in the original sequence. Applying the four-pair result at half the scale
gives the claimed rectangles after doubling the lag. Take the
starting index of the grouped stream large enough for the tail
and use scale $\lfloor R/2\rfloor$ with an interior target to
allow for rounding. The fixed starting index can be chosen so the
whole grouped window fits after doubling, or the end margin can be
obtained by reducing the scale by a fixed additive constant.

Suppose now that both marker parities recur. Denote the marker
positions after $L$ by $p_1<p_2<\cdots$. There exist fixed $k$
and two positions $p,p'$ at which the distances $d(p),d(p')$
to the $k$th subsequent marker differ by at least two. Indeed if
this fails for every $k$, any two equal-length factors of a tail
starting after its first marker have counts of 1 differing by at
most one. Otherwise, in a length-$l$ factor with $k+1$ ones the
first and last have distance at most $l-1$. In a factor with at
most $k-1$ ones, the marker immediately before it has $k$th next
distance at least $l+1$. Here take $k$ to be one less than the
larger count. A binary word with these balanced counts has at most
$l+1$ factors of length $l$. Two distinct factors of the same
length both admitting both right extensions would give, at their
longest common suffix $w$, both $0w0$ and $1w1$. Thus complexity
increases by at most one per length. This contradicts two-shift
separation on $2l$ starts in the fixed tail. We may choose $p,p'$
beyond $L+2$.

### Comparing the linked pairs

For $s\in[R,2R]$ use starts $i\in[L,L+50R)$ for links of adjacent
pairs. The preceding rank argument works with this shorter window.
Assume $11$ is seen at lag $s$ at an interior start, so both a
preceding and a following start are available. The pair $00$ at
lag $s$ also occurs, since its absence combined with isolation of
the ones would force alternating digits wherever a 00 in the
original sequence would otherwise give two consecutive 1s in
the shifted sequence. If a crossing is missing, the binary digits
are monotone along step $s$ in one direction. Two such lags cannot
have opposite directions by the rotation argument of
[lag clusters](20261229-lag-clusters.md#one-label-with-a-determined-neighbor).
It applies on the common interval of digits $[L,L+50R)$.

Otherwise all four labels occur at lag $s$. If there is no
rectangle, the links form a six-cycle as above. The links $bb,cc$
are present from the $11$ witness and its neighbors. Hence the
missing perfect matching has one of three forms:

* $aa,bc,cb$ absent. Then the joint digit states
  $(d_i,d_{i+s})$ alternate between $00$ and a nonzero state.
  This would confine the original markers to a single parity
  on the starts, excluded for large $R$.
* $ab,bc,ca$ absent. Each joint state $10$ is followed by $01$,
  and every $01$ is preceded by $10$, away from endpoints.
* $ac,ba,cb$ absent. The roles of $10,01$ in the preceding
  statement are reversed.

The last two possibilities match the markers in the two rows in
order. A joint $11$ matches at displacement zero between the rows.
The other marks are matched at displacement $+1$ or $-1$, with the
same sign for all the mismatches at this lag. This is a bijection
in the interior, since the nonzero discrepancies occur in disjoint
adjacent pairs. In particular, if marker $y$ is aligned with $p$
at lag $s=y-p$, then $|d(y)-d(p)|\le1$. All the required matching
positions are in the interior for large $R$ since $p$ and its
$k$th successor are fixed.

A lag with this matching cannot be within **any fixed distance**
of a lag missing a crossing once $R$ is large. Indeed on a common
interior interval of $20R$ starts, the sum of the differences
$d_{i+s}-d_i$ has absolute value at most two by the disjoint
matching. Changing $s$ by at most $D$ changes this sum by at most
$2D$. At a monotone lag this bounds the number of mismatches by
$2+2D$, leaving a proportional interval of agreement, impossible
by two-shift separation. Here $d_i$ denotes the relabeled bit,
whereas $d(y)$ denotes a marker distance.

### From matches to a forbidden short period

Suppose an interval $[z-M,z+M]\subset[R,2R]$ has no rectangle,
with $M$ a fixed positive fraction of $R$. Take an integer center
$z$, rounding inward if needed. For every marker $y$ with
$|y-z|\le 3M/4$ use the two lags $y-p,y-p'$. Both have an
interior $11$ witness. By the fixed-distance observation they
are either both matching or both monotone.

If both are matching, then $d(y)$ is within one of each of the
two fixed distances. It must equal their midpoint $h$, and this
is possible only when the distances differ by exactly two.
The next marker is at distance at most $h$. Therefore the lags
at that next marker are again matching, by the same fixed-distance
observation with $D=h+|p-p'|$. Iterate until leaving the range.
If such a match began with $|y-z|\le M/2$, the markers from
there to $z+3M/4$ would satisfy $p_{j+k}=p_j+h$ for every
successive marker in range. This gives period $h$ on a proportional
interval, impossible. In detail the translated list of markers
agrees with the original after dropping its first $k$ terms, so
the equality holds for all digits after a fixed boundary trim.

Thus for all markers with $|y-z|\le M/2$ both lags are monotone
in the same direction. Put $\Delta=p'-p>0$, interchanging the
anchors if necessary. For $|y-z|\le M/8$ we claim
$$
                   d_y=1\quad\Longrightarrow\quad d_{y+\Delta}=1 .
$$
If 1 propagates forward, use step $y-p$ from $p'$. If it propagates
backward, choose a marker $q$ with $|q-2z|\le M/8$, available by
two-shift separation. From $q$ move back by $y-p$ to
$y'=q-y+p$, a marker within $M/2$ of $z$. Now move back from $q$
by $y'-p'$ to $y+\Delta$. This proves the claim. Each residue
class modulo the fixed $\Delta$ has at most one transition in this
interval, so some proportional subinterval has period $\Delta$,
a final contradiction.

## Quantitative spacing

For a large integer $H$, outside $O(H^2\log^2 H)$ dyadic values of
$R$, the argument works with $M=C R/H$ for a sufficiently large
constant $C$ depending on the fixed witnesses. Here we use
[Anderson’s common multiplier input](20261227-common-multiplier.md#external-input-and-scope).
In the two-parity case only the search for $q$ and the short-period
exclusions with fixed periods $1,h,\Delta$ use intervals comparable
to $M$. The exclusion near a matching lag still uses a proportional
interval. In the grouped case choose fixed $W$ large enough to have
four early occurrences of each binary label and apply the mismatch
argument of lag clusters with $U$ a small multiple of $M$. It uses
only periods through $W$ in grouped digits, which double in the
original base. The graph reduction for this argument still uses
ordinary two-shift separation on proportional intervals.

To see the period bound take $P$ larger than all the required fixed
periods and put $D=\prod_{j=1}^P(b_0^j-1)$. For $R/4\le i\le7R$
a period $p\le P$ on a length-$V$ block gives
$\|Db_0^i\pi\|\le D b_0^{p-V}$. For $V\ge 10R/H$ and $R$ above
the initial cutoff enlarged by a fixed factor, this is at most
$b_0^{-i/H}$. The cutoff loses $O(H\log H)$ dyadic scales,
and the exceptional intervals with their fixed neighbors lose
$O(H^2\log^2 H)$ more. Choose $C$ large enough that even the
shortest required piece has length at least $10R/H$. Thus there
are $\gg_{u,v} H$ distinct rectangle lags in $[uR,vR]$ on these
scales, with constants also allowed to depend on the fixed tail.
