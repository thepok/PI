# The complexity cost of repeated sums with two specified return gaps

**Label — proof sketch** under the interpolation input of
[asymmetric jets](20261229-asymmetric-jets.md). Fix any integer base
$b\ge2$ and let $z=\pi$ or $1/\pi$. Fractional digits are indexed
from zero. Use ordinary length-$n$ factors, or identify them up to
invertible real affine changes of digit values. The latter is the
stronger version. Let $p_I(n)$ count classes wholly inside $I$ and
$p(n)$ count all classes, even those occurring just once.

Use the dyadic band $I=[P,2P)$, $P=2^j$. Mark the positions at which
the digit differs from the preceding digit, keeping both digits
inside $I$. If there are just three recurrent pairs there is another
choice. The tail has one loop letter and one isolated letter, by
strong connectivity and irrationality. In that case one may mark
just the isolated letters in all sufficiently late bands.

Omit the first mark in $I$. For each remaining mark $x$, let $g_x$
be the distance back to its predecessor, including the omitted mark
as a possible predecessor. Use only remaining marks in all sums below.
Define
$$
 r(x,y)=\#\{(u,v): u+v=x+y,\ g_u=g_x,\ g_v=g_y\},
 \qquad
 E_j=P^{-2}\sum_{x,y}g_xg_y\log_2 r(x,y).
$$
Empty sums are zero. Ordered pairs allow the diagonal. Thus $E_j$
measures the logarithm of the ambiguity of a sum when the two
preceding return lengths are also known. The weights come from
choosing two independent positions in the band and moving each
forward to the next mark, ignoring incomplete end gaps.

## Two statements

For large integers $h$, outside $O(h^2\log h)$ bands one has
$$
 \sum_{\substack{n\text{ dyadic}\\32\lceil P/h\rceil\le n\le P/4}}
                  \frac{n}{p_I(n)}\ll 1+E_j .                 \tag{1}
$$
In particular a band with $E_j=O(1)$ has
$p_I(n)\gg n\log h$ for at least half the displayed lengths.
Conversely if every displayed ratio $p_I(n)/n$ is at most $K$,
the weighted geometric mean of the representation counts, including
the unused weight at multiplicity one, is at least
$c h^{c'/K}$ with absolute positive constants. These statements also
hold with **both** the preceding and the following gap required to
agree at each mark in $r$, omitting the end marks where needed.

For a statement across bands, suppose
$$
                     \sum_{j\le J} E_j=O(J).                  \tag{2}
$$
Then for each $\delta>0$ the lower logarithmic density of the lengths
$n$ satisfying
$$
                     p(n)\ge c_\delta n\log\log n             \tag{3}
$$
is at least $1-\delta$. One may restrict to the **prefix** of length
$\lceil n\sqrt[3]{\log_2 n}\rceil$, reducing the constant. More
precisely, one can use just one of the tested bands in that prefix.
No bound (2) is assumed in (1), and no unconditional rate of
superlinear growth or fourth adjacent pair is claimed.

This differs from [word cubes](20261229-word-cubes.md). The bounded
sum-multiplicity hypothesis there gives a faster rate where it applies.
Here ordinary sums may have high multiplicity for almost every pair.
The proof bounds the number of length scales at which two marks can
exchange positions with another representation. The tradeoff (1) uses no multiplicity
cap or sparsity assumption. Bounded $E_j$ does imply some sparsity
when labelling by the preceding gap alone. Indeed if there are $F$
remaining marks, at least $F/2$ have gap $\le2P/F$. Their ordered
pairs fall into $O(P^3/F^2)$ classes given by the sum and the two
gaps. Applying convexity of $t\log_2 t$ to these class sizes,
using $g_xg_y\ge1$, yields
$$
 E_j\gg (F/P)^2\max(0,\log_2(F^4/(C P^3)))
$$
for an absolute $C$. Thus $E_j=O(1)$ implies $F=O(P/\sqrt j)$,
by considering $F\ge P^{7/8}$ and its complement.


### What the finer labels require across bands

For the version labelled by both preceding and following gaps,
let $F$ be the number of eligible marks (after omitting the end
marks). Both families of gaps sum to at most $P$. At least $F/2$
marks have both gaps at most $4P/F$ by the union bound. The ordered
pairs of these marks occupy at most
$2P(4P/F)^4=512P^5/F^4$ classes, specified by their sum and four
gap lengths. If a selected class has size $k$, each of its selected
pairs has multiplicity at least $k$ in the full class and weight
at least one. Convexity of $k\log_2 k$ gives
$$
 E_j\ge\frac{F^2}{4P^2}\max\left(0,\log_2\frac{F^6}{2048P^5}\right).
$$
Interpret the bound as zero for $F=0$. It also holds with the
coarser labels, since forgetting labels cannot reduce multiplicity
on the eligible pairs. If $F\ge P^{11/12}$ and $j\ge44$, the
logarithm is at least $j/4$; otherwise $j(F/P)^2\le j2^{-j/6}$.
Thus $E_j=O(1)$ implies $F=O(P/\sqrt j)$ even with both labels.

Write $\delta_j=F_j/2^j$. The average hypothesis (2) requires
$$
    \sum_{j\le J}j\delta_j^2=O(J),\qquad
    \sum_{j\le J}\delta_j=O(\sqrt J).
$$
For the second bound, partition the index $j$ into dyadic ranges:
on $[T,2T)$ the first bound gives $\sum\delta_j^2=O(1)$,
so Cauchy--Schwarz gives $O(\sqrt T)$, and sum geometrically.
In particular among $J/2\le j\le J$ only $O(1)$ bands can have
$\delta_j$ above any fixed positive threshold. Also the reciprocal
sum of all marked positions through $X$ is $O(\sqrt{\log X})$,
since each mark in $[2^j,2^{j+1})$ has reciprocal at most $2^{-j}$;
the omitted endpoints cost a summable error.

This cautions against trying to establish (2) unconditionally for
the change-position marking: a normal base-$b$ expansion would
have $\delta_j\to1-1/b$ and therefore $E_j\gg j$, contradicting
(2). The bound is a useful diagnostic in a sparse-tail alternative,
not a new fact about the density of changes in $\pi$ or $1/\pi$.
No new digit or pair recurrence is proved.

Research funded by Marcel Richter (thepok).

## From equal words to a change of representation

Put $U=\lceil P/h\rceil$. For affine matches inside $I$ at any
lag $1\le d\le P/4$ we may require
$$
                    \text{match length}\ \le 2d+U .           \tag{4}
$$
Indeed use the affine multiplier and independent-cofactor estimates of
[average matches](20261229-average-matches.md#uniform-restriction-on-matches)
for both streams. For $d\le P/h$ take parameter $D=8h$.
For $2^iP/h<d\le 2^{i+1}P/h$, $i\ge0$, take
$D=\max(D_0,\lceil 8h/2^i\rceil)$ with $D_0$ a sufficiently
large fixed constant. A match violating (4) would give a written
denominator $Q=c b^t$, $P\le\log_b Q\le3P$, $\log_b c\le d+3$,
with $\|Qz\|\le b^{3-2d-U}$. Here
$3P/D\le 3(d+U)/8$. Thus $\|Qz\|\le Q^{-\log_Q c-1/D}$ for
large $U$. When $D>D_0$, the quantity $D\log_Q c$ is at
most 32 for large $U$, independently of $D_0$. Choose $D_0$
above the threshold for this fixed cofactor range. Use the common exceptional set for $\pi$ and the
rounding in steps of $1/(2D)$ for the reciprocal as in the
linked proof. When $D=D_0$, use instead the older
[full cofactor range](20261228-mask-bases.md#exceptional-scales-with-independent-cofactors)
for $\pi$ and (1) of [reciprocal jets](20261229-reciprocal-jets.md)
for $1/\pi$, both at $2D_0$ with the exponent rounded upward
in steps of $1/(2D_0)$. These applications cost $O(1)$ bands.
The costs sum to $O(h^2\log h)$ for the two streams
together. Discard initial bands to make $U$ sufficiently large.

Every constant run has length at most $U+3$ by (4) at lag one.
Each gap and each end margin for marks is therefore at most $U+5$.
For isolated-letter marking, (4) at lag two also excludes an
alternating word of length $U+7$. Every tested word thus contains
the loop and both letters, so any affine match preserves the marks.
In the change-position case preservation holds for any two adjacent
letters internal to a match.

Fix a tested $n$ and two distinct starts $i<j'$ of equivalent words
inside $I$, with $d=j'-i$. Thus $d\ge(n-U)/2$ by (4) or by
$d>P/4$. For every choice of marks
$$
               x=i+a,\quad y=j'+b',\qquad
       a\in[n/8,n/4),\qquad b'\in[n/2,5n/8)
$$
there is an exchange
$$
                 (x,y)\ \longrightarrow\ (u,v)=(y-d,x+d).     \tag{5}
$$
The two labels are **interchanged**, $g_u=g_y$ and $g_v=g_x$.
This also holds for labels keeping both gaps at each mark, since
the four marks are well inside the two matching words. The sum is unchanged and
$n/4<u-x<n/2$. Weight an edge by $g_xg_y=g_ug_v$.

At any one length each vertex $(x,y)$ has at most one outgoing
edge and at most one incoming edge, counting a given edge just once.
For two outgoing constructions, their first starts differ by
less than $n/8$ and their lags by less than $n/4$. If the lags
differ, the common source overlap of length $>7n/8$ gives an affine
match between the two targets at their lag difference, contradicting
(4). The same proof for incoming constructions uses the interchanged
offset intervals. Given an edge its lag is fixed and there are at
most $n$ choices of the first start.

For each pair of matching starts the gap weights of the available
$x$ sum to at least $n/8-2(U+5)\gg n$, by telescoping, and likewise
for $y$. Large $U$ is ensured by discarding initial bands. Put
$M=P-n+1$. There are at least $(M^2/p_I(n)-M)/2$ unordered pairs
of distinct matching starts. Thus the total edge weight at this
length is at least
$$
                      cP^2n/p_I(n)-O(Pn).                    \tag{6}
$$

## How often a sum can pay for such an edge

Fix a sum and the **unordered multiset** of its two gap labels,
and let $R$ be the number of ordered vertices with those data.
Every vertex has the same weight. By interchanging the two entries,
$R=r(x,y)$ for identical labels and $R=2r(x,y)$ otherwise.
Identify the vertices by the first coordinate, since the sum fixes
the second. The total number of edges in this class over all the
tested dyadic lengths is at most $8R\log_2 R$.

Indeed translate the dyadic grid by one uniform random integer
modulo the largest tested length, using the same translation at all
levels. An edge at length $n$ has probability at least $1/2$ of
staying inside a single cell of length $n$. Its endpoints then
belong to different subcells of length $n/4$. Charge it to an
endpoint whose subcell contains at most half the parent count.
A given vertex pays at most twice per length, and in each parity
of $\log_2 n$ it can pay at no more than $\log_2 R$ lengths
because the counts at least double going up. Take expectations.
The same reasoning applies to classes refined by the following gaps.

Summing with the common weights gives an upper bound
$8P^2(1+E_j)$ since $\sum_x g_x\le P$.
In (6) the errors sum to $O(P^2)$ by the geometric series. This
proves (1).

## Passing to ordinary lengths

Take $h=\lfloor J^{1/6}/4\rfloor$. For each good $j\le J$ restrict
(1) to $j-\lfloor\log_2(h/64)\rfloor\le m\le j-2$, $n=2^m$.
Ignore $m<\sqrt J$ for the moment. Then $2P\le2^m m^{1/3}$.
The omitted low indices and
the last $O(\log J)$ indices account for $o(J/\log J)$ dyadic
lengths. Each remaining $m$ is tested for $\gg\log J$ indices $j$
before excluding bad bands. At most $O(h^2\log h)$ bands were
excluded, each costing $O(\log J)$ if we cap each ratio $n/p_I(n)$
at one. By (2) the sum of all the capped costs is $O(J)$.
Consequently for all but at most $\delta J+o(J)$ indices $m$
some tested band in the prefix has $p_I(2^m)\gg_\delta 2^m\log J$.

For $2^m\le n<2^{m+1}$, the classes of length $2^m$ extend
injectively to distinct classes of length $n$ after discarding
at most $2^m$ starts at the end of the band. The prefix only grows.
Use $J=\lfloor\log_2 X\rfloor$ and give each full dyadic range
its reciprocal-length weight $\log 2+o(1)$ to obtain (3).

## A comparison with high multiplicity for typical ordinary sums

Here is a three-pair binary control on which the new hypothesis
holds despite many disjoint configurations of arbitrarily high fixed
multiplicity. For each sufficiently large $j$ put $r=j$, and
$V=\lfloor(P-P/r^2)/(r\sum_{k=r}^{2r-1} k)\rfloor$. Start with a marker
at $P$. For each $k=r,\ldots,2r-1$ in turn append $r$ consecutive
gaps of length $kV$. The final mark is before $2P-1$. Fill other
places by zeros. The gaps diverge, and exactly three pairs recur.

Use isolated-letter marking. With prescribed gap labels $kV,lV$
the two coordinates each range along one progression of $r$ points.
At fixed sum the count is at most $1+\gcd(k,l)$, by the primitive
step $l/\gcd(k,l)$ in the first index. Each group has total gap
weight $O(P/r)$. Hence $E_j=O(1)$ since
$$
 \sum_{k,l=r}^{2r-1}\log_2(1+\gcd(k,l))
 \le r^2+\sum_{d=2}^{2r}\log_2 d\,(2r/d)^2=O(r^2).
$$
But ordinary sums take only $O(r^3)$ values on $r^4$ ordered
pairs, all positions lying on the same grid. All but $O(r^{-1/2})$
of the pairs therefore have at least $\sqrt r$ representations.
The same holds in gap weight up to a constant in the exceptional
fraction. In each progression, symmetric pairs about its center
give disjoint configurations of any fixed number of representations,
using a positive fraction of its markers. Thus the few-disjoint-
configurations premise of word cubes fails too.

This example distinguishes the sum hypotheses. Each sufficiently
long word on the band containing a change between consecutive gap
lengths locates that change uniquely, so long repetitions need not
be the cause of the many ordinary sums. No arithmetic input for
the comparison is claimed.
