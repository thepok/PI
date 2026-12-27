# When a fourth adjacent pair forces a whole block of rank

**Label** — `proof sketch`. Arithmetic inputs are the [interval-rank](20261227-interval-rank.md)
and [common-multiplier](20261227-common-multiplier.md) estimates for
$\pi$ in a fixed base $b$, with their respective hypotheses. No local
formalization or priority claim.

On starts $I=[A,B)$ let $Q_k(I)$ be the real rank of
$$
  1,\quad d_{n+j},\ d_{n+j}^2\ (0\le j<k),\quad
  d_{n+j}d_{n+j+1}\ (0\le j<k-1).
$$
Take $k\ge2$ and let $J=[a,c)\subset I$ have full length-$k$ affine
rank $k+1$. Suppose only three adjacent pairs occur at starts in
$[a,c+k-2)$. If **any** other pair occurs in $[A+k-2,B)$, then
$$
                        Q_k(I)\ge 2k. \tag{1}
$$
This is the maximum possible on a binary alphabet.

Indeed the three points are noncollinear by affine rank. Choose a
quadratic $P$ vanishing on them and nonzero on the first new pair to
the right, or the last to the left. One may multiply two barycentric
coordinates nonzero at that point. A single quadratic part also works for every triple.
From $(x+\sqrt[3]2\,y)^2$ subtract its affine interpolant on the
triple. At any other digit point the residual is a polynomial of
degree at most two in $\sqrt[3]2$ with rational coefficients. It
is nonzero since otherwise every quadratic would interpolate there,
contrary to the barycentric construction.

Set $z_t=P(d_t,d_{t+1})$ and let
$s$ be that first or last start. The $k-1$ columns $z_{n+j}$ vanish
on $J$. On rows $n=s-i$, $0\le i<k-1$, they form a triangular matrix
with diagonal $z_s\ne0$, since the preceding or following $k-2$
values vanish. All rows are in $I$ by the inner margin and $|J|>k$.
This proves (1). For a departure anywhere in $[A,B+k-2)$ the same
proof adds at least $\min(k-1,s-A+1,B+k-2-s)$ columns by keeping only
indices $i,j$ with $s-i,s-j\in I$.

Consequently, if four pairs occur in the inner interval and $Q_k(I)<2k$,
then every such $J$ sees at least four pairs on its extended range.
For $\pi$ this includes every $J$ of length $\ge k+\epsilon N$ in
$I\subset[0,CN)$ for large $N$ and fixed $C,\epsilon>0$. Alternatively
take $I=[\lceil N/\sqrt X\rceil,N)$, $X$ sufficiently large and
$2\le k\le N/X$. The common-multiplier estimate gives
$\gg G(X)$ disjoint $24U$ intervals $J$ with this span and $U\ge k$,
where $G(X)=(\log X)^{3/2}/\log\log X$. Keep every other interval so
their extensions are disjoint and inside $I$, dropping the last if
necessary. Thus the fourth most frequent adjacent pair on $I$ has
count $\gg_b G(X)$ by pigeonholing. A sparse fourth pair in the inner
interval forces the full gain (1) instead.

There is a tail consequence using only interval rank. If four pairs
recur, then either the fourth largest count on $[N,(1+h)N)$ tends
to infinity for every fixed $h>0$, or for some fixed $\lambda>0$
and arbitrarily large $t$ one has
$$
 Q_k([\lfloor t/2\rfloor,2t))\ge 2k,\qquad k=\lfloor\lambda t\rfloor .
$$
Indeed failure of the count conclusion gives arbitrarily late
proportional intervals with only boundedly many starts outside three
pairs, since $b$ is fixed. Pass to a common triple and take a longest
gap, giving $[M,(1+\eta)M)$ with only this triple for a fixed $\eta>0$.
Let $t<M$ be the last start outside the triple. Then $t\to\infty$
and the next $\lfloor\eta t\rfloor$ starts stay inside it. Use (1)
with $J=[t+1,t+1+2k)$ and $0<\lambda<\min(1/4,\eta/4)$.

## Exactly one extra dimension

Put $R_k=Q_k([k,5k))$ as in the [polynomial-features note](20261227-polynomial-features.md).
For $\pi$, $R_k\le k+2$ eventually **if and only if** its digit tail
has one of the following descriptions.

* Two digits with one loop forbidden. Then $R_k=k+1$ eventually.
* Three digits in a strongly connected directed graph of four edges.
* Two digits with every run of one specified digit of length exactly two.

In the last two cases $R_k=k+2$ eventually. These alternatives leave
the existence of four recurrent adjacent pairs open.

Here are details. Every interval of length $\gg k$ among the first
$6k$ digits excludes every bounded period for large $k$, by affine
rank. In particular any walk on such an interval has a strongly
connected component with internal branching. Otherwise it consists of
boundedly many periodic pieces and transitions, since $b$ is fixed.

Assume $R_k\le k+2$. By the strict extension argument of the
polynomial-features note, two consecutive offsets give rank $\le4$
and three consecutive offsets rank $\le5$. Consider the directed
edges $(d_n,d_{n+1})$ on $[k,5k)$. There are at most four. Indeed
five points without four collinear have quadratic rank five. To
isolate any one point, partition the other four into two pairs whose
lines avoid it, possible since each line through it contains at most
two others, and multiply their equations. If four are collinear then
at most one point lies off that line, since restriction to the line
has rank three and the line equation times affine functions separates
any two outside points.

A vertical line with only one off-line edge has at most two possible
origins, hence at most three destinations including the last digit.
Reverse time for a horizontal line. Otherwise the line gives an
injective affine map $T$. A branching component must have an exceptional
edge $u\to v$ and an internal edge $u\to T(u)$. Return paths from
$T(u)$ and $v$ to $u$ use only $T$ up to first return. Hence both
endpoints of the exception lie in one $T$-cycle, of size at most two
by real monotonicity of $T^2$. The walk stays on that cycle in both
directions by injectivity. This precludes four collinear edges.

On the core $[2k,4k)$ there are at least three edges. If exactly
three, branching uses them all and gives the first description. If
four, they exhaust the larger interval's edges. A branching component
on three vertices then uses all four edges. One on two vertices also
uses all four, since a single external edge could only occur at an
end of the larger walk.

In the latter binary case rescale the digits to $0,1$. On triples
$(x,y,z)$ starting in $[k,5k-1)$ the columns
$1,x,y,z,xy,yz$ supply arbitrary affine functions of $(x,z)$ separately
on the two slices $y=0,1$. Both coordinates take both values in
each slice by the four core edges. Rank $\le5$ makes one slice have
rank two, hence $x=z$ or $x+z=1$. The first is impossible since a
double of the middle symbol in the core must eventually end within
the larger interval. The second says that each occurrence of this
symbol in the core has exactly one matching neighbor.

Each description forces its whole edge set on every subinterval of
the core of length $\gg k$. Removing an edge from either of the first
two graphs destroys all internal branching (a binary branching
component already takes three edges and connection to a third vertex
needs two more). In the last case a missing edge forces constant
digits or period three away from the endpoints. Thus consecutive
cores agree by overlap. Opposite choices of doubled symbol on an
overlap would force period four. The descriptions therefore hold
coherently on a tail.

Conversely the three-edge case follows by affine interpolation.
On the three-vertex graph the first edge indicators span at most four
dimensions. Each successive edge adds at most one, since its three
outgoing sums are the preceding edge's incoming sums. These indicators
span the listed features. In the last case normalize the doubled
symbol to $1$, and write $e_i=d_id_{i+1}$ after normalization. Then
$d_i=e_{i-1}+e_i$, so $k+1$ edge columns and the constant suffice.
The four-edge lower bounds in the last two cases follow from the
[four-pair criterion](20261227-polynomial-features.md) since every
long proportional interval sees all four edges.
