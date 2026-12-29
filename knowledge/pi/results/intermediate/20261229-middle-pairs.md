# The two progressions with the loop in the middle

**Label** — `proof sketch`. Suppose the tail has exactly the three labels
$A=00$, $B=01$, $C=10$, with isolated markers $1$. A switch is
the start of an odd gap between consecutive markers. We work inside
any finite interval of the tail, using only switches with both markers
in the interval.

For every odd $D\ge3$ there is a constant $K(D)$ with the following
alternative.

* There are markers $p<q$ with odd $q-p>D$ giving $CAB$ at step
  $(q-p-1)/2$ and $BAC$ at step $(q-p+1)/2$, with the same middle
  start.
* There are at most $K(D)$ switches. Between the first and last
  switches there are at most $K(D)$ occurrences of $A$.

Allow one digit of margin on either side for the outer pairs.
Indeed the common middle start is $h=(p+q-1)/2$. The starts of
$CAB$ are $p,h,q-1$ and those of $BAC$ are $p-1,h,q$. Both work
precisely when $h,h+1$ are vacant. Conversely either ordering has
this form. Each switch gives the two orderings immediately, regardless
of its size.

Thus **both marker parities recur if and only if both orderings occur
at unbounded steps after every cutoff**. There is also a fixed-step
consequence. If only finitely many steps recur for one ordering,
then for some fixed $K$, the distance across any $K+1$ successive
switches tends to infinity along the tail. Indeed in any fixed
length window sufficiently far out there are no successes above the
fixed threshold $D$. Take $K=K(D)+1$ since $K+1$ successive
switch starts in the window give at least $K$ complete switches.
There is **no recurrent fixed step** precisely when
the lengths of odd consecutive gaps tend to infinity, allowing a
finite list. Every opposite-parity pair contains a switch of no
greater length, and conversely every switch works. Both parities
can still recur, as for isolated markers at the squares starting
with $2^2$.

For the actual digits of $\pi$ in any fixed base with this three-pair
tail, if the first
alternative fails, the span of all switches in a subinterval of
$[N,2N)$ is $o_D(N)$ uniformly. Otherwise a proportional length
piece avoids $A$ and has period two, contradicting
[interval rank](20261227-interval-rank.md) with offsets $0,1,2$.
In particular two switches a fixed positive fraction of $N$ apart
force steps tending to infinity between their outer markers.
This does not force both marker parities for $\pi$.

## Bounding vacant pairs by switches

Assume the first alternative fails. Every switch has gap at most $D$.
Write $S$ for the set of switches, $n=|S|\ge2$, and $u,v$ for its
extremes. Every real point of $[u,v]$ is within $2D+1$ of a marker.
In fact, from any marker $x$ and $a=u$ or $v$ take an endpoint $y$
of the switch at $a$ of parity opposite to $x$. One can find a marker
within $D$ of $(x+a)/2$. For $|x-y|\le D$ use $x$, and otherwise
use a marker within $1/2$ of $(x+y)/2$. Repeatedly averaging with
$u,v$ starting at $u$ generates all dyadic subdivisions, with error
at most $2D$ by summing a geometric series.

Consider consecutive switches $a<c$, and let $b$ be the marker
ending the odd gap at $c$. The endpoints $a,b$ have the same
parity. All markers in $(a,b)$ have the other parity, that of
$c$. We show that only $O_D(1)$ positions of this other parity
can be vacant there.

Choose $k$ with $2^k>4D+10$. Suppose a vacant position $x$ of
the other parity is at distance greater than $R=2D+5$ from
every point of the grid
$$
           a+j(b-a)/2^k,\qquad 0\le j\le 2^k .
$$
At a vacancy $w$ of that parity well inside $(a,b)$ both $w-1$
and $w+1$ are also vacant. Reflecting either vacant pair about
its own center, an endpoint marker $z=a$ or $b$ forces vacancies
at $2w-1-z$ and $2w+1-z$ whenever these lie inside and have
distance greater than $D$ from $z$.

Put $t_i=a+(2^i(x-a)\bmod(b-a))$ for $0\le i\le k$.
The grid exclusion gives distance greater than $2^i R$ from
both endpoints. At each step choose $z$ so that
$t_{i+1}=2t_i-z$. The reflection rule shows inductively that
all $2^i$ positions from $t_i-(2^i-1)$ to $t_i+(2^i-1)$
in steps of two are vacant. The margins ensure the rule always
applies and the entire last interval is inside $[a,c]$ since
$b-c\le D$. Its intervening positions are vacant by parity.
This contradicts the marker distance bound. There are only
$O_D(1)$ integer positions near the grid, as required.

Every $A$ starting in $[a,c)$ contains one of these vacancies.
Summing over consecutive switches proves
$$
          |\{h\in[u,v]:P_h=A\}|\ll_D n,\qquad P_h=d_hd_{h+1}.
$$

## Reflections and the number of switches

Keep the more populous coordinate half of $[u,v]$ and its
switches $T$. Orient that half on the left, so
$u\le 2x-y\le v$ for $x>y$ in $T$. In case the right half
was chosen, use the reversed coordinate $-x$ throughout this
count. A switch is still represented by its original start,
with the other endpoint and its vacant pair now on its left.

We have
$$
                  |\{2x-y:x>y,\ x,y\in T\}|\ll_D n .
$$
Indeed pairs within $3D+6$ give only $O_D(n)$ values. For each
other pair reflect the two marker endpoints at $y$ in the
center of the vacant pair next to $x$. In the forward orientation
the images are $2x+3-y$ and $2x+3-y-g_y$, where $g_y$ is the
odd gap. Both must be vacant by absence of the first alternative
if inside $[u,v]$. If either falls outside, $2x-y$ is within
$D+3$ of a boundary. Otherwise these two vacancies of opposite
parities force a vacant pair between them, since without one
the intervening digits alternate. Each value is thus within
$D+3$ of a boundary or an $A$. The reversed orientation just
changes the signs of the bounded corrections.

Suppose $n$ tends to infinity. Split $T$ in increasing order
into three nearly equal sets $Y,U,Z$. With $X=U\cup Z$ the
bound on $2x-y$ gives $|X-X|\ll_D n$. In detail, fix a
representation $s=x-x'$ for each difference. The map
$(s,y)\mapsto(2x-y,2x'-y)$ is injective for $y\in Y$.
Choose $E\subset U$ of size $\gg_D n$ with common odd gap $g$
and common residue modulo $D+1$. It contains no nonconstant
three-term progression. For switches $p,p+r,p+2r$ in original
order, $p$ and $p+2r+g$ would give a successful pair since
the midpoint lies in the central odd gap and $r>D$.

Build a tripartite graph by inserting the triangles
$$
                 (2z,\ 2z-e,\ 2z-2e),\qquad z\in Z,\ e\in E .
$$
There are $O_D(n)$ vertices by the two difference bounds, and
$\gg_D n^2$ edge-disjoint triangles since any two coordinates
recover $z,e$. No other triangles exist. Their edge differences
would give $e_1+e_2=2e_3$ in $E$, forcing equality. This
contradicts triangle removal, proving $n=O_D(1)$.

For completeness the needed graph fact follows by partitioning
the three vertex classes into boundedly many cells. For any
$\eta>0$, except on pairs of cells of total weight at most
$\eta m^2$ (weight is the product of sizes and $m$ the vertex
count), all subcells of relative size at least $\eta$ on each
side have edge density within $\eta$ of the cell-pair density.
Indeed start with the classes, choose one witnessing rectangle
for each irregular pair and split every cell by its chosen
witnessing subsets. The sum of weighted
squared densities over cross-class cell pairs increases by
at least $\eta^5 m^2$ per round by variance on the witnessing
rectangles. The sum is bounded by $m^2$ and each round increases
the cell count $t$ to at most $t2^t$. Delete edges on irregular
pairs, on pairs of density below $3\eta$, and incident to cells
smaller than $\eta m/t$ in the final partition. This costs at
most $5\eta m^2$ edges. If a triangle survives, in its first
cell all but at most a $2\eta$ fraction of vertices have at
least a $2\eta$ fraction of neighbors in each other cell.
The density between those neighborhoods is at least $2\eta$.
Thus there were $\gg_\eta m^3$ triangles for $\eta<1/4$.
Choosing $\eta$ small relative to the edge-disjoint triangle
count divided by $m^2$ gives the contradiction.
