# Complete bipartite families of rectangle lags in π

**Proof sketch.** Use the [shared-rectangle window and notation](20261229-shared-rectangles.md).
Write $P_i=d_i d_{i+1}$ and call four links between two distinct
left and two distinct right labels at a common lag a rectangle.
In a window of $N$ digits put $F=N/n$, with $n$ the first
length for which all contained factors are distinct. For π in a fixed
base and windows starting at $O(N)$, two-shift separation gives
$F\to\infty$ uniformly. Only this input is needed.

## A connected alternative at the fourth-pair threshold

Either four adjacent pairs occur in the window, or there are two
ordered sets $U<V$ of positions in it, both of size
$\gg\log\log F$, with the following property.

* All $|U||V|$ choices $u\in U,v\in V$ give the **same rectangle**
  at lag $v-u$, entirely within the window. The positions in
  $U\cup V$ are pairwise nonconsecutive. One of the four links
  is always witnessed at the actual positions $u,v$ themselves.
  At least one other link is witnessed simultaneously for every
  choice at $u+h,v+h$ for one fixed nonzero $h$.
* After retaining $\gg(\log\log F)^{1/3}$ positions on each side
  one can make all these cross differences distinct.

In particular, unless four pairs recur in π, the conclusion holds on
every sufficiently late proportional window. This strengthens the
existence of many lags sharing one right extension by exhibiting a
complete bipartite graph on **actual positions**. It does not give a
fixed recurrent rectangle lag.

For the proof, the graph of a walk using at most three adjacent
pairs throughout the window must have two vertices with both crossings
and one loop. Otherwise, up to three transient edges, the walk consists of
at most two periodic pieces of period at most three. This follows by
splitting into strongly connected components, since any component
with branching needs one more edge than vertices. It would contradict
$n=o(N)$. Code the digits as 0 and 1 with 1 isolated, and name
the adjacent pairs $a=00,b=01,c=10$.

As in the shared-rectangle argument there are $M\gg F$ distinct
length-$j$ pasts of pair labels, each followed both by $a$ and
by $b$. Indeed the prefix tree of the $N-n$ distinct length-$n$
pair words has $N-n-1$ total branching excess over fewer than $n+1$
levels. Only a split at depth zero can use any other two children.
Retain one common initial pair on at least a third of these pasts.
The **first differing pair** of any two surviving pasts is therefore
always $a$ against $b$, since its first digit is fixed by the
previous pair.

Take the first still varying coordinate, reserve one row in the
smaller class, and continue with the larger class. This yields
$\gg\log F$ rows indexed by $i$ with strictly increasing
pivot coordinates $h_i<0$ measured relative to their continuation.
Pass to a fixed orientation $A,A'$ of $a,b$, so row $i$ has
$A'$ at $h_i$ and every later row has $A$ there. Color an
edge $i<j$ by row $i$'s label at $h_j$. Greedy three-color
Ramsey selection gives $\gg\log\log F$ rows with constant color
$C$. Indeed retain a vertex and its largest later color class
repeatedly, then pigeonhole the retained colors.

Reserve an initial pivot $h_0$, split the remaining rows into two
large groups in order, and leave one pivot $h_*$ strictly between
them. For every earlier row $i$ and later row $j$, choose their
continuations according to the same rule across the groups.

* If $C=A$, choose $A'$ for both groups. The four shifts
  $0,h_0,h_i,h_j$ yield $A'A',AA,A'A,AA'$, respectively.
* If $C\ne A$, choose $A$ for the first group and $A'$
  for the second. The shifts $0,h_0,h_*,h_j$ yield
  $AA',AA,CA,CA'$, respectively.

Pick one actual realization per row. The continuation positions
are distinct since they determine the past. Split the two position
sets at a median of their union, retaining at least half of one
set below it and half of the other above it, up to rounding.
If necessary transpose the rectangle. Drop the endpoints nearest
the split and thin within each set to avoid neighboring positions.
Finally a greedy selection alternating sides gives distinct positive
differences among $k$ retained positions by excluding $O(k^3)$
candidates at each step, excluding also midpoints of old points.
This proves the distinctness assertion.

## A much larger complete graph when a repeated link is hard to find

Suppose, more specifically, there is no lag in the window where a
rectangle has all four links occurring at least $q$ times each.
For $1\le q\le cF$ with a small absolute $c$, the three-pair case
then gives a set $V$ of $\gg F/q$ pairwise nonconsecutive positions
such that **every** positive difference in $V-V$ realizes the
rectangle $\{a,b\}\times\{a,b\}$ inside the window.
There are distinct negative shifts $h_v$ for $v\in V$ and one
additional common shift $h_0$, with
$$
 P_v=A',\qquad P_{v+h_0}=A,\qquad
 P_{u+h_v}=\begin{cases}A'&u=v,\\ A&u\ne v\end{cases}
                      \quad(u,v\in V).
$$
Thus one actual matrix witnesses all the rectangles. In particular
taking $q$ of order $\sqrt F$ gives either a rectangle of
multiplicity $\gg\sqrt F$ or this complete graph of size
$\gg\sqrt F$.

Use the same $M\gg F$ pasts with common first pair. At any coordinate
two labels occurring in at least $q$ rows each would, with the two
continuations, supply the excluded rectangle. Hence fewer than $2q$
rows disagree with the majority at that coordinate. All but at most
one row have a first disagreement with the coordinatewise majority.
At that coordinate both the majority and the discrepant label are
among $a,b$. Indeed the preceding label for that row agrees with
the preceding majority, and some row realizes both successive
majorities since $M>4q$. Thus the first digit agrees at the pivot.
Pigeonhole the orientation $A,A'$. For each remaining row point
to all other rows differing from the majority at its pivot. Outdegree
is below $2q$, so an independent set of size $\gg M/q$ exists
by greedy minimum-degree deletion in the undirected graph. Its
pivots are distinct. Reserve one pivot for $h_0$, use continuation
$A'$ on every remaining row and thin to nonconsecutive positions.
This proves the display. Without any three-pair hypothesis the same
minority argument still gives the diagonal pattern with two arbitrary
left labels and two common right extensions, by pigeonholing the
types. Here use $q\le c_b F$ for sufficiently small $c_b$.
After fixing common continuations by pigeonhole and a common first
label there are still $\gg_b F$ pasts. Fewer than $(b^2-1)q$ rows
disagree with the majority at any coordinate. Coincidence with a right extension is what supplies the clique.
