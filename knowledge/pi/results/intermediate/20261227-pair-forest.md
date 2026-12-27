# Joint pair-mask discrepancy from all common suffixes

**Label** — `proof sketch`. Keep the notation of
[the circle of translations](20261227-mask-translations.md#a-circle-of-translations-through-two-actual-pairs).
The fractional digits $d_n$ start at zero,
$Z_i=(x_i,(X_{ab,i})_{ab})$ with $x_i=\{10^i\pi\}$ and
$X_{ab,i}$ the decimal stream indicating occurrences of $ab$ from $i$.
Fix $\eta>0$. Sample $m$ in any interval of $M\ge10^{\eta i}$
consecutive integers. Put
$$
 \rho=\min(1,\eta)/8,\quad L=\lfloor\rho i\rfloor,\quad
 H=\lfloor\rho i/80000\rfloor,\quad D=\lceil\log_{10}(1000H)\rceil .
$$
Take $i$ sufficiently large. We use the cited Darling estimate to
ensure at least one branch. All the additional branches are tested
directly on the digits.

## Counting independent directions

For each digit $b$, form a graph on the ten pair labels $ab$ with
second digit $b$. Join $ab$ to $a'b$ for $a\ne a'$ whenever two starts
in $[i+\lfloor L/5\rfloor,i+L)$ have digits $a,a'$ followed by the
same $D$ digits beginning with $b$. Choose a spanning forest in each
graph and root each tree arbitrarily. Let $r_i$ be the total number
of forest edges, equivalently $100$ minus the total number of components
including isolated vertices.

Call an integral frequency $h$ bad if $\|h\|_\infty\le H$ and
$\|h\cdot Z_i\|\le10^{-3\rho i}$. Let $W_i\subseteq\mathbb R^{101}$
be the common kernel of the bad rows and $t_i=\dim W_i$.
A pair label is active when its coordinate is nonzero on some
vector of $W_i$. Denote their set by $F_i$, and let $E_i$ be the set
of all pairs at starts in $[i,i+\lceil3\rho i\rceil)$. Then
$$
 1\le r_i\le t_i\le90,\qquad
 |E_i|\ge|F_i|\ge t_i+
 \left\lceil\frac{1+\sqrt{1+4t_i}}2\right\rceil. \tag{1}
$$
For **every** choice of the rooted forests the $r_i$ nonroot labels
give **joint** box discrepancy $O_\eta(1/i)$ against independent
uniform circle coordinates for the corresponding $mX_{ab,i}$.
The same holds for some set of $t_i$ labels. The labels can depend
on $i$.

For the forests there is also a conditional first-digit statement.
Prescribe all $r_i$ first digits and impose an arbitrary box on pair
labels that are isolated vertices. The fraction satisfying both is
$10^{-r_i}$ times the fraction passing the box, up to $O_\eta(1/i)$.
All these estimates concern multiplied masks.

### Proof

The [common-suffix argument](20261227-mask-translations.md#a-common-suffix-and-an-integer-lattice)
gives $r_i\ge1$. Its integer-lattice part applies to **each**
edge, since the bad rows and their denominator bounds are independent
of the matching starts. Thus for each oriented forest edge from
$a'b$ to $ab$ there is $w\in W_i\cap\mathbb Z^{101}$ with
$$
 w\equiv(a-a',e_{ab}-e_{a'b})\pmod {10}.
$$
Project these vectors onto the nonroot coordinates. Orient the
edges away from their roots and order vertices with parents first.
The projected matrix is triangular modulo ten with diagonal ones.
It is invertible over $\mathbb R$ and modulo ten. This proves
$r_i\le t_i$.

For $w\in W_i$, exact digit identities give
$$
 w_0=\sum_{a,b} a w_{ab},\qquad
 \sum_a w_{aj}=10\sum_b w_{jb}\quad(0\le j\le9),
$$
since their frequencies are bad. A missing label outside $E_i$
has mask value at most $10^{-3\rho i}/9$, so its unit frequency
is bad. Thus $F_i\subseteq E_i$, and projection onto $F_i$ is
injective on $W_i$.

Let $p$ be the larger of the numbers of distinct first and second
digits among $F_i$. The ten balance equations on these labels have
rank at least $p$. Their matrix has column $e_b-10e_a$ at $ab$.
Choosing one column per distinct first digit and restricting to those
rows gives a square minor invertible by strict diagonal dominance in
columns. Choosing one column per distinct second digit instead gives
a square minor equal to the identity modulo ten. Consequently
$t_i\le |F_i|-p\le p(p-1)$, proving (1).

The [box argument](20261227-mask-translations.md#passing-to-boxes)
gives, uniformly for **any** $z\in W_i$, invariance under translation
by $z$ up to $O(1/H)$ on every box. Every bad frequency annihilates
$z$, and every coordinate with a bad pure frequency is fixed.
The projection of $W_i$ onto the nonroot coordinates is surjective,
as is the projection onto some $t_i$ pair coordinates by injectivity
on $F_i$. Average over all translations in either projection to
obtain the joint discrepancy bounds. For the conditional first-digit
claim average the integer edge vectors with coefficients
$s/10$, $s=0,\ldots,9$, independently. Their projection runs through
the entire grid and they fix the isolated coordinates modulo one.

## Including the $\pi$ phase

One can replace **any one** of the nonroot coordinates by $m x_i$
and retain the joint discrepancy bound. Indeed on the lifted edge
vectors, modulo ten, the first coordinate equals the sum of the
nonroot coordinates weighted by
$$
 a-a_0\quad\text{for a label }ab\text{ with component root }a_0b.
$$
This follows by subtracting the weights at the endpoints of each
edge, assigning weight zero to the root. Every displayed coefficient
is nonzero modulo ten, so the determinant after replacement is
nonzero over $\mathbb R$. In particular if $r_i\ge2$ then $m x_i$
is jointly uniform up to $O_\eta(1/i)$ with **each** nonisolated
pair mask taken individually. Choose the root to keep that label
and replace a different nonroot coordinate.

Here is a test for a specified integer table $f(a,b)$, for instance
the [squared jump](20261227-joint-jump.md). For any two labels
$ab,a'b$ in one component, form the vector
$$
 (a-a',f(a,b)-f(a',b)).
$$
If two such vectors, possibly from different components, have
determinant nonzero modulo ten, then $m x_i$ and
$m\sum_{ab} f(a,b)X_{ab,i}$ have joint box discrepancy
$O_{\eta,f}(1/i)$. Indeed sums of lifted vectors along paths have
the indicated projections modulo ten. The real projection of $W_i$
onto the two quantities is therefore surjective. No nonzero frequency
pair of sup norm at most $H/(1+\|f\|_\infty)$ can induce a bad row.
Apply the geometric sum and arc smoothing estimates directly at
that cutoff. If all ten graphs are connected, one can take
$a=1,a'=0$ in columns $b=0,1$. For both the squared and absolute
jumps the resulting determinant is $-2$.

## When all ten graphs are connected

If $r_i=90$, the joint mask law is determined up to $O_\eta(1/i)$
on all boxes. Its comparison measure is Haar probability on the
subgroup of $(\mathbb R/\mathbb Z)^{100}$ given by
$$
 \sum_a y_{aj}\equiv10\sum_b y_{jb}\pmod1\qquad (0\le j\le9).
$$
The same conclusion holds if just $t_i=90$. To see this, write $A$
for the balance matrix above. Projection onto all pair coordinates
maps $W_i$ onto $\ker_{\mathbb R} A$ by dimension. Averaging over
translations by this real kernel gives Haar averaging along its
image modulo one, for example by taking a real basis of integral
vectors and averaging their coefficients independently on $[0,1)$.

Inside the subgroup the cosets of this image are indexed by
$\sum_{ab} y_{ab}\bmod1$ in the nine-element grid. Indeed
$A\mathbb Z^{100}$ consists of the integral vectors with coordinate
sum divisible by nine. Its columns have this property and generate
all differences $e_b-e_c$ and all $9e_b$. Thus if the coordinate sum
of a real lift of $y$ is integral, $Ay$ can be canceled by subtracting
an integral vector from that lift. The actual unmultiplied mask
vector has coordinate sum $1/9$, so its multiples visit all nine
cosets with frequencies $1/9+O(1/M)$. Averaging proves the claim.

## A rank-two test for the fourth recurrent pair

**Label** — `conjecture`. For decimal $\pi$ and $\eta=1$, $t_i\ge2$
at arbitrarily large starts $i$. The directly checkable sufficient
condition $r_i\ge2$ asks only for two distinct unordered edges,
possibly in the same graph.

By (1) either rank test would give four recurrent pairs. If there are
at most three recurrent pairs, eventually $|E_i|\le3$ and both ranks
are one. In particular the [three-pair control](20261227-sparse-subspace.md)
passes the arithmetic input but fails the conjecture. The present
proof gives no unconditional rank excess for $\pi$. The graph test
alone is stronger than observing four pairs. Arbitrary concatenations
of $1111$ and $1122$ can have four recurrent pairs, yet for depth
at least two the predecessor before a 2 is determined by the next
digit. Only the graph for second digit 1 can have an edge.

## Checking the graphs

**Label** — `experiment`. Run `python workflows/experiments/pi_pair_forest.py`
from the repository root. Use 99 consecutive tiles of 32,000 starts
beginning at offset 640,000 of the tracked decimal file. At depth five
the same two counts occurred on every tile for each input.

| Input | Forest edges | Pair labels |
|---|---:|---:|
| $\pi$ | 90 | 100 |
| Digit parity plus one | 2 | 4 |
| Blocks $11,12$ | 1 | 3 |
| Blocks $1111,1122$ | 1 | 4 |

The controls choose the last digit of each length-two block and
the repeated last two digits of each length-four block from the
parity stream at offsets $2j+1$ and $4j+2$ respectively. At depth six
the $\pi$ tiles had 90 edges in 98 cases and 89 in one.

With $\eta=1$, each $640000\le i\le3400000$ has $3\le D\le4$ and
its testing interval contains a whole tile. Every depth-five edge
therefore remains an edge at the required depth. This verifies
$r_i=90$ throughout that finite range on the tracked digits.
The calculation tests the graph condition only. It does not certify
the asymptotic cutoff or the recurrence conjecture.
