# Three nested tiles for a single digit stream

**Label** — proof sketch, using [two-block separation](20261227-shifted-blocks.md#separation)
for the fractional digits of $\pi$ in any fixed base. The only arithmetic
input is that for every fixed $C$, all length-$L$ factors starting in
$[0,CL]$ are distinct for all sufficiently large $L$. This holds on any
fixed tail too.

Suppose a word with this property admits nested tilings from its origin
by at most three types of nonempty words at each level. Each higher
tile is a concatenation of lower tiles, with the list of child types
fixed by the parent type. Count only types used. Write
$M_i\ge m_i\ge l_i$ for their lengths, padding with zeros. Suppose
$M_i\to\infty$ and $M_{i+1}=O(M_i)$.

* Eventually there are three types, with $m_i=o(M_i)$.
* If $m_i\to\infty$, the longest tile occurs **exactly once** at each
  sufficiently high level, and starts before $8m_i$. The longest tile
  at level $i+1$ contains precisely one copy of this child type. Neither
  smaller parent contains it. Some prefix has no second occurrence.
* If additionally every parent has at most $K$ children for fixed $K$,
  then $M_{i+1}/M_i\to 1$ and $\log M_i=o(i)$.

In particular no tail of $\pi$ has a weakly primitive one-sided
$S$-adic expansion on at most three letters per level with bounded ratio
of successive maximum emitted lengths and growing minimum emitted length.
Here weak primitivity means that for each level some higher level has
every type containing every type of the specified level. Nonempty output
morphisms and coincident output words are allowed. The exclusion also
applies without primitivity to recurrent outputs under the same growth
conditions, and to bounded-length directives with growing second length
and positive limsup of $i^{-1}\log M_i$. This concerns aligned
one-sided presentations. Arbitrary cuts in two-sided systems and
unrestricted topological rank are outside its scope.

## Proof

A segment of length at least $7m$ starting within the first $m+1$
positions cannot be tiled by two words of maximum length $m$ for
large $m$. Two starts of the longer tile in the first $7m$ symbols
contradict separation. Discarding any final partial tile there, the
other type must have a run of length at least $5m/2$ and period at
most $m$, again contradicting separation. This excludes two types at
unbounded maximum length without nesting.

If $m_i\ge c M_i$ on a subsequence for fixed $c>0$, the first
$16 M_i$ positions contain at most one start of each of the two larger
types. Their removal leaves a run of the third type of length at least
$4M_i$ and period at most $M_i$, impossible. Thus $m_i=o(M_i)$.

Assume $m_i\to\infty$. The two-word argument puts the first longest
tile before $8m_i$. At the next level only the longest type can contain
such a tile, since $m_{i+1}=o(M_i)$. That parent contains at least one,
and cannot contain two, by applying separation to its first occurrence
at a start below $8m_{i+1}$ and using $M_{i+1}=O(M_i)$. Consequently
any two occurrences of the level-$i$ longest type would lie in distinct
longest parents at every higher level. This is impossible as those
parent lengths tend to infinity and both original positions are fixed.
The prefix of length $10M_i$ cannot recur starting beyond the unique
longest tile. Otherwise discard at most $m_i$ on each end of the first
$10m_i$ symbols of this copy to leave complete small tiles, contradicting
the two-word argument on the corresponding original prefix segment.
Earlier returns are excluded by separation directly. Finally, for
bounded child counts, $M_i\le M_{i+1}\le M_i+(K-1)m_i$.

## A recurrent high-complexity control

The excluded class includes a uniformly recurrent binary example with
$p(n)\gg n^2/\log n$ at **every** large length, admitted even by the
three-type presentation with child counts at most two.

Start with $A_0=1$, $B_0=0$, let $a_i=|A_i|$, $b_i=|B_i|$,
$T_i=2^{a_i}$, and put
$$
 B_{i+1}=A_i,\qquad
 A_{i+1}=A_i B_i A_i
     \left(\prod_{t=1}^{T_i} B_i^t A_i\right) B_i A_i .
$$
Take the nested prefix limit of the $A_i$. Both types at level $i+2$
contain both level-$i$ types, giving uniform recurrence since every
factor occurs in some $A_i$. Refine each transition by assembling
$A_{i+1}$ from left to right with one accumulator and retaining
$A_i,B_i$ as needed, appending one old tile at a time. This gives
at most three types, child count at most two and growing minimum
length. Discard unused intermediate types. Each remaining intermediate
type occurs inside some next completed type, hence in all types
sufficiently many completed levels later. This proves weak primitivity
also for the refinement.

For the factor count, $A_i B_i\ne B_i A_i$ by induction. At the
next level compare immediately after the initial $A_i$ in the two
products. Thus for $i\ge1$, both the first and last $3b_i$
symbols of $A_i$ taken as blocks contain a mismatch at lag $b_i$,
by the initial and final $A_{i-1}B_{i-1}A_{i-1}$.

Given large $n$, take the least $i\ge1$ with $n\le T_i b_i$.
Then $b_i=a_{i-1}<\log_2 n$ once $i>1$. Set $b=b_i$. For every
$t$ with $0.60n\le tb\le0.65n$, take the indicated occurrence
$A_i B_i^t A_i$ in $A_{i+1}$, using a sufficiently late copy.
For every $j$ in $[0.10n,0.20n]$ choose the length-$n$ factor in
which the displayed $B_i^t$ starts at offset $j$. In its sequence of
lag-$b$ mismatch indicators the zero run covering the $tb-b$
internal comparisons is longer than $n/2$, hence unique. Its left
endpoint is $j-c_i$ and its length $tb-b+c_i+d_i$, where the
extensions $c_i,d_i$ depend only on $i$. Indeed the first mismatch
on either side occurs within $4b$ positions by the flanking
$A_i$ mismatches, and the boundary comparisons see fixed copies of
$B_i$ regardless of $t$. Both mismatches are inside the window.
The run therefore recovers $j,t$, giving $\gg n^2/b_i$ factors.

More generally for any nondecreasing $g(n)\to\infty$ the
control can achieve $p(n)\gg n^2/g(n)$ at all large lengths.
Increase each $T_i$ if necessary until $g(T_i b_i)\ge a_i$.
The same argument then uses $b_i\le g(n)$ and retains
$b_i<\log_2 n$.

Thus growth of ordinary complexity, even almost quadratic at every
length, would not by itself account for this single-stream exclusion.
The argument does not eliminate all polynomial-growth morphic words
or force an extra recurrent pair.

See the [four-type control](20261229-four-tiles.md) for the limit of this separation argument.

## Any fixed alphabet for elementary episturmian directives

**Label — proof sketch.** The four-type obstruction above is for
unrestricted directives. There is a local exclusion for **every fixed
number $d\ge2$ of types** under a more specific directive rule: at
each step select one tile $a$, leave its word unchanged, and append
or prepend that word to each of the other $d-1$ tiles. Permuting
types does not affect the argument. The initial words may be
arbitrary nonempty digit strings. This includes arbitrary nonerasing
morphic images of episturmian streams: the
[Justin–Pirillo decomposition, Theorem 2.1(ii) in Glen et al.](https://arxiv.org/pdf/0805.0730#page=5)
gives the successive left and right elementary morphisms. There is
no bounded-partial-quotient or fixed-intercept assumption.

Fix $C>0$. For every sufficiently large $H$, **no** length-$H$
factor of $\pi$ beginning at $s\le CH$ is a factor of an image of
such an infinite directive with maximum initial tile length
$M_0\le H/(32d)$. The image, directive, displayed factor and
initial words can all vary with $H$ and $s$; the cut need not be
a tile boundary. Here an infinite directive means a stream tilable
at every level by the words produced at that level.

To see this, write $M$ for the current largest length and
$x\le y$ for its two smallest lengths. The elementary operation
with chosen length $u$ increases $M$ by at most $u$. The sum
of the two smallest lengths increases by **at least** $u$:
if neither of the new two smallest is chosen, their old lengths
already sum to at least $x+y$ and both gain $u$; otherwise their
old sum also exceeds or equals $x+y$ and the unchosen one gains
$u$. Thus throughout the directive
$$
 M-x-y\le M_0,\qquad y\ge (M-M_0)/2.
$$
This bound survives arbitrarily unequal initial lengths. The
maximum tends to infinity (the total length increases by at
least $d-1$ per step), and increases by a factor at most two
in a step. Choose the first level with $M\ge H/(16d)$.
Then $M\le H/(8d)$ and $y\ge M/4$.
All but at most one type have length at least $M/4$.

Discard the two partial boundary tiles in the image factor.
If one of these long types occurs twice as a complete tile,
the two occurrences give equal subwords of length
$L=\lfloor M/4\rfloor$. Otherwise at most $d-1$ complete long
tiles occur. Removing them leaves at least $H-(d+1)M$
symbols in at most $d$ runs of the one remaining type. One such
run has length at least $(H-(d+1)M)/d>2M$, hence also contains
equal length-$L$ factors at different starts (shift by one tile).
In both cases $L\gg_d H$, and the two starts in the original
$\pi$ interval are at most $(C+1)H=O_{C,d}(L)$. This contradicts
the cited two-block separation for actual $\pi$. The argument
works even if some tile words coincide or some types are unused.
For $d=1$ the image is periodic and the same exclusion with an
initial period at most $H/32$ follows directly.

In particular this is a uniform obstruction to locally changing
the entire expanded alphabet of the model, not just its slope.
While ordinary Sturmian and episturmian words already have linear
factor complexity, the constants for arbitrary varying initial
morphic images need not be bounded.

### A cost for changing the model

For fixed $0<\delta<1$ and fixed $d\ge2$, allow a comparison word
formed from arbitrarily chosen contiguous fragments of such
images, using at most $d$ types in each, with arbitrary initial
digit words of lengths up to $N^{1-\delta}$. Let $J$ count its
internal cuts and $E$ be its unit-cost edit distance (insertions,
deletions, substitutions) from the first $N$ fractional digits
of $\pi$. Uniformly over all choices,
$$
                       E+J=\omega(\log N).
$$
Indeed, in each full dyadic band $[P,2P)$ with
$N^{1-\delta/2}\le P$ and $2P\le N$, pack any fixed number $K$
of disjoint source windows of length $H=\lfloor P/K\rfloor$.
A window containing no edit in an optimal alignment and crossing
no comparison cut would match a contiguous factor of a single
one of the images, with initial maximum at most
$N^{1-\delta}=o(H)$ and $P=O_K(H)$. The local exclusion forbids
this uniformly in the chosen fragment and its starting point.
Each edit or cut can be charged to at most one disjoint
window, so $E+J$ is at least $K$ times the number of these
bands, namely $(\delta/2)\log_2 N+O(1)$. Now let $K$ be
arbitrarily large. This extends the fixed linear-complexity
comparator in [shifted blocks](20261227-shifted-blocks.md):
ordinary factor complexity may have an unbounded leading constant,
and initial tiles and directives may change with each segment.

Arithmetic/combinatorial control: 30,944 exact elementary
length updates (all tuples of lengths 1 through 4 for $d=2,\ldots,6$
and every chosen type); 600 cut, tiled windows using both arbitrary
tile streams and long runs of the shortest type. All satisfy
the length-defect inequality and the repeated-factor bound.
These tests illustrate the combinatorial argument, not the
external arithmetic theorem.

The separator is the existing iid aligned $11,12$ control:
it satisfies the very same two-block separation and hence this
exclusion, while retaining exactly three recurrent pairs. In
particular no inference from this model exclusion to a fourth
pair or even to a fixed non-episturmian word recurring in $\pi$
is valid. One would need an independent restriction forcing a
three-pair tail into this comparison class at the indicated
cost. The arbitrary four-type control above is not excluded
by the elementary-rule invariant.

Research funded by Marcel Richter (thepok).
