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
