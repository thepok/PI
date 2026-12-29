# Arbitrary functions of finite path counts as gap laws

**Label** — proof sketch, using [two-block separation](20261227-shifted-blocks.md#separation)
for the fractional digits of $\pi$ in any fixed base $b$.
Here separation means that, for every fixed $C$, all length-$L$
blocks with starts in $[0,CL]$ are distinct for large $L$.
The same proof
applies to any word satisfying that separation property and to fixed
tails. The [regular gaps](20261229-regular-gaps.md) result already excludes
unrestricted digit-sum rules. Here the rule may use path counts.
There is no linear representation, growth or smoothness hypothesis on
the function of the counts.

## Result

Suppose a tail is $U_1U_2\cdots$, with nonempty words of lengths $g_j$.
Write the ordinal $j$ in radix $q\ge2$ without leading zeros. Read a
fixed positive number of initial digits (treat shorter inputs arbitrarily),
giving an initial vertex $s$ of a fixed finite directed graph.
Each vertex has one outgoing edge for each digit. Edges with different
digits are distinguished even if they have the same head. Read the
remaining digits along edges. Allow $U_j$ to be an **arbitrary**
function of the initial digits, the final vertex and the number of
uses of every edge. Thus even the function used at each index length
may be different. For each possible initial vertex remove it and
its incident edges from the graph. Let
$$
 \rho=\max\big(1,\max_s \rho(G\setminus\{s\})\big),\qquad
 \gamma=1-\log_q\rho ,
$$
using adjacency spectral radii with multiplicities. In particular
$\gamma>0$ for a strongly connected graph. Indeed from every remaining
vertex at least one path of bounded length hits the deleted vertex, so
a fixed power of the remaining adjacency matrix has maximum row sum
strictly below the corresponding power of $q$.

For every fixed $\epsilon>0$ and all large $J$,
$$
  \sum_{1\le j\le J,\ g_j\ge J^{\gamma-\epsilon}} g_j
       \ \ge\ J^{1-o(1)}.                                      \tag{1}
$$
In particular $\max_{j\le J} g_j\ge J^{\gamma-o(1)}$.
In fact through a full set $1\le j<q^n$, some
$q^{(1-\gamma+o(1))n}$ or fewer indices carry at least a
$q^{-o(n)}$ fraction of the entire emitted length.
Also **eventually nondecreasing** lengths are impossible, regardless
of the graph.

For instance if there are only three recurrent adjacent pairs in
the digits of $\pi$, a tail consists of an isolated marker on a
constant background by strong connectivity and irrationality. Use
$U_j$ equal to $g_j-1$ background digits followed by a marker. If
$g_j$ is any function of the counts of $00,01,10,11$ in the binary
expansion of $j$, including its first and last bits if desired,
then $\gamma=1$. The vertices are the previous bit, the initial
vertex is 1, and removing 1 leaves a single loop. Thus even the
bound $g_j=O(j^{0.999})$ is impossible. In particular this rules out
arbitrary words of lengths $\le 2^{0.999 n}$ assigned independently
to the pair-count profiles of $n$-bit indices. For counts of patterns
through any fixed larger length use the graph of suffixes one digit
shorter. This gives a positive exponent depending on the pattern
length and radix. The conclusions do not exclude every three-pair tail.

## Reordering excursions

Write $S_n=\sum_{1\le j<q^n} g_j\ge q^n-1$. Any fixed pair of
different equal-length index prefixes with the same initial digits,
edge counts and final vertex gives two identical output blocks by
appending all suffixes of length $n$ minus the prefix length, in
order. They occupy disjoint intervals within the first $S_n$
symbols. Each has length $o(S_n)$ by separation.

A type fixes all the data used by the output function. In a uniform
sample of index strings of any one type, condition further on a fixed
prefix of bounded length that occurs. In the remaining path from its
current vertex $v$, one may permute the complete excursions from $v$
back to $v$ freely, leaving a final incomplete excursion fixed.
Conditionally on their multiset and the incomplete part, all distinct
orders have equal probability by unique decomposition at visits to
$v$. Two consequences hold uniformly for fixed $a>0$ at large $n$.

* An outgoing edge of $v$ with at least $an$ remaining uses is next
  with probability at least $a/2$, since at most one use starts the
  incomplete part.
* For two such outgoing edges, with probability bounded below in
  terms of $a$ the next two complete excursions start with the two
  respective edges and both have length at most $\lceil4/a\rceil$.
  Indeed at most $an/4$ excursions exceed this bound, so each
  specified class still has at least $an/2$ members.

Call an $n$-digit type rich at threshold $a$ if from its initial
vertex a path of at most the graph size, using only edges with
count at least $an$, leads to a vertex with two such outgoing
edges. By following this path and applying both conclusions with
$a/2$, a positive fraction of the strings of every rich type
begin with a bounded prefix ending in two short excursions starting
with distinct digits. Deleting a bounded prefix only subtracts
$O(1)$ from any count. Interchanging these two excursions gives a
different prefix with the same data. The finitely many possible
prefixes therefore carry $o(S_n)$ output length altogether, and
so do **all** rich types, since the lengths are constant within
each type. Here $a$ is fixed independently of $n$.

## Counting the remaining indices

Let $r$ be the vertex count. In a nonrich type follow edges with
count at least $an$ from the initial vertex. Until a repeated
vertex or a stop this is a deterministic path. Retain at each
visited vertex only this one outgoing edge, or none at the stop,
and retain all edges elsewhere. In this fixed subgraph the path
can never exit the visited set once it enters. On that set its
spectral radius is at most one, and off it the matrix is bounded
by the one with the initial vertex deleted. Thus the whole spectral
radius is at most $\rho$. At most $rqan$ steps of the original
string violate the subgraph.

For every $\eta>0$ choose $a>0$ sufficiently small. Then there are
at most $O_\eta((\rho+\eta)^n)$ nonrich strings. Indeed for any
$\lambda\in(\rho,\rho+\eta)$ the number of legal paths of length
$k$ from any vertex is at most $C\lambda^k$, by matrix powers,
uniformly over the finitely many subgraphs. Allow $h\le rqan$
exceptional steps and sum
$\binom nh q^h C^{h+1}\lambda^{n-h}$, enlarging the constant for
the initial digits. The extra exponential rate tends to one as
$a\downarrow0$, by $\binom nh\le(en/h)^h$.

Write $D_n$ for the output mass of nonrich $n$-digit indices.
Then $(1-o(1)) S_n\le S_{n-1}+D_n$. For every fixed $\tau>0$
iteration from a sufficiently large cutoff gives
$$
      S_n\le C_\tau q^{\tau n}(1+\sum_{k\le n}D_k).
$$
Hence a set of $O_\eta((\rho+\eta)^n)$ indices contributes at
least $q^{-o(n)}S_n$ for each fixed $\eta$. Diagonalizing gives
the stated full-level assertion. For arbitrary $J$ take
$q^n\le J<q^{n+1}$. On this set indices with
$g_j<J^{\gamma-\epsilon}$ contribute at most $O(q^{(1-\epsilon+o(1))n})$,
negligible against $q^{-o(n)}S_n$. This proves (1).

Finally, the number of types at index length $k$ is polynomial in
$k$, so two fixed distinct prefixes of that length have identical
data once $k$ is large. Appending all suffixes as before gives two
equal blocks of $q^{n-k}$ words each. Under eventual monotonicity,
the first start in output symbols is $O(q^k)$ times the first
block length, since earlier words are no longer than its first
word apart from finitely many exceptions. All words between the
blocks are no longer than the first word of the second, so the
same bound holds for the second start. This contradicts separation.

## Additional freedom in the contents

Keep the lengths determined by the indicated data. In addition let
the letters of $U_j$ depend on a separate finite automaton state of
$j$, of arbitrary fixed size. This costs **nothing in the exponent**.
More generally, for index digits $d_1,\ldots,d_n$, let each emitted
digit be of the form
$$
      v M_{d_1}\cdots M_{d_n} w
$$
for fixed real matrices of size $D$ and initial row $v$, allowing
the column $w$ to depend arbitrarily on the path counts, endpoints,
initial digits and output position within $U_j$. Only the resulting
digits must belong to the base-$b$ alphabet. Finite automata are
included by using transition matrices.

Indeed in a rich type ask for $h$ consecutive short excursions of
the first kind and $h$ of the second, for fixed $h$ with
$\binom{2h}h>b^D$. The probability remains bounded below by
sampling without replacement. Permute these excursions, preserving
their relative orders within each kind. The resulting bounded
prefixes have identical data and yield equal **lengths** of output
blocks on appending all suffixes. The matrix of these blocks as rows
has rank at most $D$, since in each column the same suffix matrix
and the same terminal vector apply to all rows. Project onto a
basis of columns to see at most $b^D$ distinct rows. Thus two
identical blocks exist, and their common length bounds that of
every prefix in this permutation class, exactly as required in the
argument. For monotonicity take more than $b^D$ distinct prefixes
with identical data by the same polynomial count.

The same counting argument rules out regular variation of
$G(J)=\sum_{1\le j<J}g_j$ of any positive index $\beta$. For
each fixed index prefix of value $a$, appending all suffixes of
length $k$ gives output length
$G((a+1)q^k)-G(aq^k)\sim ((a+1)^\beta-a^\beta)G(q^k)$
at start $O(G(q^k))$. Among the fixed family with identical
data two equal blocks must exist at every $k$, impossible.

## Sharpness of the binary exponent

Here is a three-pair comparison passing two-block separation with
$g_j=o(j)$. At each binary length $n$, assign
$H_n=2+\lceil 2^n/\sqrt n\rceil$ whenever the count of $01$
is zero, and 2 otherwise. The long gaps are at
$j=2^n-2^{n-a}$ for $1\le a\le n$. Use the background 0 and
marker 1. The output through level $n$ has length
$\asymp 2^n\sqrt n$ and the markers have density zero.

Fix $C>0$. For large $L$, let $n$ be the level containing output
position $\lceil(C+1)L\rceil$. Then $L\asymp_C 2^n\sqrt n$.
All runs of ordinary gaps at levels up through $n$ together
contribute $O(2^n)=o(L)$ symbols. The longest gap is $o(L)$,
and the sum of the first and last long gaps of every level up
through $n$ is also $O(2^n)=o(L)$. Thus any length-$L$ factor
starting by $CL$ contains two consecutive long gaps in the same
level, with both bounding markers visible for each. Indeed without
such a pair there could be at most one fully visible long gap
per level, plus at most two clipped gaps. Their total length would
be $o(L)$. The common long gap length identifies the level since
$H_n$ eventually increases strictly, and the number of intervening
ordinary gaps is $2^{n-a-1}-1$ in level $n$, identifying the
particular consecutive pair uniquely. Hence no such factor repeats.
This shows the exponent cannot be raised via two-block separation
and the conclusion cannot be replaced by a linear maximum gap.
