# Interruptions of polynomial marker laws on counting tapes

**Label** — proof sketch. Suppose the fractional digits of $\pi$
in base $b$ are output by a two-way decoder on the separated
counting tape. Use the arithmetic input to
[two-way decoding](20261229-two-way-decoder.md) to reduce to
[polynomial growth](20261229-polynomial-decoder.md) of some
degree $d\ge2$. For the exclusions involving $\pi$ below also
assume the algebraic-nome corollary of Goel used in
[the reflection test](20261228-tiling-reflection.md#a-different-obstruction-for-quadratic-growth).
These preprint inputs are not independently verified here.

If only three ordered adjacent pairs recur, there is a background
digit and one isolated marker digit on a tail. Indeed the recurrent
letter graph is strongly connected with at least two vertices.
Three or more vertices would force a directed cycle and periodicity.
Write the marker positions as $m_1<m_2<\cdots$ and put
$g_j=m_{j+1}-m_j$. For **every** fixed integer $a>0$,
$$
 \#\{j:m_{j+2}\le N,\quad
      g_{j+1}-g_j\ne a\ \text{or}\ a\nmid 2g_j\}
             \gg N^{1/d}.                                      \tag{1}
$$
In particular for $a=1,2$ no congruence is needed. This also
excludes piecewise square progressions with arbitrary translates
and restarts if the number of interruptions is subpolynomial.

For example, if the gaps are eventually strictly increasing and
$M(N)$ counts markers up to $N$, then
$$
                  M(N)\le \sqrt{2N}-cN^{1/d}
$$
for some $c>0$ and all large $N$. Indeed the first $N/2$ positions
give $\gg N^{1/d}$ increments above one by (1). When
$M(N)\ge 1.3\sqrt N$, at least a constant times $\sqrt N$ later
markers remain, since $M(N/2)\le\sqrt N+O(1)$. Thus the last
marker position is at least $\binom{M(N)}2+c' N^{1/2+1/d}-O(\sqrt N)$.
The other case is immediate.

Without a three-pair hypothesis, let $Y$ have a constant background
with markers at all positive squares, or at $k^2$ for $k$ in a
fixed nonempty periodic set invariant under $k\mapsto-k$.
Give markers any fixed nonbackground label, or periodically varying
labels with the same reflection symmetry. Then
$$
       \inf_{M\ge0}\operatorname{edit}(D[1,N],Y[1,M])
                             \gg N^{1/d},                       \tag{2}
$$
where $D$ denotes the hypothesized digits of $\pi$. The positions
in the two prefixes need not stay aligned. A finite initial change
in either word is harmless.

## Polynomial identities along successive marks

Here is the combinatorial ingredient for an arbitrary polynomial
decoder of degree $d$ with no repeated configuration. Mark the
outputs passing any fixed local test. Assume infinitely many marks.
On each tuple of $h$ consecutive marks, for fixed $h$, impose a
finite list of polynomial equalities on their **output indices**,
possibly depending on their labels and index residues modulo a
fixed integer. A false equality can encode a forbidden label tuple.
Either the conditions hold eventually, or their number of failures
through $N$ is asymptotic to
$$
                  cN^{j/d},\qquad 1\le j\le d,\qquad
                  cA^{j/d}\in\mathbb Q_{>0},                    \tag{3}
$$
with $B_n\sim A n^d$ as in polynomial decoding. This is about
failures of identities, not counts on arbitrary algebraic zero sets.

The padded language of these tuples is regular. Use synchronized
order and exclude an intermediate marked event. The tuple is
uniquely specified by its first mark. Its track lengths differ by
a bounded amount by the padded-loop argument for successor,
applied now to the marker language itself. Thus its cumulative
count through length $n$ is polynomially bounded. Split it into
disjoint unambiguous families
$$
              u_0 v_1^{i_1}u_1\cdots v_l^{i_l}u_l,\qquad i_s\ge0
$$
as in polynomial decoding. Keep the labels fixed.

Each track's actual output index is a rational polynomial in the
exponents after a finite further partition by individual bounded
values and residues. To see this, count earlier events by a
deterministic synchronized order automaton against that track.
The earlier-event encoding can exceed the tuple length by only
a fixed constant, so allow that many additional blank columns
on the tuple, checking unique padding on the earlier-event track.
Summing choices on this last track gives the count as
$$
          \alpha M_1^{i_1}K_1 M_2^{i_2}\cdots M_l^{i_l}\beta
$$
with fixed nonnegative integer matrices and vectors. Include the
fixed endmarker correction and add one for the index.
For each repeated factor only entries lying on a contributing
path matter. Such an entry of $M_s^i$ is polynomially bounded in
$i$ by fixing all other exponents on one witnessing path and
using the bound on total output indices. The entries are eventually
quasipolynomial in $i$. Indeed count walks in the directed multigraph of $M_s$,
trimming to paths between the two states. A branching cyclic
component would give exponential growth. The remaining cycles
give products of geometric series with monomial numerators.
This proves the assertion. Clear fixed denominators and split
by further residues to handle index congruences.

Each unbounded refined family with $l'$ free variables gives
$\asymp n^{l'}$ tuples through length $n$, with a positive rational
leading constant by the same cycle count. If one required
polynomial is nonzero, at most $O(n^{l'-1})$ tuples in the box
satisfy it, by induction in the variables. Otherwise none fail.
Taking the largest contributing $l'$ and using the bounded
level displacement proves (3).

## Applications

If (1) fails, the identities and congruences hold eventually.
Then $g_j=aj+C$ on a tail with $a\mid 2C$, excluded by
[the single-decoration reflection test](20261228-tiling-reflection.md#computing-the-test).

More generally, compare any polynomial decoder with a constant
background template whose successive nonbackground labels are
eventually periodic and whose gaps are eventually quasipolynomial
in marker number. Use period $s$ common to labels and gaps,
and degree bound $r$ for the gaps. Suppose both words have at
least order $N^{1/d}$ markers in their first $N$ digits. Unless
their tails agree up to a shift, their prefix edit distance, even
with free comparison length, is $\gg N^{1/d}$.

Indeed a single edit affects only boundedly many consecutive-marker
tests of fixed size on labels and relative positions. If the cost
is $o(N^{1/d})$ on a subsequence, apply (3) to the label period
and to $(E^s-1)^{r+1}g=0$, with $E$ the forward marker shift.
Both laws hold eventually on the decoder. On those alignments
arbitrarily long runs of consecutive markers match exactly, with
all intervening gaps intact, arbitrarily late on both sides.
This follows by splitting the alignment at its edits and removing
bounded initial segments. One such run determines all later
labels and gaps by the common recurrences. This proves tail
agreement.

For (2), a putative small edit cost itself forces infinitely many
nonbackground digits in the decoder and hence at least order
$N^{1/d}$ by polynomial counting. The template has order
$\sqrt N$ markers and its gaps are quasipolynomial of degree one.
Tail agreement would express $\pi$, up to a rational constant
and a power of $b$, by a periodic weighted square sum with even
weights. This is half a bilateral theta sum up to the zero term,
excluded by [modular digits](20261227-modular-digits.md#why-quadratic-position-sums-are-included).

The decoder hypothesis matters. On an unrestricted binary tape
of digits one can put isolated ones at $k^2$ and delete those
with $k$ a power of two. This gives infinitely many interruptions
but only logarithmically many, while keeping precisely three
recurrent pairs. Neither (1) nor (2) is asserted for $\pi$
without the decoder hypothesis.


If $d$ is odd or $\sqrt A$ is irrational, the lower bound in
(2) improves to $\gg\sqrt N$. In fact a subsequence of cost
$o(\sqrt N)$ would force the comparator length to be $N+o(\sqrt N)$
and the decoder's count of nonbackground digits to agree up to
$o(\sqrt N)$ with $c\sqrt N$ for a fixed positive rational $c$,
the density of the permitted square roots. The fixed-test counting
law of polynomial decoding then requires $j=d/2$ integral and
$c\sqrt A$ rational. This improvement uses only counting once
the polynomial growth hypothesis is in place.
