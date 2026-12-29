# Both monotone orders on bounded readings in finite words

**Label** — proof sketch. Put $P=2^{b-2}$ for an alphabet of $b\ge2$
digits. In a finite word of length $N$, let $L$ be the longest stretch
of period at most $2P$. If $N>C_bL$, there are three starts in
arithmetic progression with strictly increasing lexicographic
readings of length $4P$, wholly inside the word. Complementation
gives the decreasing order separately. The constant $C_b$ is not
explicit.

Together with [the peak and valley orders](20261229-four-short-orders.md)
this gives **all six orders on $4P$ digits** inside every such
word after increasing $C_b$. Apply the shorter test in the first
half to leave space to extend readings. Strict orders persist on
extension. For the decimals of $\pi$ this means **1024 digits**
inside **every sufficiently large proportional window**. This
improves the earlier 1536-digit bound for arbitrarily late starts.
Only the [one-term estimate](20261229-change-alternative.md#independent-bound-from-the-integer-subspace-theorem)
is needed to exclude long stretches with each of the finitely
many periods, as in [monotone width](20261229-monotone-width.md).
For starts restricted to $a+g\mathbb N_0$ use base $b^g$ and
multiply the resulting width by $g$ in the original digits.
Steps need not agree between orders and no step lower bound
is asserted.

Group from the left in letters of $2P$ digits, discarding a final
incomplete letter. The maximum grouped constant run is at most
$L/(2P)$, and $123$ on two grouped letters gives the desired order.
Under absence of $123$ at width $4P$, for every fixed $h$ there is
$K(h)$ such that every $K(h)$ consecutive grouped letters contain
an $h$-run. Otherwise arbitrarily long counterintervals give an
ungrouped uniformly recurrent limit missing $123$ even at width
$P+1$, by the grouping and compactness argument of
[six tail orders](20261229-six-tail-orders.md#reversing-comparisons-in-recurrent-words).
The [monotone periodicity test](20261229-monotone-width.md#periodicity-at-the-next-digit) forces its period
to divide $2P$, so the grouped limit is constant, a contradiction.

## A finite lemma on the grouped alphabet

Consider a sequence of finite ordered words with lengths tending
to infinity, no $123$ on two-letter readings, and the preceding
$K(h)$ property uniformly in the sequence. We prove that the maximum
constant-run length cannot be little-oh of the word length.
That suffices for the claimed constant $C_b$ by contradiction.

Assume counterexamples. Pass to a subsequence so that for each
letter the maximum length of its runs stays bounded or tends to
infinity. Call the latter letters active. Among all counterexample
sequences choose one minimizing the number of active letters.
This minimality applies also
to sequences of subintervals, since they retain the $K(h)$ property.
All arguments below take place far from the word boundaries.
Any run of length at least two must exit downward if it exits there,
since an upward exit gives $123$ on the last two copies and the exit.

### A scale and a threshold

There are interior origins and scales $R\to\infty$ with a run of
length at least $R$ at the origin and all runs meeting any fixed
multiple of $R$ around it of length at most $2R$. To see this,
let $T$ be the global longest run. Choose $D\to\infty$ so slowly
that $DT$ is little-oh of the word length. Start at the center
with the length $R$ of its run. Whenever a run longer than $2R$
meets the radius $DR$, move to that run and update $R$. Geometric
growth bounds total motion by $O(DT)$. The final $R$ diverges by
$K(h)$ for each fixed $h$. In particular no terminal run is met
in these neighborhoods.

Within distance $O(R)$ the following statements hold along the
sequence. We may always pass to subsequences.

1. For some fixed $C$ every interval of length $\lceil CR\rceil$
   inside the radius $DR/2$ contains a double copy of every active
   letter, eventually. Otherwise intervals missing such a double
   for one active letter, with lengths divided by $R$ tending to
   infinity, give counterexamples with fewer active letters,
   since their maximum run is at most $2R$.
2. There is a greatest letter $A$ admitting runs of length
   $\gg R$ at bounded scaled distance. Formally take simultaneous
   limits of the longest run lengths divided by $R$ within every
   fixed positive integral radius in units of $R$, for every
   letter. Take the greatest letter with some limit positive.
   Then $A$ is active and runs above $A$ have length $o(R)$ locally.
3. Call letters at least $A$ high. In any high interval of length
   $\gg R$ all but an initial $o(R)$ letters are $A$. Indeed any
   initial segment of length $\gg R$ contains $AA$. Otherwise
   the maximum run there is $o(R)$ and $A$ is no longer active,
   contradicting minimality. The downward-exit rule finishes.

A high interval means a stretch of high letters. Every such
interval meeting a bounded scaled neighborhood has length at
most $3R$ eventually. Otherwise a subinterval of length about
$3R$ there would by 3 contain a run longer than $2R$. We can
recenter and rescale so some maximal high interval has length
$(1+o(1))R$ and all maximal high intervals at bounded scaled distance
have length at most $(1+o(1))R$. Indeed take limits of the largest
normalized lengths of intervals meeting each fixed radius and let $M$
be their supremum, with $0<M\le3$. Take on a diagonal subsequence
a maximizing interval for radii tending to infinity sufficiently
slowly, with normalized length tending to $M$. Require the same
upper bound $M+o(1)$ on twice those radii and retain the vanishing
bound for letters above $A$ there. Recenter at the chosen right
endpoint and multiply $R$ by $M$. Statements 1–3 persist, with
$C$ enlarged if necessary.

### Reflection of a high interval

Let $[s,e)$ be high with length $F=e-s\ge4$. Suppose $J<s$
ends a run of at least two copies of $A$ with a lower exit.
Then
$$
             [2J-e+2,\ 2J-s+1)                                  \tag{1}
$$
is high whenever interior. Its length is $F-1$. Indeed for the
center $J$ and any $k\in[s,e-2]$, the latter starts with two high
letters. Thus $2J-k$ must be high, else we get $123$.

In coordinates with the new origin at zero and in units of $R$,
let $E$ be the set of limiting right endpoints of maximal high
intervals of normalized length tending to one. To make these limits
simultaneous, enumerate in order the maximal high intervals of
length at least $R/2$ on either side of the chosen one. Take a
diagonal subsequence for their normalized endpoints and lengths,
allowing escape to infinity. In every bounded region there are
only boundedly many such intervals, so a sequence of qualifying
intervals even on a subsequence gives a member of $E$ whenever
its normalized endpoint converges. Conversely every member has
representatives along the common sequence. Distinct members are
separated by at least one, and $0\in E$.

For $x<y$ in $E$,
$$
                           2x-y+1\in E.                          \tag{2}
$$
Use $[s,e)$ representing $y$ and $J$ the last position in the
interval representing $x$. Statement 3 gives its final $AA$ and
the exit is lower. The maximal extension of (1) adds only $o(R)$
letters by normalization. Its limiting endpoint is as claimed.

There is an element of $E$ at distance greater than two from
zero. Indeed, by 1, use an $AA$ in a fixed scaled interval
sufficiently far to the left of the origin. Its run also ends
at bounded scaled distance, since the local maximum run is
bounded in units of $R$ even after rescaling. Choose it far
enough left that its last index $J$ is at most $-4R$ in
coordinates relative to the origin. Reflect the interval
representing zero by (1). Its maximal extension has normalized
length tending to one and ends at scaled distance greater than
two to the left. Pass to a subsequence for its endpoint limit,
which belongs to $E$ by the simultaneous selection above.

Every distance $d>1$ between elements of $E$ produces the
distance $d-1$ by (2). Separation implies each such distance
is an integer, and in particular there is a distance two.
In leftward coordinates translate that pair to $0,2$. Now
the rule is $x<y\Longrightarrow 2y-x-1$ belongs to the set for
any two members. This gives $3,5,6,7$ in turn, using the
pairs $(0,2),(0,3),(3,5),(2,5)$. From $n-2,n$ we obtain
$n+1$, so there are arbitrarily long strings of consecutive
integers.

### Coloring the narrow gaps

Take an arbitrarily large fixed number of consecutive elements
of $E$ and their representing high intervals $[s_j,e_j)$ in
order. Each interval has length $(1+o(1))R$ and the nonempty
intervening gaps $[e_j,s_{j+1})$ have length $o(R)$. Ignore the
first gap. No remaining gap has two consecutive letters greater
than $A$. Otherwise choose one of the two, at $k$, of the parity
of $e_{j-1}$. The midpoint lies deep in $[s_j,e_j)$ and has
letter $A$ by 3. Since $e_{j-1}$ is low this gives $123$.

Set $K=K(2)\ge2$. For each remaining gap find
$u_j\in[s_{j+1}-K,s_{j+1})$ preceded by at least two copies of
some $c_j\le A$ and with letter strictly below $c_j$ at $u_j$.
For gaps shorter than $K$ take $u_j=e_j$ and $c_j=A$.
Otherwise take a doubled letter in the last $K$ positions of the
gap and extend to its downward exit. Its letter is at most $A$
by the preceding paragraph, and a run reaching the end of the gap would have
to exit upward or have letter $A$ at the last low site. Thus
the exit is in the gap.

All letters in $[s_j,u_j-K-2]$ are at least $c_j$. Otherwise take
a lower letter at $p$ there, necessarily $p\ge e_j$. Its reflection
about $u_j-1$ lies in $[s_{j+1},s_{j+1}+o(R)]$ and starts with
two high letters. This gives $123$.

Color the indices by $(c_j,u_j\bmod (K+5))$. The fixed string of
elements of $E$ can be taken long enough for a monochromatic
three-term progression $a,b',c$ among the remaining gaps, by
van der Waerden. Write $C_*=c_a=c_{b'}=c_c$. Take
$$
       i=u_a,\qquad j=u_{b'}-1,\qquad k=2j-i=u_c+\Delta-2,
       \qquad \Delta=2u_{b'}-u_a-u_c.
$$
Here $\Delta=o(R)$ and is a multiple of $K+5$. If zero, $k$
starts with two copies of $C_*$. If positive, $k$ starts with
two high letters in the next interval. If negative, both its
first letters lie in $[s_c,u_c-K-2]$, so are again at least
$C_*$. In all cases the first letter at $i$ is lower than $C_*$
and the reading at $j$ starts with $C_*$ followed by a lower
letter. Thus $123$ occurs, a contradiction.

## Disjoint witnesses or extreme words in the same window

Let $D=4P$, let $h\ge1$ be an integer and keep the original
ungrouped $N,L$. For a base-$b$ expansion consider the true
fractional tails at the starts of readings. Whenever $N/(L+h)$
is large enough, there are $\gg_b N/(L+h)$ disjoint subintervals
with the following alternative **in each**.

* Every order occurs on $D$-digit readings, with the three tails
  separated pairwise by at least $b^{-D-h}$ for the witnesses
  of each order.
* Both $0^h$ and $(b-1)^h$ occur inside the subinterval.

Indeed subdivide into pieces of length $\lceil (C_b+1)L\rceil+h$.
Use the finite result in each piece reserving $h$ places on the
right. If two differently ranked tails are closer than $b^{-D-h}$,
their $D$-digit cylinders must be adjacent and each tail is within
that distance of the common endpoint. Hence the next $h$ digits
in the lower cylinder are all $b-1$ and those in the upper cylinder
are all zero. In either case all six orders occur in the piece.

For $\pi$ on proportional windows this applies for every $h=o(N)$.
In particular failure of uniform positive separation for one order
on arbitrarily large such windows would force both extreme words
at each fixed length in arbitrarily many disjoint pieces of the
same windows. Nothing here proves that separation fails.

For a control, fix any digit to omit. Take independent fair
choices between two nonadjacent decimal digits avoiding that
digit. Almost surely the longest stretch of
any of the finitely many tested periods in a prefix of length $N$
is $O_b(\log N)$ by the union bound on dyadic prefixes. For a fixed
period $p$ and a fixed start the probability for length $r>p$ is
$2^{p-r}$. At a first differing digit the gap of at least two
leaves separation at least $10^{-D}$ for unequal $D$-digit prefixes.
