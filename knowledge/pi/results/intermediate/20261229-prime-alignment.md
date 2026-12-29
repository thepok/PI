# Prime aligned menus from recurrent complexity

**Label** — proof sketch. Use the fractional digits of any irrational in
base $b$, in particular $\pi$. Write $R(n)$ for the number of recurrent
length-$n$ words and $K_m$ for the number occurring infinitely often
at positions divisible by $m$ at length $m$, the recurrent digits in
base $b^m$. Let $X$ be the two-sided shift of limits of windows around
positions tending to infinity. Its language is the recurrent language.
It need not have a dense orbit.

For a prime $p$ set $k_p$ equal to the **minimum**, over starting
residues modulo $p$, of the number of recurrent length-$p$ words
at that residue. Thus $k_p\le K_p$. The lower bound below works
simultaneously for all residues.

* If $R(n)-n$ is unbounded, either
  $\limsup_n(R(n)-3n/2)=+\infty$ or there are arbitrarily large dyadic
  $Q$ such that
  $$
  \sum_{p\le Q\ \mathrm{prime}}\log^+\frac{p}{k_p}
      \le \log Q+O(\log\log Q).                                      \tag{1}
  $$
  Thus for any fixed $0<\eta<1$, all but $O_\eta(\log Q)$ of these
  primes have at least $(1-\eta)p$ recurrent digits in base $b^p$.
  This applies in particular to unbounded sublinear excess.
* If $R(n)-n$ is bounded, either $K_p=R(p)\ge p+1$ for every sufficiently
  large prime, or $X$ consists of one periodic orbit and one other
  orbit, periodic on both sides outside a finite interval, with the
  same periodic orbit at both ends.
* If any word fails to have a limiting frequency uniform over all long
  intervals, then $R(n)\ge 2n-O(1)$.

The first alternative in the first assertion and the last possibility
in the second assertion have not been excluded for $\pi$. The aligned
conclusion in (1) holds whenever $R(n)=O(n)$ and $X$ has a nonatomic
invariant probability.

## A critical cut and simultaneous restrictions

In a bi-infinite word call a cut $Q$-critical here if it is not the
centre of any square of arm length $1,\ldots,Q$. For a shift-invariant
nonatomic probability $\mu$ on $X$ let $e_Q$ be the probability of such
a cut somewhere in $[-2Q,2Q)$. Infinitely many $Q=2^j$ satisfy
$$
                          e_Q\ge 1/j^2.                           \tag{2}
$$
Otherwise, by Borel–Cantelli, almost every word has
no such cut inside $[-2Q,2Q)$ for every sufficiently large dyadic $Q$.
By the [critical factorization theorem, Theorem 3](https://users.utu.fi/harju/articles/PreWeinbaum.pdf#page=2)
this interval then has a period at most $Q$. Indeed its critical
factorization in the usual finite-word sense has local period equal
to the least period of the interval. Any actual square across that
cut, even one extending outside the interval, bounds this local period
above by its arm length. Consecutive nested intervals of lengths $4Q$
and $8Q$ now have periodic continuations agreeing over at least the
sum of their periods, so the continuations coincide by Fine–Wilf.
This forces a periodic point almost surely, impossible by nonatomicity.

Fix a word $W$ of length $6Q$ covering $[-3Q,3Q)$ and designate
its leftmost such cut in $[-2Q,2Q)$, if present. The word determines
the test at every cut there. For $p\le Q$,
the $p$ length-$p$ words beginning at offsets $-p,\ldots,-1$ from the
cut are distinct. Equality at $-i,-j$ with $1\le i<j\le p$ gives a
square of arm $j-i$ centred there, by comparing the last $j-i$ symbols
before the cut with the first $j-i$ after it. Each residue of the cut
modulo $p$ selects precisely one of these words at a start of the chosen residue minimizing the count for $p$.
Thus all sufficiently late occurrences of $W$ have cut in at most
$\min(p,k_p)$ residues. The Chinese remainder theorem bounds their
upper density on long intervals by
$$
                         \prod_{p\le Q}\min(1,k_p/p),                 \tag{3}
$$
over primes. The bound passes to every element of $X$, since each
finite segment can be copied arbitrarily late and the same residue
restrictions apply up to translating the segment. More explicitly
the density error on an interval of length $L$ is at most
$\prod_{p\le Q}p/L$ with $Q$ fixed. Averaging over $\mu$ and letting
$L\to\infty$ bounds $\mu([W])$ by (3). Summation over $W$ gives
$$
                 e_Q\le R(6Q)\prod_{p\le Q}\min(1,k_p/p).
$$
Together with (2) this gives (1) under $R(n)=O(n)$.

In fact the linear hypothesis can be dropped for primes in
$[Q/2,Q]$, with $7\log Q+O(\log\log Q)$ on the right. If even one prime
there has $k_p<p$, each recurrent $2Q$-word is covered by at most
five aligned $p$-blocks and an offset, whence $R(2Q)\le p k_p^5\le Q^6$. Use (3) on each length-$2Q$ word with central cut
then take the union over the $4Q$ possible cuts.
If none does, the restricted sum is zero.

## Which recurrent shifts have such a measure?

The graph of recurrent $n$-words linked by recurrent $(n+1)$-words is
strongly connected. Discard all transient words of these sizes in the
original sequence and use paths between arbitrarily late occurrences.
The graph cannot be a cycle, by irrationality. Hence
$R(n+1)-R(n)\ge1$.

Assume $\liminf(R(n)-2n)=-\infty$. Infinitely many of these graphs
have just one vertex of outdegree two and all others of outdegree
one. Every cycle must visit that vertex, so $X$ cannot contain two
distinct periodic orbits, whose long words would be disjoint.
If $X$ contains an infinite minimal subsystem $Y$, then $X=Y$.
Indeed a word $v$ outside $Y$ recurrent in the original sequence
would occur just before arbitrarily long $v$-free stretches, by
taking the last occurrence before long copies from $Y$. Placing
this last occurrence at each possible offset in an $n$-word gives
$n-|v|+1$ distinct recurrent words outside $Y$, distinguished by the
rightmost start of $v$. Add the $n+1$ or more from $Y$.

In the minimal infinite case Boshernitzan's theorem gives unique
ergodicity. In the remaining case all minimal subsystems are periodic,
so there is a unique periodic orbit. A nonatomic ergodic measure would
have a generic point which is not uniformly recurrent and is not
eventually periodic in both directions. Its orbit closure has
complexity bounded by $R$, contradicting
[Ormes–Pavlov, Theorem 1.5 and the preceding discussion](https://arxiv.org/pdf/1907.06626#page=2).
Consequently $X$ again has a unique invariant probability. Every
limit of empirical measures on arbitrary long intervals of the
original sequence is invariant and supported on $X$. This proves
the frequency assertion.

Under the stronger hypothesis $R(n)\le3n/2+O(1)$, in this periodic
case [Ormes–Pavlov, Theorem 1.2](https://arxiv.org/pdf/1907.06626#page=2)
forces every nonperiodic point to be eventually periodic at both ends.
There can be only one such orbit. In each of two putative orbits mark
the nonempty finite set of positions where symbols disagree with
their translates by the background period. Each orbit contributes
$n-O(1)$ distinct words containing all those marks, distinguished by
the offset of the first mark. For large $n$ these families are
disjoint if one includes fixed margins around the marks large enough
to distinguish the two points aligned at the first mark. This
contradicts the bound on $R$. Conversely the single nonperiodic orbit
and the periodic background give $R(n)\le n+O(1)$, since only
$n+O(1)$ starts can meet the finite transition. The recurrent shift
cannot consist solely of a periodic orbit by strong connectivity and
irrationality. This proves the first assertion.

## Bounded excess in the minimal case

Here $R(n+1)-R(n)=1$ eventually. The gcd $g_n$ of directed cycle
lengths in the recurrent graph is then eventually constant. To see
this, the next graph has the edges of the present graph as vertices.
If the unique outdegree-two and indegree-two vertices differ, all
$R(n)+2$ consecutive edge pairs occur by the count. The cycle gcd is
unchanged. If they coincide the graph is two return loops of lengths
$a,c$ meeting at that vertex. Exactly one of the four turns there
is removed and the two mixed turns are required by connectivity.
The new graph admits cycles of lengths $a+c$ and one of $a,c$.
All its cycles project to closed walks in the old graph, so again
the gcd is unchanged.

For a prime $p$ not dividing the final gcd, $S^p$ is minimal on $X$,
where $S$ denotes the shift. Otherwise the translates by $S$ of a
minimal $S^p$ subsystem give a clopen partition into $p$ phases, since
they coincide or are disjoint and $S$ is minimal. The phase would be
determined by a sufficiently long finite word around the origin, forcing
$p$ to divide every cycle length in every sufficiently large graph.
Minimality of $S^p$ makes every word appear in each residue, also
in the original sequence by taking limits at aligned starts. This
proves $K_p=R(p)$.

## Why the Diophantine exponent does not close the gap

For $R(n)=n+o(n)$ each irrational limit of the shifts
$\{b^j\pi\}$ would have irrationality exponent at least $11/5$
by [Bugeaud–Kaneko–Kim, Theorem 1.3](https://arxiv.org/pdf/2510.17177#page=3),
since its ordinary complexity is bounded by $R$. The same bound on
the limit of the complexities does not apply to the original expansion.
In fact the [integer Subspace Theorem control](20261227-sparse-subspace.md)
can realize **any** prescribed infinite minimal recurrent shift on
decimal digits, including ones with unbounded sublinear excess.

Here are details under exactly the specialization input of that
control. Use its notation $P(z)$ for the full integer theorem over
$F(z)[i]$ and transcendence over $F$. Start with the right half of
any element of the chosen minimal shift $Y$. For each $k$ choose a
right-special $k$-word and two return paths from it to itself that
begin with different edges. Such paths exist by the recurrent graph.
By minimality, in every sufficiently long interval one can find the
two types of departure, in order, and a later return. Split at the
three occurrences of the vertex. Swapping the two resulting closed
walks gives a different word of the same length and with the same
boundary $k$-words. Every $(k+1)$-word remains legal in $Y$. One can
require the three starts to be at least $k$ apart. Thus there is a
finite bound $B_k$ on the interval needed for this choice.

In each band $[2^j,2^{j+1})$ take $t_j$ disjoint evenly spaced
intervals of length $B_{k_j}$ and independently choose between the
two versions in each. For any prescribed nondecreasing $f\to\infty$
one may take $t_j,k_j\to\infty$ slowly enough that
$t_j B_{k_j}\le\min(f(2^j),j)$. All resulting points have recurrent
language contained in $Y$, hence equal to it by minimality. At most
$O(f(N)\log N)$ digits through $N$ have changed.

To check the arithmetic claim, use the [conditional prefix proof](20261227-sparse-subspace.md#a-conditional-bound-on-a-finite-prefix).
The only geometric inputs to its prescribed-sites argument still hold.
The largest spacing through depth $L$ between first differing positions
of successive patches, including the initial and final gaps, is $o(L)$
by $t_j\to\infty$. Given any allowed prefix, each subsequent first
difference is a fresh fair bit. Hence allowed cylinders of equal depth
have equal conditional mass, halved exactly at these positions. After
depth $L$ use the same free continuation as there. This gives the
same ball and interval estimates. After $O_D(1)$ such bits there
are at least $2D+1$ occupied decimal cells at a common depth
$m+O_D(g)$ for conditioned length $m$ and maximum gap $g$. Take
every other occupied cell for the $D+1$ interpolation points. This
avoids any ambiguity from adjacent cells. For the algebraic exclusion
tests use the whole decimal cell of the prefix. Each target belongs
to at most two such cells, still of conditional mass $o(1)$.
The same finite-stage avoidance therefore gives a branch with $P(z)$.
Its ordinary complexity divided by $n$ tends to infinity by two-shift
separation. When $Y$ is a proper subshift we can also force
nonrecurrence by replacing the first few digits by a word absent
from $Y$. This preserves the recurrent language and $P(z)$,
since the replacement adds a rational constant. For the full
shift every word necessarily recurs.

For a specific choice of $Y$, [Creutz–Pavlov, Corollary D](https://arxiv.org/pdf/2308.14901#page=4)
allows a minimal shift with $R(n)/n\to1$ and a dyadic odometer factor.
Its excess tends to infinity, since bounded excess would give a fixed
cycle gcd divisible by every power of two by the phase argument above.
Their construction uses binary substitutions. This supplies a control
in the unbounded sublinear regime as well as the usual Sturmian case.
