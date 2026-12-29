# Ordinary word complexity or identical blocks on additive cubes

**Label** — proof sketch. Use the
[short-window estimate](20261228-mask-bases.md#a-short-digit-window)
for the fractional digits of $\pi$ in a fixed integer base $b$, indexed
from zero. Write $p(n)$ for ordinary factor complexity, counting even
words occurring just once. Put
$$
 H(X)=\frac{\sqrt{\log X}}{\log\log X},\qquad G(X)=H(X)\log X .
$$

Here is a quantitative lower bound in the case of few additive
coincidences. Fix $r\ge1$ and a background digit $a$. If, on a tail,
every integer has **fewer than $2^r$ unordered representations as the
sum of two distinct positions with digits different from $a$**, then
$$
                  p(n)\gg_{b,r} n H(n)^{1/r}                    \tag{1}
$$
on a set of positive lower logarithmic density. More precisely,
for every fixed $0<\eta<1$ the lower logarithmic density can be
taken at least $(1-\eta)/r$ with the implied constant in (1)
allowed to depend on $\eta$ as well. In fact (1) holds if
the number of disjoint configurations of $2^r$ such representations
in the first $X$ digits is $o(G(X))$. A configuration uses $2^{r+1}$
distinct positions. Different configurations may have the same sum.
For example $r=1$ allows a Sidon marker set and $r=2$ allows three
representations per sum. No hypothesis about the sizes or ordering
of individual gaps is imposed.

The restriction can instead be imposed on changes at any fixed lag.
These assertions are conditional on the arithmetic input
above. The general quantitative rate for $p(n)/n$ remains open.

## What is forced without the representation hypothesis

For every sufficiently large $X$, one of the following holds, with
constants allowed to depend on $b,r$.

* There are $\gg\log X$ dyadic lengths $n\in[X^{1/2},X]$ with
  $p(n)\gg n H(X)^{1/r}$.
* Inside $[X^{1/2},X)$ there are $\gg G(X)$ families, each consisting
  of **$2^r$ identical words** of length $L\ge X^{1/2}$ at starts
  $$
                u+\sum_{\nu=1}^r e_\nu d_\nu,\qquad
                         e_\nu\in\{0,1\},                         \tag{2}
  $$
  with positive $d_\nu$. All the word intervals are disjoint, within
  and across families. The length and the steps may vary. Each word
  has at least two positions carrying digits different from $a$,
  simultaneously for every $a$, and at least two internal changes
  at each lag $1\le l\le L/20$. In fact each of its two halves has
  both properties with at least one witness.

For any one of these tests choose offsets $v,w$ in the two halves.
The positions obtained by adding either offset to (2) are all
distinct. Pair the $v$ offset on each copy with the $w$ offset on
the complementary copy. This gives $2^r$ unordered representations
of $2u+\sum d_\nu+v+w$. Thus the second assertion forces the stated
configurations with disjoint supports. Even $o(G(X))$ substitutions
cannot destroy them all. For (1), dyadic successes extend to all
lengths in $[n,2n)$ by monotonicity of $p$. One can apply the
alternative at $X/2$ to keep these intervals below $X$.

## A density argument for nested copies

Here is the finite form. Suppose a word of length $P$ has no
subword of length at least $U$ with period at most a third its
length. Let
$$
             P=n_0>n_1>\cdots>n_r=L\ge 3U .
$$
If its complexities at these lengths satisfy
$$
                  p(2n_j)\le c_{r,\delta} n_{j-1}
                       \qquad(1\le j\le r),                    \tag{3}
$$
and $n_j/n_{j-1}\le c_{r,\delta}$, every subset of at least
$\delta P$ admissible starts of length-$L$ words contains all
the starts of a family (2) of identical disjoint words. Here
$0<\delta<1$ and $c_{r,\delta}>0$ is sufficiently small. In
particular, after deleting any starts, fewer than $\delta P$
remaining starts can fail to lie in such a family among the
survivors.

At a node of $T=n_{j-1}$ letters with at least $\eta T$ allowed
positions, take $n=n_j\le\eta T/8$ and consider all length-$2n$
intervals in the node. Count the allowed positions in the **first
half** of each interval. The incidence sum is at least
$\eta Tn-2n^2$. Indeed counting all length-$n$ intervals would
cost at most $n(n-1)$ incidences at the ends, and we omit the
last $n$ starts. Therefore at least $\eta T/4$ first halves have
$\eta n/2$ or more allowed positions. Two equal length-$2n$ words
have starts separated by more than $2n/3$. If
$p(2n)\le\eta^3 T/128$, pigeonhole and retain every third
occurrence to obtain $m\ge8/\eta^2$ disjoint copies of a common
word with good first halves.

In the coordinates of the first half each copy contributes a
subset of at least $\eta n/2$ allowed offsets. Two of these subsets
overlap in at least $\eta^2 n/8$ offsets by Cauchy–Schwarz. Indeed
the sum of ordered intersections, including the diagonal, is at
least $m^2\eta^2 n/4$, and the diagonal is at most $mn$.

Continue in their common first half with the intersection as
allowed positions. Each chosen pair contributes its positive
translation as one step in (2). Later choices are repeated
identically in both copies, preserving disjointness. At the last
level any retained offset in the first half has room for a
length-$L$ word by the matching second half. The constants can be
fixed by starting at $\eta=\delta$ and replacing $\eta$ by
$\eta^2/8$ at each descent.

## Arithmetic scales

Take $h=\lfloor c H(X)\rfloor$ with $c>0$ small. In
$[X^{2/3},X)$ there are $\gg\log X$ whole dyadic bands $[P,2P)$
in which every interval of length $\ge U=\lceil 4P/h\rceil$ has
no period through one third its length. This follows immediately
from the stated short-window estimate, or directly from its norm
bound with multiplier $b^l-1$ for period $l$. The cost of the
excluded bands is $O(h^2\log^2 h)$. At these bands set
$$
 k=\left\lfloor \frac{\log_2(h/32)}r\right\rfloor,\quad
 n_j=P\,2^{-jk},\qquad L=n_r .
$$
Then $L\asymp_r P/h$, $L\ge 3U$ and $L\ge X^{1/2}$ for large $X$.
Take $\delta=1/2$. Either one of the lengths $2n_j$ has
$p(2n_j)\gg_r n_{j-1}\gg_r n_j H(X)^{1/r}$, or every set of half
the starts (measured relative to $P$) supplies a family. Greedily
packing in the latter case gives $\gg_r P/L\gg_r h$ families,
since a chosen family rules out at most $2^{r+1}L$ starts. The
halves of each word have the required changes by the period
exclusion. Each dyadic success in the former case can be counted
at most $r$ times since $k$ is fixed across all these bands.
This proves the alternative.

To obtain the stated logarithmic density under the configuration
bound, use all complete dyadic bands in $[X^{\eta/3},X)$, choosing
$c$ small enough that at most $(\eta/3)\log_2 X$ bands fail the
period bound. The lower bound on $L$ changes to $X^{\eta/4}$, still
tending to infinity. Only $o(\log X)$ bands can give the disjoint
packing, since their supports are disjoint and each supplies order
$h$ configurations. At least $(1-\eta)\log_2 X/r$ distinct successful
dyadic lengths $n=2n_j$ therefore remain, for all sufficiently large
$X$. Each supplies the interval $[n,2n)$ below $X$ at a common
reduced constant, since $H(m)\le H(X)$ there. The reciprocal-length
weight of each interval is at least $\log 2$ (natural logarithm),
as needed.

### Growing dimensions

For existence of a single family per band one can omit the density
argument. On the good bands let $M=\max_{n\le X}p(n)/n$, set
$Q=\lceil 8M\rceil$ and take $s=\lfloor\log_Q(h/32)\rfloor$.
Starting with $T=P$, there are two equal words of length
$m=\lfloor T/(2M)\rfloor$ inside the current word since
$T-m+1>Mm$. Retain their first $\lfloor m/3\rfloor$ letters.
These copies are disjoint by period exclusion. The retained length
is at least $T/Q$ throughout $s$ iterations, since $T/Q\ge
32P/h$ and rounding costs at most two letters. The terminal word
therefore has at least $32P/h$ letters and gives a family of
dimension $s$. For instance if $M=(\log X)^{o(1)}$, the dimension
tends to infinity. In each band one sum then has at least $2^s$
representations by distinct markers, even on a tail with only
three recurring pairs. This computation is independent of the
constants in the fixed-dimensional packing.

## A three-pair comparison failing both alternatives

Consider a fractional decimal with one marker $1$ in the middle
third of each of the following tiles and zero elsewhere. For each
sufficiently large integer $j$ divide $[2^j,2^{j+1})$ into
$m_j$ nearly equal tiles, where
$$
 m_j=
 \begin{cases}
 \lceil j/\log j\rceil & j\text{ a square},\\
 \lceil(\log j)^2\rceil & \text{otherwise}.
 \end{cases}
$$
Use zeros on the initial segment. Require all positive marker
differences to be distinct. This can be done greedily, even
retaining two choices at each tile, since with $O(j^2)$ previous
markers only $O(j^6)$ positions are forbidden by a new collision.
The gaps tend to infinity and exactly three pairs recur. Their
marker count through $X$ is $\asymp G(X)$ by summing $m_j$ over
the squares, and the same order holds between any fixed positive
powers of $X$ with the implied constants allowed to depend on
the powers. There are no two representations of a sum by distinct
markers, so the second alternative fails at every order $r$.

For $2^j\le n<2^{j+1}$ outside $O(\sqrt J\log J)$ exceptional
indices $j\le J$ we have $p(n)\ll n(\log j)^2$. Indeed exclude
the indices for which $[j,j+3\log_2 j]$ contains a square, and
the first few indices. On the subsequent bands in this range
the tile lengths exceed $4n$ once the left endpoint exceeds
$C n(\log j)^2$ for a sufficiently large $C$. On all still later
bands the same holds even at square indices since
$m_k\le 2k$. Hence after $O(n(\log j)^2)$ digits every length-$n$
word has at most one marker, also across band boundaries.
This disproves (1) for the comparison at every fixed $r$.

The comparison can retain the
[integer Subspace Theorem property](20261227-sparse-subspace.md)
under that note's input. Choose the two branches with equal
conditional probabilities. In the conditional estimate there
at height index $k$, prefix length $2^{k+B}$ with fixed $B$,
the largest tile through that prefix is
$g\ll_B 2^k/(\log k)^2$ by $m_j\ge (\log j)^2$ eventually.
All cylinder and separation arguments use only the completed
tile choices, with the same bound on $g$. Thus the probability
bound $O(\exp(-c2^k/g))$ remains summable. In particular ordinary
first-repeat divergence and the order of the change count do
not give the alternative. The arithmetic used here for $\pi$
is the more local exclusion on many bands.

## Finite sharpness of the power

The exponent $1/r$ cannot be increased in a deduction on a single
band from the period exclusion alone. Here are binary examples with
isolated ones. Take $K\to\infty$ integral and $V$ sufficiently large
in terms of $K,r$. The length is $P=K^r V$. For each $0\le i<K^r$
with base-$K$ digits $i_0,\dots,i_{r-1}$, put one marker at
$$
        a_i=iV+\lfloor V/3\rfloor+\sum_{s=0}^{r-1} u_s(i_s),
         \qquad 0\le u_s(j)\le V/(4r).
$$
Choose the integer offsets to avoid all equalities of pair sums
which are not identities as affine forms in the offsets. This is
possible by a union bound, since each nonidentity excludes at most
one choice for one of the variables after fixing the others, or is
impossible. The same holds for pair differences by rearranging.

An equality of pair sums requires the same unordered digit pair in
each coordinate. Thus a sum has at most $2^{r-1}$ unordered
representations by distinct markers. If two length-$n$ words agree
at positive distance $d$, their markers match in increasing order.
Take the lowest differing coordinate $s$ in the indices of the first
matched pair, if any. In every matched pair the two digits at this
coordinate are fixed by the formal difference identity, while the
lower digits agree. Consequently there are at most $K^s$ consecutive
matched markers, and $d\ge K^s V-V/4$. The end margins before the
first and after the last marker each cost at most $2V$, so
$n\le d+5V$. With no marker $n\le 2V$. This excludes periods
through a third the length on all intervals of length $\ge 18V$.

Nevertheless $p(n)\ll_r K n$ at **every** length. For $n<V/2$
at most one marker is visible. Otherwise take the least $t\ge0$
with $K^t V\ge n$ and partition into cells of this length. Each
cell is one common lower-digit marker pattern translated by its
upper-digit offset in $[0,V/4]$. Windows inside cells therefore see
at most $K^t V+O(V)=O(Kn)$ words. For a window crossing a cell
boundary the difference of the two translations has at most $rK$
possibilities, by the carry index and old digit of the increment
of the upper index. For fixed difference, the starting point
relative to the first translated pattern has $O(n+V)$ choices.
The marker sets of both translated patterns stay inside their
cells, so this determines the word. With $U=18V$ the ratio $P/U$
is of order $K^r$, as claimed. This is a finite comparison for the
combinatorial step. No global arithmetic estimates are claimed for it.
