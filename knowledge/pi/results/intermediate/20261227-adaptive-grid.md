# Positive decimal shifts through nearly twice the logarithm

**Label** — `proof sketch`, with the same repeated-coefficient input
from [Darling's Theorem B](https://hexagonmath.org/2612.03455v1) as in
the [longer-word result](20261227-longer-shifts.md). All logarithms
are to base ten unless indicated. Fix an integer $G\ge1$. For every
sufficiently large $N$ and every integer
$$
      1\le k\le 2\log N-11\log\log N
$$
every open decimal cylinder of length $10^{-k}$ contains a sum
modulo one of exactly $9k$ values $x_i=\{10^i\pi\}$ at distinct
starts in $[N,2N)$ mutually spaced by at least $G$.

For each fixed $0<\epsilon<1$ and $k\le(2-\epsilon)\log N$ one can
even restrict to $O_{G,\epsilon}(k)$ possible starts fixed before
the target. We do not obtain this linear bound uniformly as
$\epsilon\to0$.

The previous construction used the many different prefixes in a
single interval to supply factors of five. Here we first choose
the final grid and round onto it, so both primes can be used.
We then group consecutive levels according to the number of
well-populated cosets. A dense initial segment can cost just two
shifts, regardless of its length.

Use the [previous result](20261227-longer-shifts.md) for $k\le(7/6)\log_{10}N$. Henceforth
$k\asymp\log N$. Put
$$
 D=k+\lceil\log(1000k)\rceil,\qquad B=432G .
$$
Divide the window into $8B+2$ comparable intervals and trim $G$
starts at each end. Reserve one interval $J$ for single shifts, one
for padding and $8B$ for pairs. By the
[choice between coverage and many words](20261227-longer-shifts.md#a-choice-between-coverage-and-many-words)
we may assume at least $N/k^2$ distinct length-$D$ words start in $J$.
That argument uses only $k\asymp\log N$ and $|J|\gg_G N$.
Since $10^D=o(N^2)$, each pair interval supplies a
[two-shift conflict](20261227-longer-shifts.md#two-shift-conflicts-and-the-grid-orders)
with $4k+10$ backward levels available. At each level $j$ either
option costs two shifts and differs from its adjusted value by at
most $10^{-D-j}$. These two inputs use Darling's separation for
two and four signed powers of ten respectively.

## A chain of grid orders

Write $H_m$ for the subgroup of order $m$ on the circle. In each
pair interval the adjusted differences have orders $o_j$ with
$o_0=1$, $o_j\mid10^j$ and $o_j/o_{j-1}=\gcd(10,o_j)>1$.
The factors divide their successors. They start with a run of twos
or fives and continue with tens. Let $\tau$ be the length of the
run, positive for twos and negative for fives, zero for all tens.
Use signed infinity for a run lasting all available levels.

Start at $m=1$. At $m=2^x5^z$ take the first $j$ with $o_j\nmid m$
in each interval. The corresponding difference modulo $H_m$ has
order
$$
 g=o_j/\gcd(o_j,m)=
 \begin{cases}
 2&x-z<\tau,\\
 5&x-z>\tau,\\
 10&x-z=\tau .
 \end{cases}
$$
Indeed for $\tau\ge0$ the two exponents in $o_j$ are
$j,\max(0,j-\tau)$, with the analogous reversed formula for
negative $\tau$. For each step list $B$ intervals giving the chosen
$g$, then replace $m$ by $mg$. The listed levels in each interval
increase strictly since its listed $o_j$ now divides $m$.

Choose the lower median $\tau_*$ among the $8B$ profiles. Drive $x-z$ toward it
by factors of two or five, using the at least $4B$ profiles at or
beyond the median in that direction. Upon reaching a finite median,
if at least $B$ profiles equal it, use those for factors of ten.
Otherwise at least $B$ profiles lie strictly on either side. Use
a two from above the median and a five from below, repeating this
cycle. Stop when $m\ge10^D$, testing only at completed cycles
if alternating. The final order $M$ satisfies
$10^D\le M<10^{D+1}$. There are at most $\lceil\log_2(10^D)\rceil+1
<4k+10$ steps for large $k$. At step $s$ the old order divides
$10^{s-1}$, whereas $10^{s-1}$ times the level-$s$ difference is
the nonzero level-one difference, so the required level exists.

We therefore have at most two runs, each with a constant ratio
$b\in\{2,5,10\}$ counting a two-five cycle as a single ten.
For a step of ratio $g$ we may use up to $g-1$ binary choices from
its list at cost two each. Their differences generate that step's
quotient. The full supply always fills the quotient up to translation
since adding a generator increases every nonempty proper subset
by at least one. Its cost is at most $18\log g$.

## Filling several levels at once

Consider the quotient $H_{mQ}/H_m$ of order $Q=b^s$ formed by
$s$ consecutive levels in a run. In addition to the binary choices
suppose we have a set $B$ (local notation) of $d$ options in that quotient, available
up to translation in each of 16 independent single-shift slots.
We may use any number of those slots from zero to 16. Put
$\delta=d/Q$. For $\delta>3/4$ two copies suffice by intersection.
For $\delta\le3/4$, assume that if $s\ge2$ the projection of $B$
modulo $Q/b$ has density above $3/4$. We claim that we can fill
the whole quotient at cost at most
$$
                         18\log(1/\delta).
 \tag{1}
$$

### Elementary growth bound

Let $B$ contain zero and generate a finite cyclic group $H$ of
order $Q$, with $d=|B|<Q$. Put
$$
 \kappa=\min_{\varnothing\ne X,\ X+B\ne H}(|X+B|-|X|).
$$
There is a subgroup $J$ attaining this minimum. Indeed choose a
minimizer $X$ of smallest size $u$. Put $Y=H\setminus(X+B)$.
Then $Y-B$ misses $X$, so $-Y$ is also admissible and has
growth at most $\kappa$. Thus $|Y|\ge u$ and $2u+\kappa\le Q$.
For two intersecting translates of $X$ let $I,U$ be their
intersection and union. Then $I$ is admissible and
$$
 |U+B|+|I+B|\le2(u+\kappa),\qquad
 |U+B|\le 2u+\kappa-|I|<Q.
$$
Hence both are admissible and both attain the minimum. Minimality
of $u$ forces the translates to coincide. Translating $X$ to
contain zero now makes it a subgroup $J$.

Write $j=|J|$ and let $e$ count classes of $B$ modulo $J$.
Generation gives $e\ge2$. In particular
$$
 \kappa=(e-1)j\ge ej/2\ge d/2 .
$$
Consequently $1+\lceil(Q-d)/\kappa\rceil$ copies of $B$ suffice
to fill $H$, since each further copy either fills it or increases
size by at least $\kappa$.

### One step

For $B\subseteq\mathbb Z/b\mathbb Z$ of size $1\le d\le3b/4$
the costs below suffice, using one-step binary choices and copies
of subsets of $B$.

| $b$ | $d=1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | | | | | | |
| 5 | 8 | 4 | 2 | | | | |
| 10 | 18 | 9 | 8 | 7 | 3 | 2 | 2 |

Every entry $c$ satisfies $c\le18\log(b/d)$, equivalently
$10^c d^{18}\le b^{18}$. Adding a binary choice whose difference
is a generator increases size by at least one until the group
is full. This proves the first column by applying the rule in
each quotient. Two copies of a set of size above half the group
suffice by intersection with every translate of its negative.
For $b=5,d=2$, four copies suffice by the generator rule.

For $b=10$ the binary supply can also fill the quotient by a
subgroup of order two or five at cost eight or two respectively.
For a split step use the substep carrying the prime of the quotient.
Indeed its difference has order divisible by that prime in the
group of order ten.

For $b=10$ and $2\le d\le4$, if $B$ contains a generator difference,
take one copy of $B$ and $10-d$ copies of the corresponding
two-element subset. Otherwise $B$ is in one parity class or one
class modulo five. To see this, if two elements have opposite parity,
they must agree modulo five, and every other element has opposite
parity to at least one of them. In a class modulo five, one copy
fills the subgroup of order two up to translation, leaving cost eight.
In a parity class, four copies for $d=2$ or two for $d\ge3$ fill
the subgroup of order five up to translation, leaving cost two.
For $d=5$, if $|B+B|>5$, then three copies suffice by intersection.
Otherwise all translates $B+b'$ with $b'\in B$ coincide, so $B$ is
a coset of the subgroup of order five. Indeed its stabilizer contains
$B-B$ and has order at most five. One copy then leaves cost two.

### Several steps

Translate $B$ to contain zero. The table handles $s=1$.

Suppose $s\ge2$. The projection modulo $Q/b$ has density above
$3/4$. Hence $\delta>3/(4b)$ and $B$ generates the group, since
any proper subgroup lies in the multiples of a prime dividing
$Q/b$. If $\delta>1/2$, two copies suffice, and
$2\le18\log(4/3)$. For $1/8\le\delta\le1/2$ the growth bound
gives at most
$$
 1+\lceil 2(1/\delta-1)\rceil \le 2/\delta
 \le 18\log(1/\delta)
$$
copies. The last inequality follows by concavity of
$18\log t-2t$ on $[2,8]$ and its positive endpoint values.

It remains to consider $\delta<1/8$. Necessarily $b=10$,
$Q\ge100$ and $\delta>3/40$. In the growth bound if $j=1$,
then $\kappa=d-1\ge13Q/200$. Otherwise put $q=Q/j$. The
projection modulo $q$ still has at least as many classes as
the projection modulo
$$
 \gcd(q,Q/10)=q\gcd(j,10)/10\ge q/5 .
$$
Projection to any divisor of $Q/10$ preserves the lower density
bound $3/4$. Thus $e\ge3q/20$ and $\kappa\ge ej/2\ge3Q/40$.
In both cases the number of copies needed is at most
$$
 1+\left\lceil\frac{37/40}{13/200}\right\rceil
 =16<18\log 8 .
$$

In every case we use at most 16 single-shift slots. The construction
only specifies which binary slots to use. It works for all assignments
of their generator differences, so the spacing constraints may be
imposed afterwards.

## Rounding and choosing the block lengths

Choose one start in $J$ for each length-$D$ word, then a most
frequent residue of those starts modulo $G$. Replace $x_i$ by
$\lfloor M x_i\rfloor/M$ and retain one start per distinct mark.
There are at least $N/(2Gk^2)$ marks, since a mesh cell meets at most
two length-$D$ prefix cells.

Read the chain backwards, beginning with all marks in $H_M$.
Suppose the current coset has $n$ marks. Within the current run,
test successive lengths $s=1,2,\ldots$ subject to
$$
      Q=b^s\le n/(1000 k^2)
$$
and, for the linear bound on the number of starts only, $s\le\ell$
for a fixed integer $\ell$ chosen below. If even $s=1$ fails, stop
the entire selection. For a test split the current coset into the
$Q$ cosets of the subgroup $s$ levels down. Count a child as large
if it contains at least $n/(kQ)$ marks. Write $d$ for the number of
large children.

Stop this block at the **first** $s$ for which $d/Q\le3/4$, or at
the last permitted test if no such drop occurs. Take the large
children as the set $B$ of options up to translation. Projection
to $Q/b$ classes merges the children in groups of $b$. Each child
large at the previous test has at least one large descendant since
the threshold is divided by $b$. Consequently the hypothesis of
(1) holds at every drop. If there is no drop, pay two shifts.

Proceed into a largest child, resetting the tests at its new size
$n'$. The small children together contain at most $n/k$ marks, so
$$
                  n'\ge(1-1/k)n/d .
$$
There is one early exit. If a block ends without a drop and the
size bound would forbid the next length, finish the entire selection
here. Indeed $n<1000bk^2 Q=O(k^2d)$ in this case. Use the original
binary choices throughout any remaining levels.

There are at most $4k+10$ blocks. On reaching the end of the chain
the final coset contains at most one mark. At a failed first test
there are $O(k^2)$ marks, and at the early exit we have the displayed
bound on $n$ including that last $d$. Multiplication of the size
inequalities therefore gives
$$
       \sum_{\text{selected blocks}}\log d
             \ge \log N-4\log k-O_G(1). \tag{2}
$$
The loss from all factors $1-1/k$ together is bounded.
Without the optional length cap there are at most two blocks
without a drop, since each ends a run or the entire selection.
With the cap there are at most $(4k+10)/\ell$ additional such blocks.

Reserve a distinct physical start for each large child in each
required single-shift slot. Work from the initial coset down the
selected chain. Each earlier slot has used at most **one** mark in
any current child because these partitions are nested. At most
$16(4k+10)$ such marks have been used, whereas each large child
contains at least $1000k$. Greedy reservation is therefore possible.
The common residue gives the spacing within $J$. With the optional
cap each slot reserves at most $10^\ell$ starts.

## Spacing and precision

Assign all required binary choices by the
[separated assignment argument](20261227-shift-choices.md#assigning-separated-starts).
Each interval has at most nine candidate slots per listed level.
The two separated subintervals supplying its two shifts give at
most five offsets for a conflict, zero and both signs of the two
start differences. Thus each candidate excludes at most
$9\cdot5(2G-1)<90G$ others in that interval, and $B>4\cdot90G$.
The single-shift and padding intervals are disjoint from all these
choices with the prescribed margins.

Proceeding forwards, each block supplies every coset of the preceding
grid up to a common translation, hence gives the whole enlarged grid.
By (1) and (2) the cost, including the original choices on any
remaining levels, is at most
$$
 18\log M-18\sum\log d+O(1)
 \le18k-18\log N+90\log k+O_G(1)
$$
without the optional cap. This is less than $9k$ since
$k\le2\log N-11\log\log N$. With the cap, add $8k/\ell+O(1)$.
For $k\le(2-\epsilon)\log N$ take $\ell\ge 2/\epsilon$ so the
extra cost is at most $8\epsilon\log N+O(1)$, still leaving slack.

Pad to exactly $9k$ with fixed starts spaced by $G$ in the reserved
interval, translating the grid. Its maximum gap is $1/M\le10^{-D}$,
and the total approximation error is at most $9k10^{-D}\le
0.009\cdot10^{-k}$. Every target trimmed by this error at both ends
still contains a grid point. Under the optional cap, the union of
all options and padding has size $O_{G,\epsilon}(k)$ and is fixed
before the target.

The factor two here comes from the count of available **pairs**
of starts. No optimality is claimed. This result is about positive
sums with a growing number of terms and supplies no prescribed word
in the unmultiplied digits of $\pi$.
