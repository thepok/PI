# Covering longer words with positive decimal shifts

**Label** — `proof sketch`, conditional on the repeated-coefficient form
of [Darling's Theorem B](https://hexagonmath.org/2612.03455v1). Fix an integer $G\ge1$. For every
sufficiently large $N$ and every integer
$$
  1\le k\le \frac{7}{6}\log_{10}N
$$
there is a set of $O_G(k)$ starts in $[N,2N)$, chosen before the
target, such that **every** open decimal cylinder of length $10^{-k}$
contains a sum modulo one of $9k$ values $x_i=\{10^i\pi\}$ at distinct
starts in this set mutually spaced by at least $G$. The selected starts
may be scattered through the window. We make no assertion here about
covering them by a bounded number of short intervals.

We use the [two-choice result](20261227-shift-choices.md) for $k\le\log_{10}N-O_G(1)$, so throughout
this improvement $k\to\infty$ and $k\asymp\log N$. Put
$$
 D=k+\lceil\log_{10}(1000k)\rceil,\qquad M=432G .
$$
Divide the window into $500+3M+1$ consecutive intervals of comparable
length, trimming $G$ positions at each end. Use 500 for individual
shifts, $3M$ for pairs of shifts, and one for padding. All lengths are
$\gg_G N$. We use Darling only to exclude
$$
 0<\left\|\pi\sum_{i=1}^{r}\sigma_i 10^{v_i}\right\|\le10^{-cN},
 \qquad r\le4,\quad \sigma_i\in\{-1,1\},\quad 0\le v_i\le2N,
$$
for every fixed $c>0$ and all large $N$, when the signed sum of powers
is nonzero. This follows by taking $S=\{2,5\}$, nearest integer $p$,
height at most $10^{2N+2}$, and exponent less than $c/3$.

### A choice between coverage and many words

On each of the 500 individual intervals $J$, either the common set
of $O_G(k)$ starts already exists there or there are at least $N/k^2$
different length-$D$ words starting in $J$. To see this, suppose the
number of such words is smaller. Run that finite argument inside
$J$, including its choice of starts before the target. All its
subintervals still have length $\gg_G N$. The only use of
$10^k\ll_G N$ needing replacement is the periodic block exclusion
following (4) of the two-choice note.

Indeed take the resulting interior $I$ with no deep conflict and
at most $B$ branching words at $D_0=k+5$. Here $D\ge D_0$ for large
$k$. There are at most $N/k^2+O(k)$ words of any positive length
at most $D_0$ with starts in $J$ or up to $O(k)$ places beyond its
right endpoint, by taking prefixes. A branching length-$t$ word,
$D_0\le t<D_1=2k+8$, begins with one of those $B$ branching words.
Its remaining length is at most $k+3$, so the number of possibilities
for the remainder is also at most $N/k^2+O(k)$. The same left-extension
count gives
$$
 p_{D_1}\ll_G k(N/k^2+k)=o(N).
$$
The periodic block contradiction now applies. The same contradiction applies
even if each assignment of pairs misses a different target. This
proves the choice. Henceforth take the many-word alternative
on all 500 intervals.

### Two-shift conflicts and the grid orders

In each of the $3M$ pair intervals use two separated subintervals of
lengths $\gg_G N$. Keep starts in their middle thirds. There are
$\gg_G N^2$ choices of $(i,j)$, one start in each, so $10^D=o(N^2)$
gives two different choices $(i,j),(i',j')$ with equal first $D$
digits of $\{x_i+x_j\}$ and $\{x_{i'}+x_{j'}\}$.

Shift both coordinates of both choices backwards simultaneously.
Within $\lfloor c_G N\rfloor$ steps, for a sufficiently small fixed
$c_G>0$, the preceding digits must differ. Otherwise the two values
after these steps agree for at least $\lfloor c_G N\rfloor$ digits.
This violates the separation estimate with four signed powers of ten.
Their signed sum is nonzero by uniqueness of decimal expansions with
digits 0 and 1, since the two subintervals are disjoint. Choose $c_G$
small enough to leave room for another $4k+10$ backward steps and
a margin of $G$ at each endpoint.

Thus each pair interval supplies two backward paths of sums, with
images agreeing to depth $D$ and different first preimage digits.
Make the images coincide as in the one-shift construction. At level
$j$ the true choice differs from the adjusted one by at most
$10^{-D-j}$. The difference of the two adjusted choices has order
$o_j$ with $o_0=1$, $o_j\mid10^j$ and
$o_j/o_{j-1}=\gcd(10,o_j)>1$. Each use of this binary choice costs
two physical shifts.

Construct a chain of orders starting at $m=1$ and stopping as soon
as $m\ge 2\cdot10^k$. At step $t$ one has $m\mid10^{t-1}$. In
each pair interval choose the least $j$ with $o_j\nmid m$. Such
$j\le t$ exists because multiplying the level-$t$ difference by
$10^{t-1}$ gives the nonzero first difference. Since $o_{j-1}\mid m$,
the quotient order $g=o_j/\gcd(o_j,m)$ belongs to $\{2,5,10\}$.
Select $M$ intervals with one common $g$ as the list available at
this step, and replace $m$ by $mg$. This determines the chain before
any slot assignment. It has at most $\lceil\log_2(2\cdot10^k)\rceil$
steps. Each listed interval's chosen $o_j$ now divides the enlarged
order, so its listed levels increase strictly.

In the absence of a cheaper construction, $g-1$ two-shift choices
from the list fill the quotient by the generator argument, at cost
$2(g-1)$ shifts. If $g=5$ and independent single-shift options fill
the quotient, no two-shift choice is needed. If $g=10$ and the
single-shift options fill the subgroup of order five in the quotient,
one listed two-shift choice suffices to fill the remaining quotient
of order two. In all cases a translated grid of the prescribed
enlarged order results.

Each listed level in a given interval is used by at most nine candidate
slots. For a fixed slot and candidate interval the incompatible slots
in that interval have levels within distance less than $G$ of its
level plus one of five offsets. These are zero and the two signs
of the start differences in each of the two separated subintervals.
Thus at most $9\cdot5(2G-1)<90G$ other slots are incompatible.
The assignment induction in the two-choice note works since $M\ge4\cdot90G$.
All physical shifts in any resulting choice are mutually spaced
by at least $G$.

### Using the individual words to supply factors of five

In each of the 500 individual intervals fix one occurrence for each
different length-$D$ integer $X=\lfloor10^D x_i\rfloor$. Retain a
most frequent start residue modulo $G$, then a most frequent residue
of $X$ modulo $2^D$. At least
$$
 L=N/(Gk^2 2^D)
$$
distinct integers remain in each interval. Refine them successively
by their residues modulo $5,5^2,\ldots,5^D$. At the end every class
is a singleton by coprimality. From the root follow a child of largest
cardinality at every step. Write $d_{u,j}$ for the number of nonempty
children in interval $u$ at the step refining modulo $5^{D-j}$ to
modulo $5^{D-j+1}$, so $j=D,D-1,\ldots,1$. Truncate immediately before the
first step whose largest child contains at most $5D$ integers, and
set $d_{u,j}=1$ for that and every subsequent step. The parent
at truncation contains at most $25D$ integers. The product of the
retained degrees is at least $L/(25D)$, since the largest child at
each step has at least the parent size divided by the degree.
Consequently
$$
 \sum_{j=1}^D \log(5/d_{u,j})
 \le \log(25D\,5^D/L)
 \le \frac{\log 10}{7}\,k+O_G(\log k).
$$
Here $\log$ without subscript is natural. The last bound uses
$\log N\ge (6/7)k\log 10$ and $D=k+O(\log k)$.

At every retained step reserve one representative of **every** nonempty
child. Work from the deepest retained step back toward the root.
Fewer than $5D$ representatives have been used at each stage. The
child followed along the path has more than $5D$ integers, and
its siblings are untouched. Thus all representatives are distinct.
The chosen start residue modulo $G$ gives the spacing within each
individual interval. For the approximations $X/10^D$ at one step,
subtract one fixed option from all options. The resulting multiples
of $1/5^j$ occupy distinct classes modulo the subgroup of order
$5^{j-1}$, by the common residue modulo $2^D5^{D-j}$ and distinct
residues modulo $5^{D-j+1}$.

When $g$ is divisible by 5 and the current grid order has 5-adic
valuation $j-1$ with $1\le j\le D$, these options retain exactly
the same distinct classes modulo the current grid. They fill the
factor of five, up to translation, with the following costs.

* If one interval has $d_{u,j}=5$, a single slot covers the factor of five.
* Otherwise if two intervals have $d_{u,j}\ge3$, use one slot from each.
  Their sets of at least three classes sum to the full group of order
  five, since any translate of one meets the negative of the other.
* Otherwise if four intervals have $d_{u,j}\ge2$, use one slot
  from each. Each offers two distinct classes with difference a
  generator, so four slots suffice.
* Otherwise use the original two-shift choices for this entire step.

### Budget and strict hits

Put $a=\log_{10}2$ and $c=\log_{10}5$. The final grid order is
less than $20\cdot10^k$. Each factor of two costs two physical shifts
when supplied separately. For $g=5,10$ through the $D$th factor of
five, each step uses a different level $j$. Sum the deficits of all
500 intervals. Their total is at most
$$
 E=\frac{500\log 10}{7}k+O_G(\log k).
$$
A step using the last of the four cases above has at least 497
intervals of effective degree one, so there are at most
$E/(497\log 5)$ such steps.

**Fewer than $D$ factors of five.** Charge $(2/a)\log_{10}g$ per
step. This covers $g=2$ exactly. The first three cases for a factor
of five cost at most four shifts for that factor and another two
if $g=10$, within the charge since $2c/a>4$. For the last case
the excess is at most $18-2/a$, since $8-2c/a$ for $g=5$ is smaller.
The total cost is therefore at most
$$
 \frac2a(k+\log_{10}20)+\left(18-\frac2a\right)\frac{E}{497\log 5}
 <8.99k
$$
for large $k$.

**At least $D$ factors of five.** Charge $18\log_{10}g$ per step
after the $D$th factor of five, covering $2(g-1)$ in all cases.
Up to and including that factor charge $18a$ per factor of two
and one per factor of five. The total charge is at most
$$
 18(k+\log_{10}20)-(18c-1)D\le (19-18c)k+O(1).
$$
The following row bounds hold for each of the first $D$ steps
involving a factor of five.

| Case | Excess cost at most | Lower bound on $\sum_u\log(5/d_{u,j})$ |
|---|---:|---:|
| One interval | 0 | 0 |
| Two intervals | 1 | $500\log(5/4)$ |
| Four intervals | 3 | $499\log(5/2)$ |
| Original two-shift choices | $17-18a$ | $497\log 5$ |

Indeed in the last case $g=10$ costs 18 against a charge of
$1+18a$, and $g=5$ costs 8 against one. For the other rows the
factor of two, if needed, costs only two. The last row has the
largest ratio of excess to positive deficit bound. Thus the cost
is at most
$$
 (19-18c)k+O(1)+(17-18a)\frac{E}{497\log 5}<8.81k
$$
for large $k$. Both estimates leave room within the budget.
The numerical comparisons follow for instance from
$.30102<a<.30104$ and $c=1-a$, with the bounds on $a$ verifiable
by comparing $2^{100000}$ with powers of ten.

Pad to exactly $9k$ with fixed actual starts spaced by $G$ in the
last interval. They only translate the grid. The total approximation
error is at most $9k\,10^{-D}\le.009\,10^{-k}$, and the grid has
maximum gap at most $10^{-k}/2$. Every target trimmed by that
error at both ends contains a grid point, giving a strict hit.
All lists, assignments, representatives and padding can be fixed
before choosing the target. Each slot has a bounded number of
possible physical starts, so their union has size $O_G(k)$.

This conclusion concerns positive sums with a number of shifts
growing with the word length. It supplies no prescribed digit of
the original unmultiplied $\pi$.
