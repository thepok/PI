# Ten shifts and the exact exceptional tails

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_thirteen_shift_audit.cpp](../../../../workflows/experiments/pi_thirteen_shift_audit.cpp)
compiled with `-DTERMS=10`, and the earlier finite checks cited below.
Write $T(y)=10y\bmod1$, let $D$ consist of fractional decimals with
each adjacent digit sum at most nine and put
$U=\bigcup_{h=1}^9(\pm hD)\bmod1$.

For an irrational $x$, take sums modulo one of exactly ten terms
$T^{n_i}x$ with arbitrary prescribed cutoff $N_0$ and positive
minimum spacing $G_0$. A fixed target works if it is hit for every
$N_0,G_0$.

* If at least **four decimal pairs recur**, some fixed open
  eight-digit cell disjoint from $U$ works.
* Some fixed open interval disjoint from $U$ works except precisely for
  $$
  x=r+s\sum_j c10^{-m_j},\qquad r\in\mathbf Z[1/10],\qquad
  s=\pm1,\quad c\in\{1,2,3,6\},
  $$
  with strictly increasing positive $m_j$ and
  $m_{j+1}-m_j\to\infty$. In the nonexceptional cases even one
  fixed open decimal cell of some depth works.
* A persistent miss of the **whole complement**, meaning that every
  such sum belongs to $U$ for some $N_0,G_0$, occurs exactly for the
  displayed tails with $c=3$ or $6$ satisfying the following extra
  condition. All positive differences of a tail of the marker positions
  are spaced at least three apart for $c=3$, or at least two apart for
  $c=6$. Repeated differences violate the condition.

The first implication goes from four pairs to an escape. An escape
with ten shifts is compatible with three pairs, so this gives no
fourth pair for $\pi$. A [nine-term escape](20261227-nine-sums.md)
would suffice.

## From the eight-digit test to isolated markers

Assume no fixed open eight-digit cell disjoint from $U$ works.
By finiteness there are common cutoff and spacing thresholds after
which all such cells are missed. Use the
[backward paths and allowed cells](20261227-thirteen-shifts.md#a-pair-of-backward-paths)
with $K$ the orbit limit set. After reflection a point
$0\le z\le1/2$ has two distinct predecessors in $K$, each extending
to a path in $K$ through depth seven. At depth $k$ a path point is
$$
 u_k=(z+(C\bmod10^k))/10^k .
$$
The two integer codes $C$ have distinct units digits.

Run the [three elimination stages](20261227-thirteen-shifts.md#finite-elimination)
with count ten, replacing 130 by 100 in the coefficient $A$ and
omitting the special 148 test. Each projected grid of order $g$
has $11-g\ge1$ common slots. At a grid boundary one common term
can therefore be approximated strictly from one side and every
other term much more accurately, retaining a common side for all
grid points. Put $P=10^8$, $N=10^{10}$.

| Test | Surviving intervals |
|---|---:|
| Grid, depth eight | 24,743,521 |
| Grid, depth nine | 130,282,564 |
| Digit pairs, depth nine | 42,374 |
| Digit pairs, depth ten | 15,017 |
| Two extendible units digits | 135 |

At least one code has nonzero units digit. Trying every such surviving
code gives 805 cases $(i,C)$ with $z\in[i,i+1]/N$.

### A necessary test for each recurrent word

Allow $z\in[L,H]/N$. Take $m$ arbitrarily late and mutually spaced
occurrences of a recurrent eight-digit cell $a$, $1\le m\le10$.
For $p=10^k$ choose $0\le j<p$ of digit sum $s\le10-m$. Use the
digits of $j/p$ as multiplicities on the path through depth $k$.
Add $10-m-s$ copies of $z$. This includes the case $k=0,j=0$.
The code omits trailing zeros of $j/p$ since they give the same
test at a smaller depth.
With
$$
 A=j+(10-m-s)p,\quad B=(P/p)(Cj\bmod p),\quad F=100p,
$$
the combined sum scaled by $P$ lies, up to multiples of $P$, in
$$
 (ma+B+LA/F,\quad ma+B+m+HA/F).
$$
Indeed the $m$ actual terms lie strictly inside their cells. The
remaining limit terms can be approximated by sufficiently late actual
shifts without losing strict containment. These sums are irrational,
so one of the eligible open cells must meet $U$.

Consequently, using the earlier array $D_1$ of distances to allowed
indices, we require
$$
 D_1\big((ma+B+\lfloor LA/F\rfloor)\bmod P\big)
 < m+\lceil HA/F\rceil-\lfloor LA/F\rfloor .
$$
For $m=1$, if this fails with distance $d$ and right-hand side $t$,
the next $d-t$ indices fail for the same offset. The code advances
by $d-t+1$. Permuting the tests by the coprime step 65537 changes
only their order.

### Seven-digit overlap

Connect surviving eight-digit words by overlap in seven digits.
All recurrent words lie in one strongly connected component since
only recurrent words occur after a sufficiently late cutoff.
Moreover, for any chosen $k$ some recurrent cell has $u_k$ in its
closure, by taking a subsequence of shifts tending to $u_k$. Retain
the union of the components of all such possible cells. Explicitly
the indices to try run from
$$
 \left\lfloor\frac{NB'+L(P/p)-1}{N}\right\rfloor
 \quad\text{through}\quad
 \left\lfloor\frac{NB'+H(P/p)}{N}\right\rfloor,\qquad
 B'=(P/p)(C\bmod p),
$$
modulo $P$, including both neighbors at a boundary.

For efficiency group the 805 cases by $(\lfloor i/100\rfloor,
C\bmod10^5)$, giving 60 groups. For each take $L=\min i$,
$H=\max(i+1)$. Screen all cells with $m=1$ through depth five,
retain the components for $u_5$, test all $m$ through depth five,
and retain those components again. Then for each individual case
use $L=i,H=i+1$, retain the components for $u_7$, test all $m$
through depth seven and retain the components for $u_7$ again.
Each removal preserves all recurrent words for the true case.

There are 331 nonempty lists. Of these, 41 have just one two-digit
prefix, impossible for an irrational tail. Each of the remaining
290 has exactly three. In each list the script checks that, after
one common reflection if necessary, every word consists of zeros and
a single possible nonzero digit $c$, with nonzero positions at
least four apart. Thus the whole late tail has this form. All new
scaled numerators fit in signed 64-bit arithmetic. The overlap test
uses at most $3NP=3\cdot10^{18}$, and $HA\le10^{18}$.

## Two different gaps between markers

Now assume that no fixed open decimal cell of any depth disjoint
from $U$ works. Then $10K\subset U$. Otherwise a neighborhood of a
sum outside the closed set $U$ receives arbitrarily late and spaced
approximations. They are irrational, so one of finitely many
sufficiently fine open decimal cells disjoint from $U$ must recur,
even at a terminating limit.

In the normalized late tail the gaps between consecutive nonzero
digits tend to infinity. Otherwise some gap $g\ge4$ occurs infinitely
often. Take the least such $g$.
Either a larger gap $G$ also recurs or we can select
gaps tending to infinity, denoted by $G=\infty$. The only remaining
possibility is that the gaps are eventually constant, contradicting
irrationality.

Take a subsequence of markers followed by the gap $g$ on which
the tail after the next marker converges. Each such marker can
be placed at digit three or four, with only zeros before it,
because the preceding gap is at least four. Thus $K$ contains
$$
 c10^{-l}(1+10^{-g}(1+\theta_g)),\qquad l=3,4,\qquad
 0\le\theta_g\le1/9999,
$$
by the geometric series for later markers. The same holds for
$G$ with its own $\theta_G$, taking $10^{-\infty}=0$.

For $c=1,\ldots,9$ respectively choose
$$
 (w,v)=(37,31),(37,11),(73,43),(19,11),(19,1),
        (64,20),(19,11),(46,41),(46,43).
$$
The two digits of $w$ give the counts at places three and four.
They sum to ten. The corresponding digits of $v$, padded to two
places, give how many of these use the points for $g$, with the
rest using $G$. The resulting sum equals
$$
 \frac{cw}{10^4}+\frac{cL}{10^{4+g}},
 \qquad L=v(1+\theta_g)+(w-v)10^{g-G}(1+\theta_G).
$$
Use the closed intervals
$$
 \begin{array}{c|cc}
     & \text{lower bound for }L & \text{upper bound for }L\\ \hline
 G=g+1 & v+(w-v)/10 &(v+(w-v)/10)\,10000/9999\\
 G\ge g+2 & v &(v+(w-v)/100)\,10000/9999 .
 \end{array}
$$

The script checks that the resulting closed interval misses $U$
in all $9\cdot7\cdot2=126$ cases with $4\le g\le10$.
For each sign, multiplier and initial remainder divide the common
prefix and then the two endpoints of the remaining tail. A branch
is excluded only if the next
digit at the smaller endpoint violates the adjacent bound after
a common prefix. If the digits differ before such a violation
or forty digits do not suffice, the branch is retained.
An expansion ending in nines cannot belong to $D$.

Since $0<cL<1000$, the decimal input has the four digits of $cw$,
then $g-3$ zeros, then the decimal of $cL/1000$. The reflected
input has the four digits of $9999-cw$, then $g-3$ nines, then
the decimal of $1-cL/1000$. After seven consecutive zero or nine
inputs every division state either fails or is fixed by that
input, checked for every multiplier, remainder and previous digit.
Increasing $g$ beyond ten therefore cannot restore a branch.
This contradicts $10K\subset U$.

## Which tails miss every fixed gap

After the preceding normalization we have isolated markers of
coefficient $c$ with gaps tending to infinity. Terminating corrections
disappear and reflection preserves the set of gaps. For $c=4,5,7,8,9$
respectively take $w=37,19,55,73,55$. The two digits of $w$ give ten
multiplicities at places nine and ten. As in the
[sparse-shift construction](20261227-sparse-shifts.md), these limiting
powers can be approached strictly from the right with arbitrarily
spaced actual shifts. The script tests the open twenty-digit cell
immediately to the right of $cw10^{-10}$. Dividing its twenty input
digits or their complements rules out every branch, so the cell works.

Conversely, from any sequence of ten-term sums with cutoffs tending
to infinity extract a subsequence approaching $cu$ strictly from
the right modulo one, for some terminating decimal $u$ with digit
sum at most ten. Indeed each shift is the contribution of its first
remaining marker plus a positive error uniformly tending to zero.
Each leading power can be made constant or tending to zero along
a subsequence. Carrying and discarding the integer part cannot
increase digit sum.

For $c=1,3,6$, right accumulation of $U$ at $cu$ follows from the
[eleven-term argument](20261227-eleven-shifts.md#why-the-listed-inputs-miss-every-fixed-gap).
For $c=2$ this is immediate if $u\in D$. Otherwise $u$ consists of
one adjacent pair of digits with sum ten and zeros elsewhere. For
the even pairs $28,46,64,82$, dividing by two gives $14,23,32,41$,
respectively. Multiply that point of $D$ by four. For $19,37,73,91$,
dividing by three gives the local strings $6.333\ldots,12.333\ldots,
24.333\ldots,30.333\ldots$. Multiply by six. For $55$, $2u$ itself
has the block 110, with a possible integer carry. In every case a
sufficiently late digit of the legal decimal can be increased by one.
This gives right accumulation, excluding arbitrarily late hits of any
one fixed open interval disjoint from $U$.

## When every sufficiently late spaced sum belongs to $U$

Write $M=\{m_1<m_2<\cdots\}$ for the marker positions. We have
reduced to $x=c\sum_{m\in M}10^{-m}$ with gaps tending to infinity.
The criterion in the opening statement allows a spacing threshold of
two for both coefficients. If the threshold must be one, coefficient
six has the same criterion and coefficient three always admits escape.

### Necessity

For $c=1,2$ the ten initial shifts of the
[sparse-shifts argument](20261227-sparse-shifts.md#escaping-with-eleven-shifts-or-ten-for-unit-markers)
already suffice. In this section we use its twenty-digit
[prefix check](../../../../workflows/experiments/pi_sparse_shifts.py). For $c=2$ the surviving multipliers
$9,-9$ fail by the cluster remainders since $10c$ is coprime to
nine. The candidates for multiplier six reduce to $X/3$ or
$1/2+X/3$ for the sum $X$ of unit-marker tails, and $10$ is
coprime to three. For $c=4,5,7,8,9$ we already have a fixed open cell.

Write $X$ for the sum of ten shifted unit-marker tails, so the
actual sum is $cX$ modulo one. For $c=3,6$, suppose the stated
spacing of differences fails on every tail. Fix arbitrary cutoff
$N$ and minimum spacing $G$. Work sufficiently far out that
all nearby gaps exceed $100+G$ and all markers exceed $N+100$.
Choose distinct pairs $(s_i,t_i)$, $i=1,2$, giving positive
differences $\Delta_i=t_i-s_i$ at distance at most two for $c=3$
or one for $c=6$. The sources $s_i$ are distinct by the gap bound.
Choose $e_i\in\{0,1\}$ so that $\Delta_i+e_i$ differ by exactly
one for $c=3$, or coincide for $c=6$.

Take eight much later sources $s_3,\ldots,s_{10}$ whose following
gaps exceed $\max_i\Delta_i+100$. Complete the offsets so that
exactly five are zero for $c=3$ or six for $c=6$. Use starts
$s_i-9-e_i$. These satisfy the cutoff and spacing. In $X$ the
initial pair at places nine and ten is 55 or 64 respectively,
followed by more than fifty clear positions. The two markers
$t_1,t_2$ then create an isolated 11 or 2 at the designated places
$9+\Delta_i+e_i$. No other marker in those two rows is nearby,
and the eight extra rows have no contribution there.

For $c=3$ the prefix check leaves only $4,5,8,-9$. Arbitrarily
late isolated ones in $X$ exclude $4,8$ by the blocks 75 and
375, and the isolated 11 excludes $5$ by the block 66. On the
late clusters of ten copies of the digit three in $3X$, reflected
division by nine changes the remainder by $-30\bmod9$ per cluster.
One of the three remainders is at least six and occurs on a long
run of nines, violating legality. For $c=6$ the sole remaining
candidate $1/3-2X$ has the forbidden block 329 at the isolated 2.
This proves escape for every $N,G$.

With $G=1$ and $c=3$ we can instead use the same pair twice,
with $e_1=0,e_2=1$. The starts are distinct. In every sufficiently
late cluster the eight other rows still give isolated threes, and
the total digit sum remains 30.

### Sufficiency

Discard an initial segment so the difference condition holds and
all successive gaps exceed 100. Take ten starts beyond this cutoff
spaced at least two apart. If all raw adjacent column sums in $X$
are at most nine, then $X\in D$. Otherwise some pair $j,j+1$
contains exactly ten units, one per row. Write $a,10-a$ for their
counts. The contributing markers $s_i$ are distinct since two
starts using the same marker would differ by at most one.

Each other contribution lies at
$j+e_i+(t-s_i)$ for $e_i\in\{0,1\}$ and a nonzero signed difference
$t-s_i$. The ordered pairs are distinct. The separation hypothesis
applies to signed differences as well, since opposite signs are far
apart. Thus these other contributions have distinct positions,
nonadjacent for $c=3$, all far from the distinguished pair.
For $c=6$ we may even take $G=1$. Then any repeated ordered
pair must use different offsets, still giving distinct positions.
If $a=0$ or $10$, an isolated carry gives $X\bmod1\in D$.

Otherwise use $Y=X/100$ to allow leading padding. The following
entries are legal decimals in $D$.

| $a$ | $c=3$ | $c=6$ |
|---|---|---|
| $1,2,7,8,9$ | $1/3+Y$ | $1/3+Y$ |
| $3$ | $3Y$ | $3Y$ |
| $4,6$ | $Y/2$ | $1/3-2Y$ |
| $5$ | $3Y/5$ | $1/3-2Y$ |

For $1/3+Y$ and $1/3-2Y$ the distinguished triples are exactly
those checked in the sparse-shifts argument. Each ordinary unit
changes a background three to four or one respectively, with no
carry or borrow. For $3Y$ the pair 37 gives 111 and other units
give threes. For $Y/2$ the pairs 46 and 64 give 23 and 32. For
$3Y/5$ the pair 55 gives 33. Ordinary units in these last two
cases become fives or sixes one place to the right, and they are
nonadjacent as required. Multipliers $c,c/3,6,5,-3$ respectively
for $1/3+Y,3Y,Y/2,3Y/5,1/3-2Y$ recover $cY$ modulo one whenever
used. Since $T(U)\subset U$, this proves $cX\bmod1\in U$.
