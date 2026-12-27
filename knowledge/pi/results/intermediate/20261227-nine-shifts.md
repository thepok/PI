# Nine shifts detect three recurrent pairs up to translation

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_nine_shift_audit.cpp](../../../../workflows/experiments/pi_nine_shift_audit.cpp).
Write $T(y)=10y\bmod1$, let $D$ consist of fractional decimals with
each adjacent digit sum at most nine and put
$U=\bigcup_{h=1}^9(\pm hD)\bmod1$.

For an irrational $x$ consider sums modulo one of exactly nine
shifts $T^{n_i}x$. A fixed target works if it can be hit for every
prescribed cutoff and minimum spacing between starts.

The following are equivalent.

1. No fixed open eight-digit decimal cell disjoint from $U$ works.
2. Some translate $x+j/9$, $j\in\{0,\ldots,8\}$, has only three recurrent
   decimal pairs.
3. For some sign $\sigma$, the decimal of $9\sigma x$ eventually
   consists of zeros and copies of **one fixed two-digit block**
   whose digits sum to nine.
4. Every sufficiently late sum of nine shifts belongs to $U$, even
   with repeated starts.

Hence failure of every fixed open interval disjoint from $U$ is
equivalent to failure of every fixed eight-digit target in condition 1.
Allowing the target gap to vary or the starts to repeat does not change
the exceptional class.

Five recurrent pairs are possible in this class. For example take
$x=8/9+6\sum_m10^{-m}$ with markers $m=10j^2,10j^2+2$ for $j\ge1$.
This irrational decimal consists of 8s with two successive blocks 94
at each defect, giving exactly 88, 89, 94, 49, 48. Five is maximal
by the pair lists below. A nine-term escape for $\pi$ remains open.
The [four-pair implication](20261227-nine-sums.md) holds, but its
converse requires testing all nine translates.

## The exceptional forms

A late tail with only three recurrent pairs of an irrational uses
two distinct digits, with one of them isolated. Indeed the graph
of recurrent pairs is strongly connected. With three or fewer
edges, three vertices would force a directed cycle, and at most
two edges would likewise force periodicity. With two vertices
both crossing edges are needed, leaving one loop.

Consequently condition 2 is equivalent to
$$
 \sigma x = r+b/9+c\sum_{m\in M}10^{-m},
 \qquad \sigma\in\{-1,1\},\quad r\in\mathbb Z[1/10],
 \quad 0\le b\le8,\quad 1\le c\le9, \tag{1}
$$
where $b,c$ are integers and $M$ consists of positive integers at
least two apart.
Subtract the repeated digit as a multiple of $1/9$ and reflect
if necessary. Conversely the translate removing $b/9$ in (1)
has just the background, marker and return pairs, up to reflection.

Since $9c=10(c-1)+(10-c)$, multiplying (1) by nine gives precisely
the blocks of condition 3. They do not overlap. Conversely, if the
block is 90, use 09 instead by pairing each 9 with the preceding zero.
Cutting between blocks after a finite prefix gives (1) by division by nine,
since $10^n\equiv1\pmod9$. More explicitly, $a/(9\cdot10^n)$ differs
from $a/9$ by a terminating decimal for every integer $a$.

Condition 4 follows from (1). Sufficiently late shifts kill $r$.
Each shift preserves $b/9$, which cancels in a sum of nine.
Each shifted unit-marker row contributes at most one to any pair
of adjacent columns. Hence their sum lies in $D$, without carries.
Condition 4 implies condition 1 immediately.

To detect (1) from pairs, after reflection if necessary, it suffices
that all recurrent pairs are in one of the following lists. Write
$(u,v)$ for an edge from digit $u$ to digit $v$.

* If $b+c\le9$, use $(b,b),(b,b+c),(b+c,b)$.
* If $b+c\ge10$, put $a=b+c-10$. Use
  $(b,b),(b,b+1),(b+1,a),(a,b),(a,b+1)$.

In the second list $a<b$. Each $b+1$ is immediately followed by $a$
and each $a$ is preceded by $b+1$ after the cutoff. Thus, except
for a possible initial partial block, the tail is made of single
$b$ digits and blocks $(b+1,a)$. Replacing each block by $(b,b+c)$
without carrying gives (1). Conversely the only possible carries in
(1) create exactly these blocks, since markers are nonadjacent.

There is a useful special case without translates. If
$\liminf_n\|10^n x\|=0$, the decimal has arbitrarily long runs
of 0 or of 9, so 00 or 99 recurs. In the two lists the only
possible loop is $(b,b)$. This forces $b=0$ after the chosen
reflection. Hence in this case four recurrent pairs on $x$ itself
suffice for a fixed escape. Long runs of two different digits
also suffice since two distinct loops are impossible in either list.

## The finite test for condition 1 implying (1)

Suppose condition 1. Finitely many cells are available, so beyond
common cutoffs for time and spacing all such open cells are missed.
Translation by $j/9$ commutes with $T$ and preserves the nine-sums.
Reflection preserves $U$ and reflects decimal cells. Thus we may
make either change at any point in the argument, since (1) is also
preserved.

As in the [backward-path argument](20261227-thirteen-shifts.md#a-pair-of-backward-paths),
the orbit limit set $K$ contains some $z$ with two different
predecessors, each extending backwards indefinitely. Translate and
reflect to make $0\le z\le1/18$. At depth $k$ a path point has the
form $(z+(C\bmod10^k))/10^k$ for a code $C$ through depth seven.
The two codes have different units digits.

Put $P=10^8,N=10^{10}$. Use the [allowed eight-digit cells](20261227-thirteen-shifts.md#common-allowed-cells-and-endpoints)
and the cyclic distance $D_1$ to the next allowed cell. The 84,454,296
allowed cells cover every possible hit of $U$ in an open cell.
Any nine members of $K$ can be approximated independently by late
spaced shifts, even for repeated points. The resulting actual sums
are irrational. At a grid boundary allow **both** neighboring cells
for each sum separately.

Use stages 2 and 3 of the [finite elimination](20261227-thirteen-shifts.md#finite-elimination)
with count nine, replacing 130 by 90 in the first coefficient
and omitting the special 148 test. The projection stage is skipped,
so no simultaneous endpoint choice is required. Start at depth nine
with $[b',b'+1]/10^9$ for $0\le b'<\lceil10^9/18\rceil$, then try
all ten depth-ten children of each surviving interval. Keep every
surviving code in each interval $[i,i+1]/N$ admitting two distinct
units digits through depth seven.

| Test | Count |
|---|---:|
| Digit pairs, depth nine | 61,856 |
| Digit pairs, depth ten | 17,988 |
| Intervals with two extendible units digits | 2,371 |
| Interval and path combinations | 315,128 |

### Filtering the recurrent eight-digit words

For $z\in[L,H]/N$ take paths through depths $k\ge l$ with codes
$C$ and $E$ truncated to those depths. Depth zero omits the second
path. Write $p=10^k,q=10^{k-l}$. Take $m$ actual late spaced
occurrences of a recurrent eight-digit word indexed by $a$, with
$1\le m\le9$. Choose $0\le j<p$, $0\le y<10^l$ of digit sums
$s,t$ with $s+t\le9-m$. Use the digits of $j/p,y/10^l$ as
multiplicities along the two paths. Fill with $9-m-s-t$ copies
of $z$. With
$$
 A=j+qy+(9-m-s-t)p,\quad B=(P/p)((Cj+Eqy)\bmod p),\quad F=100p,
$$
the sum scaled by $P$ lies, up to multiples of $P$, in
$$
 (ma+B+LA/F,\quad ma+B+m+HA/F).
$$
Indeed the $m$ actual terms lie strictly inside their cells.
Approximate the remaining terms sufficiently accurately to preserve
strict containment. As in the [ten-term test](20261227-ten-shifts.md#a-necessary-test-for-each-recurrent-word),
the necessary inequality is
$$
 D_1((ma+B+\lfloor LA/F\rfloor)\bmod P)
 <m+\lceil HA/F\rceil-\lfloor LA/F\rfloor.
$$
The script discards duplicate tests and permutes them for speed.

Connect passing words by overlap in seven digits. The recurrent
words all lie in one strongly connected component because all
sufficiently late words are recurrent. For the last point on each
path some recurrent word has that point in its closure. Try all
possible such cells including both neighbors at a boundary, using
the [same endpoint formula](20261227-ten-shifts.md#seven-digit-overlap).
It suffices to search backwards from the possible first-path cells
through passing words. Retain the union of the components of these
cells, then repeat this restriction for the second path if present.
All true recurrent words survive both restrictions.

A case is resolved if all two-digit prefixes in the remaining
list fit one common pair list from above, up to reflection. The
empty list also resolves a case. A backwards search exceeding
1,000 passing vertices defers the entire case without drawing a
conclusion. This limit is never exceeded at the final refinement.

### Grouping and refinement

At least one true path has a nonzero units digit. In an unresolved
counterexample every true path with nonzero units digit must survive
the one-path test. Codes at shorter depths always mean reduction
modulo the corresponding power of ten.

1. For each nonzero-unit path use $k=5,l=0$, grouping by
   $(\lfloor i/10\rfloor,C)$. Use $L=\min i,H=\max(i+1)$ in the
   group.
2. Within each original interval pair the surviving paths with
   any second path having a different units digit and either zero
   units digit or a surviving group. Use $k=5,l=3$, grouping by
   $(b',C,E)$ with $b'=\lfloor i/10\rfloor$ and
   $L=10b',H=10b'+10$.
3. For each interval and nonzero-unit path with surviving first
   group, try every second path in that interval whose paired key
   survives step 2. Use $k=6,l=4$ and $L=i,H=i+1$, testing each
   $(i,C,E)$ once.

| Depths | Tested | Unresolved |
|---|---:|---:|
| 5, 0 | 6,520 | 482 |
| 5, 3 | 1,153 | 139 |
| 6, 4 | 3,505 | 4 |

The four remaining cases have $i=0,C=999999$ and
$E\in\{0,9000,9900,9990\}$. Each has 85 surviving words and
**no prefix 00**. If $0<z\le1/N$, shifts tending to $z$ would
recurrently start with 00. Thus $z=0$. Now take the second path
identically zero, possible since $0\in K$ and $T0=0$. Repeating
the test at $k=6,l=4,C=999999,E=0,L=H=0$ resolves the last case.

All scaled numerators fit in signed 64-bit arithmetic. As in the
earlier single-path calculation, the numerator there before
adding the width is below $4N10^7$. The recurrent-word tests have
$HA\le10^{17}$ and the overlap calculation uses at most
$3NP=3\cdot10^{18}$.
