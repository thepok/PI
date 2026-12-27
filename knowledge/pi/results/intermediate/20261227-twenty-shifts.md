# Twenty positive shifts into gaps of the nine-sum set

**Label** — `proof sketch`, conditional on the finite checks below.
For every irrational decimal input, **twenty distinct positive
shifts** suffice to hit some open nine-digit cell disjoint from $U$,
arbitrarily late and with any prescribed minimum spacing. This
improves the count when the target cell is flexible. For each
input one cell works for every cutoff and spacing, by taking both
to infinity together and passing to a constant subsequence among
finitely many cells. There is no preassigned cell or optimality
claim. The nine-shift test remains open.

For $x$ irrational the sums tested are
$$
 \left\{\sum_{j=1}^{20}10^{n_j}x\right\},\qquad
 n_1\ge N,\quad n_{j+1}-n_j\ge L
$$
for arbitrary positive integers $N,L$. An open cell at depth $k$
is $(a/10^k,(a+1)/10^k)$ on the circle. Use the notation of the
[positive-shift grid proof](20261227-positive-shifts.md#a-grid-from-two-backward-paths), with
$T(x)=10x\bmod1$, limit set $K$, branch point $z$, backward paths
$u_j,v_j$, orders $o_j$ of their differences, and jumps $g_j$.
Let $U$ be the union of the images of the adjacent-digit set $D$
under multipliers $\pm1,\ldots,\pm9$ modulo one. Here $D$ consists
of numbers with a fractional decimal expansion in which each adjacent
digit sum is at most nine. These images give [exactly the limiting
union](20261227-positive-shifts.md#the-widest-common-gaps-for-nine-positive-shifts)
for nine summands from irrationals with at most three recurrent pairs.

Suppose all allowed sums
miss all the indicated open cells after some cutoff. They then miss
every open cell of fewer digits disjoint from $U$, since each actual sum
is irrational. The same exclusions hold when replacing all summands
or all but one by arbitrary points of $K$. Approximate the limit
points separately using sufficiently late, mutually spaced starts.
In particular this permits repetitions of limit points.

## Projected cells and endpoints

Suppose some of the terms give a translated grid of order $m$.
At total decimal depth $n$, put $P=10^n/m$ when integral. A projected
value $y$ under multiplication by $m$ has preimages $(j+y)/m$.
Keep an index $a$ of a projected cell $(a/P,(a+1)/P)$ if **all**
the corresponding open cells of depth $n$ meet $U$. Write $E$ for
the indices kept. A realized complete fiber avoiding the excluded
cells requires its projected index to lie in $E$ unless $Py$ is
an integer.

With one or more summands free, the limiting projected values must
belong to the union of the **closed** cells indexed by $E$. Hold
all other terms fixed at their limits and approximate one free
summand by actual shifts. The projected values hit the grid boundaries
at most once, since differences between two distinct shifts are
irrational even after multiplication by $m$. If several projected
values differ by multiples of $1/P$, first intersect the corresponding
translated index sets and only then close the cells. This follows
by the same approximation with one varying summand.

The script computes $E$ without enumerating all $10^n$ cells. Write
$m\mid10^e$, $t=10^e/m$, $p=10^{n-e}$ and $a=sp+w$, $0\le w<p$.
The heads to check are the $m$ integers $tj+s$, each with suffix $w$.
For a positive multiplier $h$ and remainder $0\le r<h$, set
$rp+w=hA+f$, $0\le f<h$. The length-$(n-e)$ suffix of the divided
decimal is $A$, including leading zeros. Its adjacent digits must
have sums at most nine, and the final digit $c$ must satisfy
$11f<h(10-c)$ by the open-cell division test. For each legal
divided head $v$ whose last digit plus the first digit of $A$ is at
most nine, this allows the input head $hv+r\bmod10^e$. Negative
multipliers reflect both head and suffix. Take the union of these
head masks, requiring every $tj+s$ to occur. Failure at a coarse
cell excludes all its refinements.

## No more than one initial smaller jump

Put $h=10/g_1$ and assume $g_2=10$. Thus $h\in\{1,2,5\}$.
Use $g_1-1$, nine and $10-g_1$ slots at the first three levels,
respectively, totaling eighteen. The first two levels give order
$10g_1$. In the third level choose the number of copies of $u_3$
from $0,g_1,\ldots,(h-1)g_1$, using $v_3$ for the others.
The difference has order ten in the quotient over the preceding grid,
so these choices fill the subgroup of order $h$ there. This yields
a grid of order 100.

Write a backward path at depth $j$ as $(a_j+z)/10^j$ with
$0\le a_j<10^j$ and $a_j\equiv a_i\bmod10^i$ for $1\le i\le j$. The projected origin
of the grid equals
$$
 \theta=(99z+B)/h\pmod1,\qquad
 0\le B<h,\quad B\equiv-a_1\pmod h .
$$
Indeed the coefficient of $z$ is
$10(g_1-1)+9+(10-g_1)/10=99/h$.
The only nonintegral head contribution can come from level three,
where it is $(h-1)a_3/h$. Both paths have the same $a_1\bmod h$
since $\gcd(a_1-a'_1,10)=h$. The two remaining free shifts project
onto $K$ because $100K=K$. We must therefore have
$$
 \theta+K+K\ \subset\
 \bigcup_{a\in E}[a/P,(a+1)/P]\pmod1 . \tag{2}
$$

Here is the finite test for (2), labeled `experiment`. At each
depth $n=6,\ldots,9$ partition $z$ into closed intervals
$[i,i+1]/10^n$, refining only the survivors. For each $h,B$
check (2) on every pair of forward iterates $T^jz$, $0\le j\le4$.
Test both backward paths through depth four against forward iterates
through depth three and against themselves. For a terminal code
$a_4$ use $a_j=a_4\bmod10^j$. Require the first digits to have
difference of gcd $h$ with ten. At depth nine also test every cross
pair of the two paths and $\gcd(a_4-a'_4,100)=h$, since $o_2=100/h$.
Each test allows a different $z$ in the same interval. If the tested
affine image in units of $1/P$ is $[l,r]$, the eligible cell indices
are the integers in $[\lceil l\rceil-1,\lfloor r\rfloor]$, reduced
modulo $P$. Thus no boundary possibility is lost.

Only 20 path pairs remain, all with $h=1$. After reflection if
necessary they satisfy $0\le z\le10^{-9}$ and one depth-four code
is 81 or 9919. Use five copies at depth four, eight at depth three,
three at depth two on that path, and four copies of $z$. At $z=0$
the results modulo one are $0.1185$ and $0.8815$ respectively.
The movement is less than $5\cdot10^{-9}$. Both six-digit open cells
adjacent to either point are excluded, by the finite test. Approximating
by actual irrational sums gives a hit even at a cell boundary.
Reflection preserves the union of targets, and hence the same
approximation argument applies to the reflected certificates.

## Two or three initial smaller jumps

The initial smaller jumps must be a run of 2 or a run of 5.
Indeed $g_j=\gcd(10,o_j)$ and $o_j\mid o_{j+1}$, so each jump
divides the next. Once 10 appears it persists.
Use full levels through level $J$, giving the order $m=o_J$ in
the table. This includes the first jump of 10 except in the last
row, which stops just before it. Reserve two free summands.
Spend the remaining $R$
slots at level $J+1$. Projecting by $m$ gives $R+1$ offsets
$i d/10$, $0\le i\le R$, with $d=1$ or 3 after reversing the paths
if needed. The numerical parameters and the surviving difference
chains after the tests at depths two and three are as follows.
The last two columns correspond to the two choices of $d$.

| Initial jumps | $m$ | $R$ | $e$ | $n$ | $d=1$ | $d=3$ |
|---|---:|---:|---:|---:|---:|---:|
| 2, 2 | 40 | 7 | 3 | 7 | 10, 0 | 10, 0 |
| 2, 2, 2 | 80 | 6 | 4 | 8 | 0, 0 | 0, 0 |
| 5, 5 | 250 | 1 | 3 | 7 | 6, 0 | 9, 0 |
| 5, 5, 5 | 125 | 6 | 3 | 9 | 3, 0 | 0, 0 |

For the calculation form $A=\bigcap_{i=0}^R(E-i d P/10)$ modulo $P$
and $F=A\cup(A+1)$. Write $\lambda$ for the projected origin.
Then $\lfloor P(\lambda+my+my')\rfloor\bmod P\in F$ for all
$y,y'\in K$, by the closed-cell argument. Put
$$
 \delta_j=P\{m(u_{J+j}-v_{J+j})\}\qquad(1\le j\le3).
$$
These are integers because $1000\mid P$ in all four cases.
We have $\delta_1=dP/10$ and
$\delta_{j+1}=\delta_j/10+aP/10$ for some digit $a$.
For two such differences $x=\delta_i$, $y=\delta_j$ write
$$
 B(x,y)=F\cap(F-x)\cap(F-y)\cap(F-x-y).
$$
The projected floor for the two $v$-terms belongs to $B(x,y)$
because either or both can be changed to $u$-terms. Likewise,
using each $v$-term twice gives members of $B(x,x)$ and $B(y,y)$.
The mixed value is the midpoint of the two doubles before flooring.
Thus there must exist $a\in B(x,x)$, $b\in B(y,y)$ and
$c\in B(x,y)$ with $a+b-2c\equiv-1,0$ or $1\bmod P$.
Testing each new difference against every earlier one gives the
empty lists in the table.

## At least four initial smaller jumps

Use the earlier projected translation test with nineteen summands
and seven-digit cells. With $r$ initial jumps of $p=2$ or 5 before
the first 10, the remaining budget $19-r(p-1)$ determines the
full levels of index 10 and the partial remainder. It suffices to
test $4\le r\le19$ for 2, and $r=4$ for 5, together with the case
of four full levels of index 5 followed by three slots at another
level of index 5. The latter also covers a longer or infinite run
of 5s. The case $r=19$ uses the entire budget before any later
jump. Reversing generators removes duplicate tests.

In all 36 checks the maximum cyclic gap between projected interval
starts is at most the interval length. Thus only finitely many
projected translations can miss every open target. The last free
actual shift provides infinitely many distinct projected translations,
a contradiction.

The calculations are reproducible with `python workflows/experiments/pi_twenty_shift_audit.py`
using NumPy and the [positive-shift audit](../../../../workflows/experiments/pi_positive_shift_audit.py).
The [twenty-shift audit](../../../../workflows/experiments/pi_twenty_shift_audit.py)
uses only integer computations. As a cross-check at depth seven,
direct enumeration of the ten million cells gives the same surviving
fiber counts as the head masks, namely 25036, 104214, 21950, 5710,
26888 for orders 100, 40, 80, 250, 125 respectively. The universal claim uses
the finite checks and the mathematical reduction together. There
is no formal verification or proof of a nine-shift hit for $\pi$.

## Why a nine-shift miss cannot classify the digits

Let $y=0.e_1e_2\ldots$ be an irrational binary-valued decimal
with no adjacent ones in which every allowed word recurs. Take
$x=8/9+2y$. Every sum of nine shifts of $x$ belongs to $2D\bmod1$,
since the nine copies of $8/9$ contribute an integer modulo one.
Nevertheless $x$ has fractional digits $8-8e_i+e_{i+1}$. Indeed
summing that formula gives $8/9+2y-e_1$ and the digits lie in
$\{0,8,9\}$. The allowed length-three bit words $000,001,010,100,101$
give exactly the five recurrent pairs $88,89,90,08,09$.
Thus escaping $U$ with nine shifts is sufficient for a fourth pair
but is not necessary, even with three recurrent digits.
