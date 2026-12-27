# One common gap for positive shifts

**Label** — `proof sketch`, conditional on the integer `experiment`
in [pi_common_gap.py](../../../../workflows/experiments/pi_common_gap.py). Let $D$ be the set of fractional decimals with
adjacent digit sums at most nine, and $U=\bigcup_{h=1}^9(\pm hD)\bmod1$.
Choose **one open interval** disjoint from $U$ before choosing the
irrational input. For arbitrarily late hits by sums of positive decimal
shifts, a universal fixed count must be at least **27**. If each input
may choose its own count up to a common budget, that budget must be at
least **22**. Both bounds are sharp on the 90 controls below. The
[thirteen-shift result](20261227-thirteen-shifts.md) allows the interval to depend on the input. These
bounds impose no constraint on that count or on $\pi$ alone.

Use $x=a/9+(b-a)\xi$, where $\xi=\sum_{j\ge1}10^{-j^2}$ and
$a,b$ are distinct decimal digits. The recurrent pairs are $aa,ab,ba$.
For $n$ shifts put $A=na\bmod9$ and $s=b-a$. On each inverse branch
of $y\mapsto A/9+s y\bmod1$ take the open target's preimage and
**include its lower endpoint only**. Arbitrarily late hits occur
exactly when one of these half-open intervals contains a terminating
decimal modulo one of digit sum at most $n$.

Indeed, the first one after each start in $\xi$ gives $10^{-j}$ for
some $j\ge1$, plus a strictly positive error uniformly tending to zero.
Along a subsequence each leading power is constant or tends to zero.
The sum thus approaches its limit strictly from above. Conversely each
such tuple of limits can be approached from above with arbitrarily
spaced starts by the increasing gaps between squares. The sums of $n$
limits modulo one are precisely the stated decimals, by carrying and
padding with zeros.

Take $P=10^6$ and $Q=11P$. For every legal six-digit prefix $v$ the
hull has endpoints $11v$ and $11v+10-(v\bmod10)$ in units of $1/Q$,
by appending zeros or alternating $9-r,r$ forever, with
$r=v\bmod10$. Mark their images under all signed multipliers in
$U$, marking zero also at one. Every target lies between successive
marks. The experiment tests all 1,460,716 such open intervals. On each
inverse branch $[L,H)$ it suffices for exclusion to test grid indices
$\lfloor PL\rfloor\le z<\lceil PH\rceil$, since truncation preserves
the digit-sum upper bound. Use the digit sum of $z\bmod P$.

| Budget | Rotations $A$ tested | Intervals left after $s=\pm1$ | After $s=\pm2$ |
|---:|:---|---:|---:|
|21|0|32|0|
|24|0,3,6|4|0|
|26|0 through 8|0| |

The first row uses $a=0$ for positive steps and $a=9$ for negative
steps. Rotation stays zero at all smaller counts. For a fixed count
from 22 to 26 divisible by three, the only case is 24, and every
listed rotation occurs for each step in its row. All other counts
in that range are coprime to nine, so each rotation occurs for either
unit step and the final row excludes them.

For sharpness on the controls use $(1303400,1303600)/Q$, centered
at $0.1185$. The script checks disjointness even from all the signed
images of the full prefix hulls. With the lower grid index rounded
**up**, it finds sufficient witnesses in this interval for all 90
inputs, both at count 27 and at some count at most 22.
