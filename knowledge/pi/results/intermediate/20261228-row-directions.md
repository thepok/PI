# One row of π with quadratically many pair directions

**Label** — `proof sketch`. Use the sets $A,A^+$ and the powers of
three $q\le Q\le k^4$ of [rounded directions](20261227-rounded-directions.md).
A direction is a residue $u\equiv1\pmod9$ modulo $Q$. For a set $S$
it succeeds if $c+uS\subseteq A^+$ for some $c$. Write $L\sim\log_{10} k$.

Using the classical irrationality measure of π, at one of every three
consecutive sufficiently large levels $k$, **one row of $L$ consecutive
starts of π** suffices for all the following lower bounds simultaneously
on **every** permitted grid. Conditional on the one-term estimate in
[multiplier sampling](20261227-multiplier-sampling.md), this holds at
every sufficiently large level. The sharpness statement uses the
separate arithmetic input specified below.

* The fixed pair $\{0,1\}$ succeeds in
  $\gg L^2$ directions. Even the differences of its two images are all
  distinct. The same holds for steps $-1,2,-2$,
  and also $4,-4$ with two units of enlargement instead of one.
* For every $J\ge0$ with $10^J\le L/16$, some set of at least
  $L/(4\cdot10^J)$ labels succeeds in **all** directions
  $1,10,\ldots,10^J$. Its nonzero ordered differences are distinct.
  Also, some pair, now allowed a nonunit step, succeeds in every
  direction $u,10u,\ldots,10^Ju$ for $\gg L^2/10^J$ different $u$.
  The translates may change. The same row starts shifted by $j$ serve
  at step $j$.
* For each fixed $h\ge1$, in $hA^+$, the sum of $h$ copies modulo $Q$,
  the bound for $\{0,1\}$ improves to $\gg_h L^{2h}$. This power is
  optimal under the integer Subspace Theorem input alone, with one
  sparse example for all fixed $h$.
* For $h=\lceil5L/4\rceil$ the same row supplies $10^{L-O(\sqrt L)}$
  directions in $hA^+$, even allowing each position at most five
  times per sum. At $Q=q$ this is $Q^{1-o(1)}$ directions.

## A separated row

Start with $N=2^b$ and set $L=\lfloor\log_{10}(b/(\log b)^2)\rfloor$,
$M=10^L$. By [common rotation spacing](20261227-rotation-spacing.md#one-common-start)
there is $n\in[N,8N)$ such that
$$
                 \min_{1\le m\le M}\|m10^n\pi\|\ge1/(11M).
$$
Indeed, failure would imply $\|s\pi\|<10^{1-7N}/11$ for
$s=m10^N=10^{N+o(N)}$, contradicting the
[irrationality measure used here](20261227-ternary-order.md#how-much-arithmetic-input-is-needed).
With the one-term estimate the same argument works on $[N,2N)$.
Use the level $k\in\{b,b+1,b+2\}$ with $2^k\le n<2^{k+1}$. The extra
$2k$ starts in the definition cover the row $n,\ldots,n+L-1$.

Write $x_i=\{10^{n+i}\pi\}$, $0\le i<L$. For any nonzero integer
vector $v$ with $|v_i|\le9$, the integer $\sum_i v_i10^i$ is nonzero
by its highest place and has modulus below $M$. Therefore
$$
                  \left\|\sum_i v_i x_i\right\|\ge1/(11M).
                                                               \tag{1}
$$
In particular this row distinguishes **all** decimal coefficient vectors
in $\{0,\ldots,9\}^L$ by their sums modulo one. Replacing $Qx_i$ by
its recorded label, or by any of its three choices in $A^+$, preserves
this distinction modulo $Q$, since $Q/(11M)\gg(\log b)^2$ exceeds
the total possible error $9L\cdot7/4$ eventually. Even arbitrary
changes of up to three grid units to each recorded label are harmless.

## Counting the directions

Keep $m\ge L/9$ recorded labels in one residue modulo nine. For
fixed $h$ take all signed sums with $h$ distinct positive and $h$
distinct negative positions among these, all $2h$ positions disjoint.
There are $\binom mh\binom{m-h}h$ distinct differences, by (1).
Every such difference $d$ is divisible by nine. Add one to a positive
label. Then $u=d+1$ is a direction and the pair $\{0,1\}$ multiplied
by $u$ has a translate in $hA^+$. For a different unit step $r$
adjust a positive and a negative label together by a net $r$ units
and use $u=(d+r)/r\pmod Q$. This only needs enlargement by
$\lceil |r|/2\rceil$.

For the growing $h$ claim take independent uniform coefficients
alternately from $\{-5,\ldots,4\}$ and $\{-4,\ldots,5\}$ on the
first $L-\lceil 100\sqrt L\rceil$ positions. The positive and absolute
negative totals have means $5(L-\lceil100\sqrt L\rceil)/4+O(1)$
and variances at most $25L$. By Chebyshev at least half the vectors
have both totals within $20\sqrt L$ of their means. Pigeonhole their
signed total. There remain $10^{L-O(\sqrt L)}$ vectors having one
common imbalance and distinct signed sums modulo $Q$, since pairwise
coefficient differences have modulus at most nine. Use reserved
positions to fill both totals to $h$, first compensating the common
imbalance by an identical addition on one side, then padding the two
sides equally. Each deficit is below $150\sqrt L$, so five copies
per position suffice. The resulting differences remain distinct.
Adjust the positive labels by at most four units in total to make
the difference one modulo nine, using one-unit changes in separate
summands. This costs a factor at most nine in the count.

For the consecutive directions use only $0\le i<R=L-J$, so every
$i+j$ with $0\le j\le J$ lies in the same row. Put
$a_i=\lfloor Qx_i\rfloor$ and partition the residuals $Qx_i-a_i$
in $T=2\cdot10^J$ equal cells.
For each cell the associated labels $a_i$ form a set with distinct
nonzero ordered differences by (1). For $j\le J$ round $10^j$
times the cell midpoint to give the common shift. The resulting labels
$10^j a_i$ plus that shift differ from the recorded labels at the
shifted starts by at most $1/4+1/2+3/4<2$ modulo $Q$ and hence belong
to $A^+$. Since $R\ge L/2$, the largest cell contains at least
$R/T\ge L/(4\cdot10^J)$ labels.

Count **all** within-cell ordered pairs of distinct indices. By
Cauchy–Schwarz and $T\le L/8\le R/4$, there are at least
$R^2/T-R\ge 3R^2/(4T)\gg L^2/10^J$ distinct nonzero differences $d$.
Each $10^jd$ is a difference of two elements of $A^+$ for every
$j\le J$. If $C_t$ counts those $d$ with $v_3(d)=t$, some $t$
has $3^t C_t\ge(2/3)\sum C_t$ by summing a geometric series.
Keep a common unit residue $r\bmod9$ of $d/3^t$ among at least
$C_t/6$ of them, using canonical representatives. Each such $d$
has at least $3^t/3$ solutions $u\equiv1\pmod9$ to
$u3^tr=d\pmod Q$. The factor three allows for $Q/3^t=3$.
These solution sets are disjoint, proving the claim with step $3^tr$.
Here several directions can yield the same difference.

## A sharp separation

Choose the [sparse integer Subspace Theorem control](20261227-sparse-subspace.md)
on the permitted square positions. The gaps outside them are sublinear,
so under the cited input such a control exists. It has only the three
recurrent pairs $00,01,10$. At all large levels every sampled word of
length $D=\lceil\log_{10}(4Q)\rceil$ has at most one nonzero digit.
Thus $|A^+|\le3(D+1)$ even on the **whole** window. For every unit
step $r$ each successful direction gives a different element of
$hA^+-hA^+$ and there are at most $[3(D+1)]^{2h}=O_h(L^{2h})$ of them.
The same control attains the lower bounds at every large level, since
its one-term separation follows from the integer theorem just as for π.

The pair count is consequently sharp for that arithmetic input.
Covering nearly all directions for one unit pair would make the
difference set of limiting tails the whole circle and hence give
[at least fifteen recurrent pairs](20261227-fifteen-pairs.md).
Indeed $ru/Q$ runs through a translated mesh of step $9/Q$, and
omitting $o(Q)$ points leaves a dense mesh in the limit. The proved
count is far smaller. Neither a fixed pair nor the short consecutive
row gives the unbounded rounded-direction score needed for all words.
