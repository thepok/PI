# Arbitrary real tails on moving templates

**Label — proof sketch.** Use the actual $R_m,g_m,w_m$ from
[three rows](20261229-three-rows.md). Logs are decimal. Put
$\sigma=4.441788\ldots,\ \beta=1.428486\ldots$ and
$\omega=\sigma+\beta=5.870274\ldots$. On row $m$ observe $R_m$
modulo each prime $m/64<p<4m$. Say a real $x$ passes that row if
some integer $r$ satisfies
$$
 |r-xg_m|\le5,\qquad
 \sum_{p\ \mathrm{observed},\ r\not\equiv R_m\bmod p}\log p\le .03m.
$$
This is a **single-row** test. Centers and lifts can vary from row to row.

Fix $0<a_0<a_1<\omega$. There are constants $\tau>1$, $\delta>0$
and $c>0$ with the following property on every sufficiently large
$[N,\tau N]$. Choose **any** real $B$, either sign $\epsilon=\pm1$,
and any real profile $t_m$ with successive increments in $[a_0,a_1]$.
For at least $cN$ rows **all** the following templates fail,
simultaneously:
$$
 x=u\,10^{-\lfloor A m\rfloor} + W B,\qquad
 W=0\quad\text{or}\quad W=v\,10^{\epsilon d},
 \quad d\in\mathbb Z,\quad |d-t_m|\le\delta m.                 \tag{1}
$$
Here $u$ is any integer, and $1\le |v|<10$ is any signed decimal
with at most $\lfloor b m\rfloor$ places after the point.
Take $A=.75,\ b=.05$. If omitting every prime in $\Phi_m$ one
may take $A=.45,\ b=.05$. All of $u,v,d$ and the zero choice
are free to change on every row. The profile, sign and $B$ can be
chosen afresh on each entire window.

* With $B=1,\epsilon=-1,t_m=4.41m$, this excludes an arbitrary
  initial $.75m$ digits plus a freely chosen block beginning with a
  nonzero digit at any allowed position near $4.41m$. Its next
  $.05m$ digits are unrestricted. Thus the block can extend beyond
  the $\sigma m$ precision of the test. The digits in the gap are
  zero in this example.
* With $\epsilon=1$ the result holds for readings from an
  **arbitrary common infinite tape**. For example take $B=\pi$
  and $v=1$. At every rejecting row all the actual shifted tails
  with shift anywhere in $[t_m-\delta m,t_m+\delta m]$ (for
  nonnegative shifts) fail, even after replacing the integer part and
  the first $\lfloor A m\rfloor$ digits arbitrarily. This statement
  uses the whole suffix, with no bound on its denominator.
* More explicitly, on the same rejecting rows, simultaneously for
  (1) and every product $P$ of observed primes after discarding up
  to $.03m$ of log weight,
  $$
                \|g_m(\pi-x)/P\|>4/P .
  $$
  Otherwise $r=R_m-jP$ with a suitable integer $j$ would pass, since
  $|R_m-\pi g_m|<1$ eventually.

The proof eliminates the arbitrary second stream locally. It uses
the residues again at much later rows to identify two coefficients
of the remaining solution.

## Three columns and their two smaller directions

Write $P_m=(R_m,g_m,Z_m)$ for the three columns of
[three rows](20261229-three-rows.md), $Z_m=w_m d_m'$ using the
third rational primitive. Their consecutive triple determinant
$J_m$ has $\log|J_m|=(\sigma-2\beta)m+o(m)$. They solve the same
normalized recurrence. On $[N,\tau N]$ each row within $o(N)$
of a triple is obtained from that triple by rational coefficients
of log height $o(N)$, by the
[short transfer estimate](20261229-small-shell.md#transfer-on-a-short-interval).
Here and below $\tau$ is fixed, however large.

There is a real $\zeta$ for which the two columns
$Y_m=(R_m-\pi g_m,Z_m-\zeta g_m)$ satisfy
$$
 |Y_m|\le10^{-\beta m+o(m)},\qquad
 |\det[Y_m;Y_{m+h}]|=10^{-2\beta m+o(m)}
                        \quad(1\le h\le5).                     \tag{2}
$$
Here semicolon inside a matrix means stacking rows. To see this,
divide any normalized solution by $g_m$. In the original recurrence
this amounts to dividing by its solution $b_m$ whose consecutive ratio
tends to the large root $\Lambda$ by
[grid neighbors](20261228-grid-neighbors.md). The recurrence for
the resulting ratio has a constant solution and limiting roots
$1,\lambda,\bar\lambda$, where $\lambda$ is the nonreal small root
divided by $\Lambda$. Thus first differences have an order-two
recurrence tending to the companion matrix $L$ with roots
$\lambda,\bar\lambda$ of modulus $10^{-\omega}$. They contract at
any slightly weaker rate in its eigenbasis. The ratios converge, to
$\pi$ and some $\zeta$ for these columns, and the tails are bounded
by summing differences. This proves the upper bound.

For either centered ratio its values at $m,m+h$ are a linear map of
its first differences at $m,m+1$. That map tends to
$$
 -\begin{pmatrix}e_1^t\\ e_1^t L^h\end{pmatrix}(I-L)^{-1},
$$
using the forward pair of differences as state. This follows by
summing the uniformly contracting products. The limit is invertible
since $\lambda/\bar\lambda$ is not a root of unity by the
[irrational phase](20260906-salikhov-mod5-support.md#irrational-phase).
The determinant of the two difference columns at $m,m+1$ has
absolute value $|J_m|/(g_m g_{m+1}g_{m+2})$ by subtracting rows.
Restoring the two factors $g_m,g_{m+h}$ proves (2).

## Recovering the first stream on small packets

Suppose the assertion fails for a fixed sufficiently large $\tau$
to be chosen below. Along a sequence $N\to\infty$ we can then
choose the data so that only $o(N)$ rows reject all templates,
and replace $\delta m$ by $o(N)$ uniformly, by taking $\delta$
and the exceptional proportion tending to zero. On each successful
row choose one witness and put
$$
 s_m=r_m-u_m10^{-\lfloor Am\rfloor}g_m,\qquad
                  |s_m-BW_mg_m|\le5 .
$$
Choose $H=o(N)$ tending to infinity so that the number of failed
rows, the deviations $|d-t_m|$ on active ($W_m\ne0$) rows, and
the uniform log errors in (2) and $\log g_m=\sigma m+o(m)$
are all $o(H)$. Statements at the right boundary may use a
bounded number of extra rows of the actual recurrence.

For each integer $t\in[N,\tau N]$, choose a packet of successful
rows within $O(H)$ of $t$. Choose four runs of six consecutive
successful rows, with first positions $q+jH+o(H)$ for
$j=0,1,2,3$, translating $q=t+O(H)$ to stay inside the window.
This is possible since only $o(H)$ rows failed. If any run contains
three consecutive zero choices use that triple alone. Otherwise
each run contains at least two active rows. Choose two active rows
from each of the first two runs and one from each remaining run.

The six selected rows in the latter case give an invertible matrix
$$
                           [P_m,\ W_m P_m].                     \tag{3}
$$
Replace $P$ by the columns $Y,g$ in both parts. Expand the determinant
in groups $Y,g,WY,Wg$ of sizes $2,1,2,1$. For positive sign their
increasing growth order is $Y,WY,g,Wg$. For negative sign it is
$WY,Y,Wg,g$. More precisely the log weights are
$-\beta m,\sigma m,-\beta m+\epsilon t_m,\sigma m+\epsilon t_m$,
respectively, in the original group order. Between any two runs
the weight difference of any faster and slower group increases by
at least $\min(a_0,\omega-a_1)H-o(H)$. Hence the largest sum assigns
the groups in increasing order to the four runs. Every other
assignment loses $\gg H$ by interchanging an inversion across runs.
The ordered term attains its assigned exponent up to $o(H)$ by
(2) on each pair of rows. All other terms have the corresponding
upper bounds. This proves invertibility independently of the signs
of individual $v_m$ and of the absolute offset in $t_m$.

Use normalized coordinates based at the triple $t,t+1,t+2$.
Thus write $P_m=L_m[P_t;P_{t+1};P_{t+2}]$ with $L_m$ a rational row
of log height $o(N)$. To perform interpolation on a six-row packet
use the rows $[L_m,W_m L_m]$. On this packet and any one adjacent
packet the $W_m$ may be multiplied by one common power of ten so
that they are integers of log size at most $bt+o(N)$, since their
active exponents vary by $o(N)$ and their mantissa denominators
divide nested powers of ten. This scaling leaves the first three
unknowns unchanged. Clearing the finitely many $L_m$ denominators
costs $o(N)$. Thus all order-six determinants on these rows have
integer versions of log size at most $3bt+o(N)$, since only three
columns contain $W_m$.

Fit $s$ on the packet by the sum of an ordinary recurrence solution
and $W_m$ times a second solution. On a zero packet fit only the first
solution. The ordinary solution's three coordinates at $t,t+1,t+2$
are rational linear combinations of the packet values with numerators
and common denominator of log size at most $3bt+o(N)$, by Cramer's
rule. Their sizes are at most $10^{3bt+o(N)}$ since one can subtract
$BW_m g_m$ first without changing them. Moreover their rational
heights are $O(t)$ since the packet inputs have denominators dividing
a common $4^{m_*}10^{\lfloor A m_*\rfloor}$ for the largest row
$m_*$. These bounds apply also to zero packets.

## Adjacent packets predict the same first solution

Take neighboring packet starts $t,t+1$. If either packet has six
rows, use such a packet to predict each row of the other. The
linear relation between six input rows and the seventh row has
integer coefficients of log size at most $3bt+o(N)$ by the preceding
minor bound, with nonzero coefficient at the predicted row. If
both packets are zero triples use the ordinary three-dimensional
map instead. Apply this relation to the corresponding $s_m$.
It annihilates the added $BW_m g_m$, so on multiplying by
$4^{m_*}10^{\lfloor A m_*\rfloor}$ the resulting integer has
log size at most
$$
                       (\log 4+A+3b)t+o(N).
$$
Every common matched prime divides it. Indeed $g_m$ is divisible
by $p$ in the local ring at $p$, the template denominators are supported
at two and five, and the same relation annihilates $R$ exactly.

The common matched weight is at least $(L-7\cdot.03)t-o(N)$,
where $L=(4-1/64)\log e>1.7303$ for the full band and
$L>1.4511$ for the band omitting $\Phi_m$ by
[three rows](20261229-three-rows.md). The common sets before
mismatches lose only $o(N)$ by the prime number theorem, since the
fractional-part test on this band has only a bounded number of
intervals. In both cases $\log 4+A+3b<L-.21$. Hence the integer
vanishes, proving every prediction exact. Two full packets now
have the same ordinary solution by uniqueness. A zero packet
also determines that solution uniquely because its three inputs
annihilate the second part trivially. This propagates one global
ordinary solution $S$ across all packets.

## Late primes fix its coefficients

Write $S=cR+dg+fZ$. From the first packet the three rational
coefficients have log heights at most $C N$ for an absolute $C$
independent of $\tau$ for all sufficiently large $N$ at fixed $\tau$.
Indeed the projection bounds at $t=N$ have that size. The entries
of $[R,g,Z]$ there also have log heights $O(N)$. For $Z$ this
follows from the odd-prime primitive bounds of
[grid length](20261229-grid-length.md), the exponential real size
from the recurrence, and at most $O(N)$ powers of two in its
denominator by the primitive formula. Inversion is in fixed dimension.

Now take the last packet, $t=\lfloor\tau N\rfloor$. Use primes
$2t+o(N)<p<3t-o(N)$, with the endpoint strips wide enough that
these primes are observed on every packet row. The total log weight
is $(\log e)t+o(N)$. Exclude all packet mismatches and primes
dividing the common denominator of the projection matrix. The
remaining weight is at least
$$
                 (\log e-6\cdot.03-3b)t-o(N)>.10t
$$
eventually. At these primes the fitted first solution equals $R$
modulo $p$ on $t,t+1,t+2$, since $s_m\equiv R_m$ on the packet
and the ordinary projection reproduces $R$.

Outside a further $O(\log t)$ weight, $[R,g/p,Z]$ on this triple
is integral with unit determinant by class C of
[three rows](20261229-three-rows.md). This particular class needs
only the factorial formula, since $J$ has valuation one and $Z$
is integral. Excluding the denominators of $c,d,f$ now forces
$c-1\equiv f\equiv0\bmod p$. Taking $\tau$ sufficiently large
compared with $C$ makes the total remaining weight larger than the
log heights of $c-1$ and $f$. Consequently $S=R+dg$ exactly.

By the last projection bound,
$$
                     |d+\pi|\le10^{-(\sigma-3b)t+o(N)} .
$$
For completeness this is already impossible using only the actual
approximants. At $j=\lfloor t/2\rfloor$ and the next two indices,
$y_j=R_j/g_j$ has reduced denominator at most
$10^{(\sigma+\log 4)j+o(N)}$ since $4^j g_j$ is integral.
Also $|y_j-\pi|\le10^{-\omega j+o(N)}$. As
$\omega>\sigma+\log 4$ and $2(\sigma-3b)>\sigma+\log4$,
increasing the fixed $\tau$ if necessary gives
$|d+y_j|$ strictly smaller than the reciprocal product of the
denominators of $d,y_j$. Hence all three ratios equal $-d$,
contradicting the nonzero determinant $J_j$. This proves (1)'s
rejection assertion.

## Scope

The common tape can itself be restricted to any of the 90
[isolated-digit menus](20261228-grid-words.md). Its digits are otherwise unrestricted. What
matters is that the reading positions move, with slope separated
from zero and from $\omega$. Allowing a stationary reading would
fail immediately by taking $B=\pi$ and $x=B$ on every row. The
argument leaves open whether $\pi$'s original digits eventually
use such a menu. It does not exclude arbitrary independently
chosen suffixes on successive rows.
