# How much cancellation must the lag-two test see?

**Label** — `proof sketch`. Use the notation of the
[lag-two test](20261227-lag-two.md). For $x_n=\{10^n x\}$ put
$e(t)=\exp(2\pi i t)$, $w(t)=1-\cos(2\pi t)$, $W_n=w(99x_n)$,
$D=\sum_{n\in I}W_n$ and $A=\sum_{n\in I}W_n e(x_{n+1})$.
The cancellation deficit is
$$
 H=D-|A|=\min_{\theta\in\mathbb R}
 \sum_{n\in I}W_n w(x_{n+1}-\theta).
$$
For every real $x$ and every finite interval $I$ of consecutive starts,
the finite certificate below gives
$$
 H\ge .00115D-1/300. \tag{1}
$$
Any universal coefficient with bounded additive loss is below
$.0011774$, even restricting to irrational three-pair examples.
A shorter argument without enumeration gives a smaller positive
coefficient. The original sufficient four-pair test was $H>.2D+1/4$.
Part II improves that test to $H>.095400219D+.15$. It is enough
to pass on arbitrarily late intervals.

For $x=\pi$ and $I=[\lceil N^{3/4}\rceil,N)$, the
[common multiplier argument](20261227-common-multiplier.md), conditional
on Anderson's Theorem 4, gives $D\gg G(N)=(\log N)^{3/2}/\log\log N$.
Consequently $H\gg G(N)$ as well. The end of Part I gives a simultaneous
estimate for weighted polynomials of every fixed degree.

## Part I. Universal lower estimates

## Direct bound without enumeration

Put $a=w(1/11)$. For every $t$ one has
$$
 w(t)^2\ge a w(t)+\frac{a}{11}\big(w(t)-w(10t)\big).
$$
Indeed $w(10t)/w(t)$ extends to a polynomial $R(u)$ in $u=w(t)$
of degree nine, by the multiple-angle identity. Its value at zero is
100 and its nine roots, counted with multiplicity, are $w(j/10)$ for
$1\le j\le9$. The four interior roots are double by differentiation,
and 2 is a root. Thus on $[0,w(1/10)]$ it is a product of nonnegative
decreasing affine factors, hence convex by the product rule.
Its tangent at $a$ is $12-11u/a$, by differentiating at $t=1/11$.
The tangent is nonpositive from the first root onwards, so $R(u)$
dominates it everywhere on $[0,2]$. Rearrangement gives the inequality.

Write $z_n=e(x_{n+1})$ and let $\zeta=e(\theta)$ minimize the deficit.
Omit the first start of $I$ from sums marked with a prime. Since
$99=11\cdot9$, the chord inequality for the eleventh power gives
$|z_n-z_{n-1}|^2\ge 2W_n/121$. Also $W_n\le100W_{n-1}$.
The Euclidean triangle inequality through $\zeta$ gives
$$
 \left(\frac2{121}\sum_n' W_n^2\right)^{1/2}
 \le\left(\sum_n' W_n|z_n-z_{n-1}|^2\right)^{1/2}
 \le (1+10)\sqrt{2H}.
$$
Telescoping the first inequality of this section over the same starts
yields $H\ge a(D-2-2/11)/11^4$.

## Finite certificate for (1)

Set $Tt=\{10t\}$, $W(t)=w(99t)$, $c=.00115$ and $q=.00003$.
For each fixed direction $\theta$ bound the path sums of
$$
 F_\theta(t)=W(t)(w(Tt-\theta)-c-q)+qW(Tt).
$$
The extra difference telescopes. If $\|99t\|\le1/20$, then
$W(Tt)\ge40W(t)$ by the sine bounds
$\sin(\pi u)\le\pi u$ and $\sin(10\pi u)\ge20u$ for
$0\le u\le1/20$. Hence $F_\theta(t)\ge0$ there because $39q\ge c$.
This handles the zeros of $W$ exactly. Translating $t,\theta$ together
by $j/9$ leaves $F$ unchanged and commutes with $T$ on the circle.
Reflection also preserves it, so it suffices to take $0\le\theta\le1/18$.

Take $M=36000$ and $S=10^7$. State $i$ denotes
$[i/M,(i+1)/M)$ for $0\le i<M$. Edge $r$ denotes
$[r/(10M),(r+1)/(10M))$, from $i=\lfloor r/10\rfloor$ to
$j=r\bmod M$. For each angular interval $[l/M,u/M]$ the check
computes an integer lower bound $B_r$ on $S^2F_\theta(t)$ over the
whole edge and angular interval. It finds nonpositive integer labels
$L_i$ satisfying
$$
 B_r\ge L_i-L_j,\qquad
 \min_i L_i-2qS^2\ge -S^2/300 .
$$
Summing on any orbit gives (1) after undoing the telescoping term
and minimizing over $\theta$. To find labels start with zero and
replace each $L_i$ by the minimum of itself and all $B_r+L_j$ on
outgoing edges. Check the inequalities directly at stabilization.
If needed bisect the angular interval and try both halves.

**Integer bounds.** For each of $99t,99Tt,Tt-\theta$, the minimum
and maximum distance to an integer over the corresponding closed
range are the center distance minus or plus the half-width, clipped
to $[0,1/2]$. These endpoints are on the $1/(10M)$ grid. Use the
monotonicity of $w$ on $[0,1/2]$. The table stores the floor of $S$
times the degree-20 polynomial for $1-\cos v$ at
$v=2(3.14159265)t$ on that half-circle. It is a lower bound, and
adding two units suffices for an upper bound. Indeed the angle error
is below $4\cdot10^{-9}$ and the alternating remainder is at most
$\pi^{22}/22!<8\cdot10^{-11}$. Use the upper bound for $W$ when
the lower bound for $w(Tt-\theta)-c-q$ is negative. Take the maximum
with zero on edges wholly in the small-distance region above.
All polynomial evaluations use unbounded integers. The subsequent
arrays fit signed 64-bit arithmetic since even $13\cdot4S^2<2^{63}$
and $0\le W,w\le2$. Each edge cost is between $-4S^2$ and $4S^2$,
using the upper cap $2S$ for the weights.

**Label** — `experiment` for the execution. Run
`python workflows/experiments/pi_lag_strength_audit.py` with NumPy.
The 48 angular intervals certified all 360,000 edges each. The largest
number of updates was 11 and the least label was $-295940812214$
in units of $10^{-14}$. This is a finite integer check, without
a Lean replay.

## Ceiling and a three-pair control

For the periodic decimal with cycle $00101$ let $t_j$ be the five cyclic
rotations read as integers divided by 99999. At $\theta=257/40000$,
$$
 \frac{\sum_j W(t_j)w(10t_j-\theta)}
      {\sum_j W(t_j)}<.0011774 .
$$
The same script checks the strict comparison by rational arithmetic
using the degree-20 lower polynomial at $\pi_0=3.14159265358979$,
with $10^{-10}$ added for the upper bound after reducing arguments to
the half-circle. Therefore the minimum over directions also satisfies
it. Concatenate $(00101)^j0$ for $j=1,2,\ldots$. The rare extra zero
gives runs of three zeros with unbounded gaps, proving irrationality.
Exactly $00,01,10$ recur. On each long periodic piece the comparison
to the infinite periodic expansion costs $O(1)$ in both sums, by
geometric decay of the tail error and the fixed Lipschitz constants.
The denominator grows linearly in the piece length, proving the
claimed ceiling even along arbitrarily late intervals.

The ceiling also survives the all-base approximation bounds. Put
$v=00101$ and choose independent fair blocks $v^L00$ and $v^L01$
for one fixed sufficiently large $L$. Every complete block contributes
$L$ times the two periodic sums above, up to $O(1)$ uniformly in $L$
and the continuation. Thus at the same fixed direction each complete
block has ratio bounded strictly below $.0011774$ by a uniform margin.
The two incomplete end blocks cost $O(L)$, so the strict inequality
holds on every sufficiently long window. The recurrent pairs remain
$00,01,10$. This law is Ahlfors regular of dimension
$(\log_{10}2)/(5L+2)$ by the aligned cylinders. The all-base control
in the common multiplier note therefore applies almost surely,
including the stated finite-prime inequalities.

## A weighted Gram bound for actual π

Fix an integer $k\ge1$. With the same late interval and arithmetic
input as above, simultaneously for every $P(z)=\sum_{r=0}^k a_r z^r$,
$$
 \sum_{n\in I} W_n |P(e(x_{n+1}))|^2
 \gg_k G(N)\sum_{r=0}^k|a_r|^2.
$$
Take $m=\operatorname{lcm}_{1\le r\le\max(2,k)}(10^r-1)$.
On each packed interval of $24U$ starts choose $j$ after its first
$k$ starts such that $\|m x_j\|\ge1/11$. Otherwise the nearest-integer
errors on the trimmed interval multiply by ten at every step, giving
an error below $10^{-6U}$ at its first start for large $U$. This
contradicts the unmarked-band bound since $m$ is fixed.

Put $\delta=1/(11m10^k)$. For $j-k\le p\le j$,
$\|99x_p\|\ge\delta$ since $99\mid m$ and $j-p\le k$.
For $j-k\le p<q\le j$,
$$
 \|x_{q+1}-x_{p+1}\|=\|(10^{q-p}-1)x_{p+1}\|\ge\delta.
$$
Indeed multiplication by the integer
$10^{j-p-1}m/(10^{q-p}-1)$ takes this difference to $m x_j$
modulo one. Thus all $k+1$ sampling points are distinct with chords
at least $4\delta$, and all their weights are at least $w(\delta)$.
The Vandermonde matrix has determinant of modulus at least
$(4\delta)^{k(k+1)/2}$ and operator norm at most $k+1$.
Its least singular value is therefore bounded below in terms of $k$.
Sum the resulting estimates over the disjoint packed intervals.
The same proof applies to any fixed finite list of distinct integer
frequencies by shifting the smallest to zero.

These are estimates for continuous phases. The three-pair examples
in the common multiplier note also admit the polynomial bound,
since they share the unmarked bands. Neither bound forces two
different intervening **digits** at lag-two failures.

## Part II. A nearly sharp lag-two test for four recurrent pairs

**Label** — `proof sketch`, with a finite integer certificate.
In the notation of the [lag-two test](20261227-lag-two.md), write
$x_n=\{10^n x\}$, $w(t)=1-\cos(2\pi t)$, $W_n=w(99x_n)$,
$D=\sum_{n\in I}W_n$ and $A=\sum_{n\in I}W_n\exp(2\pi i x_{n+1})$.
Put $H=D-|A|$. For any irrational $x$ with at most three recurrent
decimal pairs, every sufficiently late finite interval $I$ satisfies
$$
 H\le .095400219D+.15. \tag{2}
$$
No coefficient at or below $.095400218$ works with any bounded
additive loss. The earlier bound was $.2D+.25$.

**LAG27** — `conjecture`. For $x=\pi$ there are arbitrarily late
27-start windows with $.904599781D-|A|>.15$. Such windows would
force four recurrent pairs. Any interval lengths suffice in (2).
The unconditional geometric bound on $H$ and the quantitative
growth estimate for actual $\pi$ in Part I do not reach
this threshold.

## Upper certificate

Reflect and translate as in the earlier test. On a sufficiently late
tail one may work with digits $0,h$ with no consecutive $h$'s,
$1\le h\le9$. Reflection conjugates $A$. Translation by an integer
multiple of $1/9$ rotates it and preserves $D$. With $Tt=\{10t\}$
and $W(t)=w(99t)$, fix $c=.095400219$, $q=.021$, and choose a
direction $\theta_h$ from the following list, in order from 1 to 9,
in units of $10^{-6}$ turns.
$$
 (5400,10900,16100,21000,25300,28500,29300,24374,9100).
$$
Let
$$
 F_h(t)=W(t)(w(Tt-\theta_h)-c+q)-qW(Tt).
$$
If $\|99t\|\le .01$, then $W(Tt)\ge96W(t)$. Indeed for
$0<u\le .01$, $\sin(10\pi u)/\sin(\pi u)\ge10(1-\pi^2/600)$
by the cubic lower bound and linear upper bound, and the zero case
is immediate. Since $95q>2-c$, we have $F_h(t)\le0$ there.

The states are the 233 binary words of length 11 avoiding $11$.
Each of the 377 allowed length-12 words gives an edge from its
length-11 prefix to its length-11 suffix. Read the word as a decimal
integer $m$. Every represented shift lies in
$$
 [hm,hm+10h/99]\,10^{-12}
$$
because the largest tail alternates. On this interval take lower
and upper bounds on $W(t)$, an upper bound on $w(10t-\theta_h)$,
and a lower bound on $w(990t)$. Multiply the upper bound on the
parenthesis defining $F_h$ by the upper bound on $W$ if nonnegative,
and by its lower bound otherwise. Subtract the lower bound on
$qW(Tt)$ and cap the result at zero for intervals wholly in the
small-weight region just proved.

The script uses $S=10^{12}$. Each bound for $w$ is in units of
$1/S$, so an upper edge cost $B_{ij}$ for $F_h$ is in units of
$1/S^2$. The distance from a real interval to the nearest integer
ranges from the center distance minus its half-width to the center
distance plus its half-width, clipped to $[0,1/2]$. At these endpoints
use the floor of $S$ times the degree-24 Taylor polynomial of
$1-\cos(2\pi_0 t)$, where $\pi_0=3.14159265358979$. This gives
the lower bound at the left endpoint. Add two units at the right
endpoint for an upper bound, since the total error is at most
$\pi-\pi_0+\pi^{26}/26!<1/S$. The script checks this estimate by
alternating rational bounds in Machin's formula. All integers have
unbounded precision.

Starting from zero labels $L_i$, replace each by the maximum of
itself and all $B_{ij}+L_j$ over outgoing edges. The script checks
the resulting inequalities for every gap and edge,
$$
 B_{ij}\le L_i-L_j,\qquad
 0\le L_i,\qquad \max_i L_i/S^2+2q\le .15 .
$$
Summing on any legal path bounds the sum of $F_h$ by
$\max_i L_i/S^2$. The $q$-terms telescope with loss at most $2q$.
Finally $H$ is the minimum over directions of the weighted sum of
$w(x_{n+1}-\theta)$, so using $\theta_h$ proves (2).

## Sharpness and a strict improvement

Use the periodic word $v=0^{12}(80)^5 8$. On a complete period
$H/D>.095400218$. The exact check uses the cyclic rotations $t_i$
of the word read as integers divided by $10^{|v|}-1$ and
$$
 D^2-|A|^2=\sum_{i,j} W(t_i)W(t_j)w(10(t_i-t_j)).
$$
Lower-bound the right-hand side and upper-bound $D$ as above to
compare with $r(2-r)D^2$ for $r=.095400218$. Concatenate $v^j0$
for consecutive $j\ge1$. Extra zeros give longer runs of zeros
with unbounded gaps, proving irrationality. Only $00,08,80$ recur.
On the long pieces the numerator and denominator differ from the
periodic comparison by $O(1)$, by the Lipschitz bounds for these
fixed functions and geometric decay of the tail discrepancy.
This proves the coefficient obstruction even on arbitrarily late
intervals with $D\to\infty$.

The same obstruction is compatible with the all-base approximation
bounds in the [common multiplier note](20261227-common-multiplier.md).
Choose independent fair blocks $v^L00$ and $v^L08$ with one fixed
sufficiently large $L$. Each has only $O(1)$ error in $D$ and $A$
from $L$ complete periods, uniformly over continuations. Thus each
has $H/D>.095400218$ by a fixed margin. The triangle inequality
preserves this lower ratio under concatenation. The two end pieces
cost $O(L)$, so every sufficiently long window retains the strict
inequality. This is an Ahlfors regular law of positive dimension by
its aligned cylinders, giving the all-base control almost surely.

For a strict separation take the concatenation of $(120102)^j1$.
There are arbitrarily long periodic pieces and isolated occurrences
of $11$ at their boundaries, so the decimal is irrational. No $00$
or $22$ occurs. All shifts lie between $.01$ and
$.21+2/900$. Projection at the midpoint gives $|A|\ge .8D$ on every
window, since $\cos(\pi(.20+2/900))>.8$. The old test always fails.
Yet the same exact check on $120102$ gives $H/D>.17$ and $D>.83$
per period. The weight repeats after three starts since moving
three places replaces each digit $d$ by $2-d$. Hence the remaining
three starts after four periods have half a period's weight.
The minimum defining $H$ is superadditive on adjacent windows.
Writing $D_6$ for a period's weight, the 27-start score exceeds
$(4\cdot.17-4.5\cdot.095400219)D_6>.15$.
Arbitrarily late 27-start windows pass by continuity deep inside
the periodic pieces.

## Reproducible checks

**Label** — `experiment` for the executions. Run
`python workflows/experiments/pi_lag_three_audit.py` for the
finite certificate. The maximum number of label updates was 19.
The largest label was $106085361985437404111655$ in units of
$10^{-24}$. The check includes both periodic comparisons.
There is no Lean replay.

Run `python workflows/experiments/pi_lag_three_windows.py`
with NumPy for the separate sample calibration. It uses the original
lag audit's five-digit truncations and bounds. Each weight error is
at most nine units and each weighted component error at most 28
in units of $10^{-5}$. Rounding down the weighted mass term, taking
a verified integer upper bound for the complex norm and subtracting
49 units per start covers all errors since
$.904599781\cdot9+1.42\cdot28<49$.

| Starts | Eligible windows | Minimum lower bound on $.904599781D-\lvert A\rvert$ | Windows without a certificate |
|---:|---:|---:|---:|
| 20 | 4,699,975 | −.66477 | 72 |
| 24 | 4,699,971 | −.18157 | 5 |
| 25 | 4,699,970 | −.16274 | 3 |
| 26 | 4,699,969 | −.19677 | 1 |
| 27 | 4,699,968 | .35436 | 0 |
| 28 | 4,699,967 | .38808 | 0 |
| 32 | 4,699,963 | .88644 | 0 |
| 64 | 4,699,931 | 16.54696 | 0 |

The shortest window passing at **every** eligible start in this
sample is exactly 27. At zero-based start 4,503,787, every length
from 1 through 26 has score **at most** .06241. For this check
round the mass term up, round the norm down by integer square root,
and add 49 units per start.

These are checks of the stored prefix allowing arbitrary later digits.
They do not give LAG27 or even one hit beyond the prefix.
