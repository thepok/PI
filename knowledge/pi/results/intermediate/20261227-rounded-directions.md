# Translated sets of rounded labels

**Label** — `proof sketch`. The [repeated-residue test](20261227-repeated-residues.md)
synchronizes one set of starts through a long piece of the decimal.
Here a different set of starts, with an arbitrary new translation,
can serve at every step. Only $O(\log k)$ digits at any one start are used.
The fraction of steps served can tend to zero.

Write $N=2^k$, $H=\lfloor\sqrt k\rfloor$, and let $q$ be the largest
power of three at most $2k$. For any power of three $q\le Q\le k^4$ put
$D=\lceil\log_{10}(4Q)\rceil$. Take the integer $P_n$ written by the
first $D$ digits of $x_n=\{10^n x\}$, using terminating expansions
at endpoints. In $\mathbf Z/Q$ put
$$
 A=\left\{\left\lfloor QP_n10^{-D}+\tfrac12\right\rfloor:
             N\le n<2N+2k\right\},\qquad A^+=A+\{-1,0,1\}.
$$
Each point of $A^+/Q$ is within $7/(4Q)$ on the circle of a sampled $x_n$.

Take any nonempty set $S\subset\mathbf Z/Q$ of size $s$. For a random
unit $u$ let $\eta$ be the probability that
$$
                         c+uS\subset A^+                       \tag{1}
$$
for **some** $c\bmod Q$, chosen separately at each $u$. Use either row.

| Sampling law | Score |
|---|---|
| Uniform $u\equiv1\pmod9$ modulo $Q$ | $s\eta$ |
| Only for $Q=q$, take $u=10^j$ with the common sampling law below | $\min(s,k^{1/12})\eta$ |

In the second row set $J=\lfloor H/3\rfloor$, $z=3^{\lfloor(\log_3 k)/3\rfloor}$,
$L=\lfloor J/4\rfloor$, $B=\lfloor J/(2z)\rfloor$. At large $k$ take
$j=v+w+rz$ with $0\le v,w<L$ and $0\le r<B$ independent uniform
integers. So $0\le j<J$. Let $F_k(x)$ be the maximum score across
all the choices. Using just the first row with consecutive
$S=\{0,\ldots,s-1\}$ gives an especially simple sufficient test
by counting directions of arithmetic progressions.

**Label** — `conjecture`. $F_k(\pi)$ is unbounded.

**Label** — `proof sketch`. Both arrows are strict over irrational inputs.
$$
 \limsup R_k^{(1)}(x)=\infty
 \quad\Longrightarrow\quad \limsup F_k(x)=\infty
 \quad\Longrightarrow\quad \text{every decimal word occurs in }x.
$$
Here $R_k^{(1)}$ permits even radius one in the repeated-residue test.
A score $E>0$ supplies every word of width $d=10^{-\ell}\ge C/\sqrt E$
at $\gg sd$ distinct sampled starts. In the first row with consecutive
$S$, width $C/E$ suffices for the same conclusion.

## Why this reaches the prescribed cylinder

Write $e(t)=\exp(2\pi i t)$, $h>0$ integral and
$V_h(u)=s^{-1}\sum_{a\in S}e(hua/Q)$. In the first row
$$
                \mathbb E|V_h|^2\le 9\cdot3^{v_3(h)}/s .
$$
Indeed, the cross term for $a,b$ vanishes unless $Q\mid 9h(a-b)$.
In the second row the bound is $9\cdot3^{v_3(h)}/s+O(k^{-1/12})$,
by exactly [the pair estimate (2)](20261227-repeated-residues.md#why-the-labels-reach-a-prescribed-target)
for the stated law. No unit restriction on elements of $S$ enters that estimate.

Condition on success in (1), choose one such $c(u)$, then sample
$a$ uniformly in $S$. The Fourier mean at $h$ of $(c(u)+ua)/Q$ is
bounded by Cauchy by
$$
             (\mathbb E|V_h|^2/\eta)^{1/2}
                   \ll 3^{v_3(h)/2}/\sqrt E .
$$
The expectation on the left is unconditional. This allows the
translates and the successful directions to be arbitrarily correlated.
Use a triangular function of height one supported on the middle half
of the prescribed cylinder. Its integral is $d/4$ and the nonconstant
coefficients are $O(\min(d,1/(dh^2)))$. This majorant sums to
$O(3^{-b})$ on positive multiples of $3^b$. Hence the test has mean
$\gg d$ under the stated width condition. Some successful direction
has $\gg sd$ distinct labels in the middle half. Their actual phases
remain strictly inside the cylinder since $E\le Q$, and at most
three labels can use any single start.

For consecutive $S$ use the following direct argument. For $s\ge2$ apply the pigeonhole principle to
$0,u/Q,\ldots,su/Q$ on the circle to get
$|u/Q-a/b|\le 1/(bs)$ with $1\le b\le s$, reducing to lowest terms.
If $b\le\alpha s\eta$ for a small absolute $\alpha$, then
$\|bu/Q\|\le1/s$. For each such $b<Q$ the fraction of directions
obeying this is $O(1/s)$ uniformly. Indeed $bu/Q$ is uniform on the
translate of a grid of size $T=Q/\gcd(Q,9b)$, and the distance
to zero of every point is at least $1/(9T)$ since $u$ is a unit.
Thus either the arc is empty or $1/T\le9/s$.
A union bound excludes less than $\eta$ of the directions. For some
successful $u$ we have $b>\alpha E$. The first $b$ multiples of $u/Q$
are within $1/s$ of a permutation of the $b$-grid. This holds up to
translation for every full block of $b$ consecutive multiples. Such
blocks account for at least half the $s$ points. For $d\ge C/E$ each
block has $\gg bd$ points in the middle half of every cylinder, as
claimed.

## Comparisons and sharpness

Given $s$ previous labels at radius one, use $Q=q$ and the corresponding
set $S=\{a_i\}$ of the repeated-residue note. For every $j<J$ the
actual phases at $n_i+j$ are within $10^J/(M_t q)=o(1/q)$ of
$10^j(b/(M_t q)+a_i/q)$. Round the common translation to the
nearest grid point. Each resulting integer label differs from the
recorded label by at most $1/2+3/4+o(1)<2$ grid units. Thus (1)
holds at every sampled $j$, giving the first implication.

Here is a useful elementary observation. Suppose two phases are each
within $O(10^{-W})$ of a decimal $a10^{-l}$ with $0\le a<10^t$ and
$l\ge0$, separately for the two phases. If $t=o(W)$ and $B>1$ is a
power of three with $\log B=o(W)$, their difference cannot be within
$O(10^{-W})$ of a nonzero reduced fraction of denominator $B$ modulo
one. Indeed the larger of the two decimals must be at least $1/(3B)$,
so its exponent $l$ is at most $t+\log_{10}(3B)$. Its signed distance
modulo one from the fraction has magnitude at least $1/(B10^l)$.
Consequently the smaller decimal has exponent at most
$t+l+\log_{10}(2B)$. Now the denominator gap for the difference
contradicts the assumed precision.

For strictness of the first arrow, at each large $k$ list all $D$-digit
words for $Q=q$ inside $[5N/4,7N/4)$, separated by $10k$ zeros,
putting zeros elsewhere. There is ample space. The rounded labels
fill the grid, so the first row has score $q$. But any two old
labels in the same class force a difference within $O(10^{-H/3})$
of a nonzero fraction of denominator dividing $q$. Apply the
observation with $W=\lfloor H/3\rfloor$, $t=D$. In the first $W$
places of any sampled phase only one inserted word can contribute.
Thus even $R_k^{(1)}\le1$ eventually.

For strictness of the second arrow, instead list all words of length
$t=\lfloor\sqrt{\log_{10}k}\rfloor$ with the same spacing. This
still gives an irrational disjunctive decimal. For every permitted $Q$
we have $|A^+|\ll 1+D10^t=k^{o(1)}$, by looking at the end of one
word or a string of zeros before one word. If (1) succeeds with
$s\ge2$, take any two distinct elements of $S$. Their difference
divided by $Q$ has a reduced denominator $B>1$ unchanged under $u$.
With $W=D$ the observation gives uniformly $B\ge k^{1/10}$ eventually, since the argument
only needs $2t+3\log_{10}B+O(1)<D$. Indeed the exponents above
are bounded by $2t+2\log_{10}B+O(1)$ before the final gap.
Each of at most $|A^+|^2$ observed differences fixes $u\bmod B$.
In the first row its mass is at most $9/B$. In the second row the
period of ten modulo $B$ is $B/9$, and conditioning on $w,r$
bounds this mass by $1/L+9/B$. Since also $s\le|A^+|$, all such
scores tend uniformly to zero.

No bounded score threshold suffices. For fixed $B=3^b$ place prefixes
of all $1/7+i/B\pmod1$, $0\le i<B$, at each large scale, using
$D+3$ digits at $Q=q$ and separating the prefixes with 5 or 6.
These periodic decimals have bounded zero runs, so some fixed
all-zero word is absent and an irrational completion exists.
The labels, after one-unit enlargement, contain the translate of the
subgroup of size $B$ obtained by rounding the common shift. Every
unit preserves that subgroup, giving score $B$.

## What is supplied arithmetically

**Label** — `proof sketch`. At one of every three consecutive large
levels, $\pi$ has a set $S$ of size $\gg(\log k)^{1/8}$ passing (1)
for **all** the first $\gg\log\log k$ directions $1,10,10^2,\ldots$
at one $Q=k^{2+o(1)}$. Under the cited one-term estimate this holds
at every sufficiently large level.

Indeed, in [the primitive-class result](20261227-primitive-class.md)
use the largest power of three at most $k^2$ as starting denominator,
$B_0=\lfloor\sqrt{\log_3 k}\rfloor$ and $J_0=\lfloor B_0^{1/6}\rfloor$.
The resulting ternary denominator $Q$ is permitted. Retain the most
populated of the three dyadic intervals, losing a factor at most three.
In the notation of that result write the numerators as $b+ma_i$ with
$a_i$ distinct modulo $Q$. At shifts $j$ with $10^j\le J_0/4$, the
phases differ from $10^j(b/(mQ)+a_i/Q)$ by at most $1/(4Q)$.
Rounding the common shift to the grid gives a total error at most
$1/4+1/2+3/4<2$ grid units. Thus use $S=\{a_i\}$.
These directions are distinct but their fraction among all $Q/9$
directions is far below the required scale. Obtaining sufficiently
many translated copies, even allowing unrelated starts at each
direction, remains open.

For comparison, take $Q=q$ and let $P$ be any power of three tending
to infinity with $P\le\log_{10} k$. For some
$$
                     1\le m\ll (q/P)10^{P/9}
$$
the first row has score at least $P/9$ on $m\pi$ under the one-term
estimate in [initial multipliers](20261227-initial-multipliers.md).
Indeed use the first-row argument of that proof with its denominator set
to our $P$, its auxiliary factor fixed at three, and radius $P10^{-P/9}/(4q)$, whose reciprocal is polynomial in $N$.
At the supplied start the next $P/9$ shifts shadow the entire orbit
of a unit fraction of denominator $P$ within $1/(4q)$. This is a
translated subgroup of size $P/9$ on the $q$-grid. Rounding places
it inside $A^+$, and all directions preserve its shape. Taking
$P\asymp\sqrt{\log k}$ costs $k^{1+o(1)}$ multipliers.

Again the [classical wider-window bound](20261227-ternary-order.md)
suffices at one of every three consecutive levels. Apply the same
argument on $[N,8N)$ using the largest power of three at most $2(k+2)$
in the radius formula. A run of bad points would give
$\|s\pi\|<10^{1-7N}$ for $s=10^{N+o(N)}$, ruled out by the cited
irrationality measure. Round at the actual dyadic level containing
the good start. This result leaves the multiplier free.

## Experiment

**Label** — `experiment`. Run `python workflows/experiments/pi_rounded_directions.py workflows/experiments/data/pi_digits_4700000.txt`.
At $k=21$, use only the first $\lceil Q/4\rceil$ starts and no
one-unit enlargement. For consecutive $S$ maximize $s\eta$ over
lengths by intersecting the recorded labels with successive translates.
The control uses aligned 11 or 12 blocks selected by binary digit-sum
parity.

| $Q$ | Distinct labels of π | Winning $s$ | Successful directions | Lower bound on score, rounded |
|---:|---:|---:|---:|---:|
|243|51|3|21 of 27|2.33|
|729|153|3|80 of 81|2.96|
|2187|489|4|242 of 243|3.98|
|6561|1435|5|684 of 729|4.69|
|19683|4320|5|2186 of 2187|5.00|
|59049|13009|6|6527 of 6561|5.97|
|177147|39095|7|19089 of 19683|6.79|

The restricted control score was exactly one throughout. The finite
test observes a sparse set of rounded labels. The shorter depth comparison is asymptotic.
