# Short initial multiplier ranges for primitive returns

**Label** — `proof sketch`, using the one-term estimate (3) in
[multiplier sampling](20261227-multiplier-sampling.md#joint-sampling-at-boundedly-many-shifts)
conditional on the cited Darling preprint. Keep $N=2^k$, $\epsilon=k/N$
and either growing power of three $q$ of the
[primitive return note](20261227-primitive-return.md). We restrict to an
initial interval of positive multipliers. Both signs of the error and
both unit residues of the numerator are permitted.

For every sufficiently large $k$ one can take $N\le n<2N$ with
$$
      |m q'10^n\pi-p|<\epsilon,\qquad 3\nmid p,
      \qquad 1\le m\le\lceil C/\epsilon\rceil,
$$
with any of these choices of permitted denominators and constant.

| Permitted $q'$ | $C$ |
|---|---:|
| $q$ | $10/3$ |
| $q,q/3$ | $10/9$ |
| $q,q/3,q/9$ | $1$ |

The existence is separate for each row. The same proof works in
every subinterval of $[N,2N)$ of length $\eta N$ for any fixed
$\eta>0$. Each of the finitely many denominator choices has the
word consequence of the corresponding primitive-return argument
for **$m\pi$**. Nothing here gives $m=1$ or the [short decimal period](20261227-short-period.md) sufficient to remove $m$. The first two constants
are optimal for the corresponding arbitrary-irrational common-start
lemma below, even if the successful start is allowed to be arbitrarily
late.

## All the small returns would have the wrong numerator

Take $P=3,9,27$ in the three cases, $C=\max(1,10/P)$,
$M=\lceil C/\epsilon\rceil$, and $y=(q/P)10^n\pi$.
Call a point $y$ good if
$$
      |m P y-p|<\epsilon,\qquad P\nmid p,\qquad 1\le m\le M .
$$
Cancel the common factors of three in $P,p$ to obtain the stated
primitive return.

At a bad point, the smallest gap among the first $M+1$ multiples of
$P y$ supplies an approximation with error at most $1/(M+1)<\epsilon$.
Its numerator must be divisible by $P$. Dividing by $P$ and reducing
the rational gives
$$
       (r,s)=1,\quad 1\le s\le M,\qquad
       \delta=|s y-r|<1/(P M).                          \tag{1}
$$
In fact $(s,P)=1$. If $3\mid s$, use $m=s/3$ and $p=Pr/3$, a
successful nonmultiple of $P$. For $P=27$ we already have what we need.

For $P=3,9$, reflect $y,r$ if necessary to have $s y=r+\delta$.
Choose an integer $b$ with $bs\equiv1\pmod P$. Take the largest $m\le M$
satisfying
$$
       mr\equiv(bs-1)/P\pmod s ,
$$
so $M-s<m\le M$. For some $p\equiv b\pmod P$,
$$
       mP y-p=(mP\delta-1)/s .
$$
The numerator on the right is negative by (1). Failure therefore
requires $s\epsilon<1$ and
$$
      \delta\le\frac{1-s\epsilon}{P(M-s)}
      \le \frac{1-\gamma t}{PM},
      \qquad t=s\epsilon,\quad \gamma=1-1/C\ge1/10.     \tag{2}
$$
Indeed $M\epsilon\ge C$ and $(1-t)/(1-t/C)\le1-\gamma t$.
The bounds on $s,\delta$ are independent of reflection.

For two consecutive bad points $y,10y$, write primes on the second
set of approximants, in the original orientation. Then
$$
         |10rs'-r's|\le 10s'\delta+s\delta' < 1.
$$
For $P=27$ this follows from $11/27<1$. Otherwise by (2) the right
side before the strict inequality is at most
$$
        \frac{10t'+t-11\gamma tt'}{PM\epsilon}<1 .
$$
Indeed the bilinear numerator is at most ten at the four corners of
the unit square and is strictly smaller in its interior. Also
$PM\epsilon\ge10$. Hence the integer vanishes. The signed errors
$y-r/s$ multiply by ten along a run of bad points.

Consequently any run of $S$ bad starts from $i$ forces
$$
       \|s_i(q/P)10^i\pi\| <10^{1-S}/P
$$
by (1) at its end and $s_i\le M$. The multiplier preceding $10^i$
is polynomial in $N$. With $S\ge\eta N$ the cited estimate, using
a sufficiently small positive $\rho$ and $i\le2N$, contradicts
this bound. More generally, for any fixed irrational $y_0$, every
sufficiently small fixed $\epsilon>0$ admits arbitrarily late good
points $10^n y_0$. An infinite bad run would force a rational initial
point.

## A single denominator at the Dirichlet bound

For an alternative timed test replace $q$ by
$Q=11^{\lfloor\log_{11}k\rfloor}$. We get
$$
      |m Q10^n\pi-p|<k/N,\qquad 11\nmid p,\qquad
      1\le m\le\lceil N/k\rceil,\quad N\le n<2N
$$
for every sufficiently large $k$, **with this one denominator**.
In fact the consecutive-start proof works for every prime $P\ge11$
with $C=1$, $y=(Q/P)10^n\pi$ and $Q$ a multiple of $P$ of
polynomial size in $N$. For any fixed choice of $Q/P$ at each
scale one start works simultaneously for **every** prime $P\ge11$.
Indeed a start failing for any such $P$ supplies (1) with
$\delta<1/(11M)$. Even allowing the failing prime to change at
each step, the consecutive-start determinant is strictly less
than one and the same contradiction follows. Here only $Q/P$
needs the polynomial size bound. The witnesses $m,p$ may vary with
the prime.

At the power of eleven the starting phase of the selected multiple
shadows $p/Q$. Even powers of ten run over all units congruent to
one modulo eleven, since $100=1+9\cdot11$ and raising to the
eleventh power increases the valuation of the difference from one
by exactly one. Thus $p10^{2j}/Q$ for $0\le j<Q/11$ forms a
translated mesh of spacing $11/Q$. The corresponding phases of
$m\pi$ at starts $n+2j$ are within
$10^{2k/11}k/(2^k Q)=o(1/Q)$. All words through length
$\lfloor\log_{10}(Q/22)\rfloor$ occur at these **even offsets**,
including leading-zero words. The missing primitive hit for $m=1$
at infinitely many $k$ would again imply V1.

## Why the first two constants appear

For the sharpness assertion with $P=3,9$, put $y_0=\sum_{j\ge1}10^{-j^2}$.
The tails of $y_0$ eventually
lie arbitrarily close to some $10^{-d}$, $d\ge1$, with the error
positive. To avoid endpoint equality issues choose
$\epsilon=(1-\tau)10^{-t}$ with $0<\tau<1$. For any $C'<10/P$
choose $\tau$ so small that $PC'<10(1-\tau)$. For $t$ sufficiently
large and $m\le\lceil C'/\epsilon\rceil$:

* If $d\le t$, then $|mP10^{-d}-p|\ge10^{-d}$ whenever $P\nmid p$,
  since $10$ is a unit modulo $P$.
* If $d>t$, then $mP10^{-d}\le PC'/(10(1-\tau))+O(10^{-t})$,
  bounded away from one. The integer $p=0$ is disallowed.

Both inequalities leave a positive margin for each fixed $t$.
Thus every sufficiently late start fails for that smaller constant.
For the two options use the same input and the same tolerance at
$P=9$ and $P=3$. The choice $9C'<10(1-\tau)$ works for both.
This sharpness concerns the general irrational statement, without
the arithmetic restriction on $\pi$.
