# One primitive near-integer produces every short decimal word

**Label** — `proof sketch` for the implication. Write
$$
 N=2^k,\qquad a=\lceil(3/2)\log_3 k\rceil,\qquad q=3^a .
$$
Call $x$ successful at $k$ when
$$
   |q10^n x-p| < k/N,\qquad 3\nmid p,\qquad N\le n<2N           \tag{1}
$$
for some integers $n,p$. Either sign is allowed.

**Label** — `conjecture`. The real number $\pi$ is successful for every
$k\ge4$. Infinitely many such $k$ suffice for V1. This is a question
about approximation of $\pi$ by rationals with
denominators supported at $2,3,5$. The upper bound on the error is the
missing input. Lower bounds from a Subspace Theorem alone do not give
it. The condition $3\nmid p$ retains the full ternary denominator.

The substantive restriction is on the **time** $n$. Density
alone allows a search with no deadline. The finite sweep below
was used to calibrate these tests, so it is not an independent
prediction.

**Claim.** For every $0<\eta<1/4$ at every sufficiently large successful
$k$, each word of length $\lfloor(1/4-\eta)\log_{10} k\rfloor$
occurs in $x$ at starts $n+j$ with $0\le j<\lfloor k/5\rfloor$.
In fact each has $\gg k10^{-\ell}$ occurrences there for its length
$\ell$. No special numerator, orientation or digit selector is needed.
The word conclusion is on the original decimal orbit, with the
factor $q$ removed. Following the entire multiplicative period would
cost $3^{a-2}\asymp k^{3/2}$ shifts, too many for the accuracy in (1).

## A second test using a full period

Replace $q$ in (1) by $q_0=3^{\lfloor\log_3(2k)\rfloor}$.
This is a different timed conjecture, again for every $k\ge4$.
Its implication is especially short. For $q_0\ge9$ the powers of
ten run through the whole subgroup of residues congruent to
one modulo nine in $q_0/9$ steps, by the valuation calculation
below. Thus $p10^j/q_0$ modulo one gives a translated mesh of
spacing $9/q_0$ for $0\le j<q_0/9$. Over that time the perturbation
on passing to $10^{n+j}x$ is at most
$$
          10^{2k/9} k/(2^k q_0)=o(1/q_0).
$$
Hence every cylinder of width at least $18/q_0$ is hit strictly,
including the endpoint words. This gives length $\log_{10}k-O(1)$.
More generally any sequence of solutions with $q_0$ a power of
three tending to infinity and $q_0\le 2k$ suffices. One may
cancel common factors of three first if the reduced denominator
still grows. The two versions of the timed test need not hold
at the same positions.

## Removing the factor

Write $e(t)=\exp(2\pi i t)$, $J=\lfloor k/5\rfloor$,
$u=\lceil a/3\rceil$, $s=a-2u$, and $R=3^{u-2}$. Both $3^s$ and $R$
are comparable to $\sqrt{k}$ as $k\to\infty$. Cubing $1+3^v b$
for $3\nmid b$, $v\ge2$ increases the valuation of its difference from
one by exactly one. Starting at $10=1+9$ this gives
$10^R=1+3^u c$ with $3\nmid c$.

Split $0\le j<J$ by $j=r+Rt$, $0\le r<R$. For integer $h\ge1$
the phase $hp10^j/q$ modulo one is the quadratic polynomial
$$
       \frac{hp10^r}{3^a}\left(1+3^u ct+3^{2u}c^2\binom t2\right),
$$
since $3u\ge a$. Twice its quadratic coefficient has reduced
denominator $D=3^{\max(0,s-v_3(h))}$. Each sum $S$ over $t$ has
length $P\asymp\sqrt k$. Expanding its square by differences $v$
and summing the inner geometric series gives, with $(b,D)=1$,
$$
 |S|^2\le P+2\sum_{1\le v<P}\min(P,1/(2\|bv/D\|))
       \ll (P/D+1)(P+D\log(2D)).
$$
At a zero denominator use $P$. The bound groups differences by
periods of length $D$ and sums the reciprocal distances. Hence
$$
 \left|J^{-1}\sum_{j<J}e(hp10^j/q)\right|
       \ll k^{-1/4}\sqrt{\log k}\,3^{v_3(h)/2}.              \tag{2}
$$

For a target interval of width $d=10^{-\ell}$ take a triangular
function of height one, supported on its middle half. Its integral
is $d/4$ and the nonconstant Fourier coefficients are bounded by
$C\min(d,1/(dh^2))$ by convolution of two interval indicators.
Their absolute values weighted by $3^{v_3(h)/2}$ sum to $O(1)$:
for multiples of $3^b$ the sum of the unweighted majorant is
$O(3^{-b})$ by integral comparison. Thus (2) gives average at least
$d/4-O(k^{-1/4}\sqrt{\log k})\gg d$. By (1) the original orbit at
these shifts differs on the circle by at most $10^J k/(Nq)=o(d)$,
so every point counted in the middle half still hits. This proves
the claim, including for the endpoint words.

## Even shorter shadows

For any **fixed** $\epsilon>0$ the qualitative word conclusion follows
under the weaker premise that for unbounded $a$, at some unrestricted
$n\ge0$ and some $p$ prime to three,
$$
                  |3^a10^n x-p| < 10^{-3^{\epsilon a}}.       \tag{3a}
$$
In particular for $0<\epsilon<2/3$ this follows from infinitely many
successes in (1). Here is an elementary version of the higher-degree
argument, independent of the quantitative estimate (2). Equivalently as a necessary condition, if any one word is eventually missing, then for every $\epsilon>0$ the reverse weak inequality in (3a) holds uniformly for all $n\ge0$, all $3\nmid p$ and all sufficiently large $a$.

Choose a fixed $d\ge2$ with $3/(d+1)<\epsilon$, put
$u=\lceil a/(d+1)\rceil$, $s=a-du$, $R=3^{u-2}$ and $P=3^{2s}$.
Now use $RP=o(3^{\epsilon a})$ consecutive shifts. Splitting as before
gives polynomials in $t$ of degree $d$ on $0\le t<P$, since
$(d+1)u\ge a$. For fixed $h\ne0$, $d!$ times the leading coefficient
is $hp10^rc^d/3^s$, with denominator $D=3^{s-v_3(h)}$ for large $a$.

For a polynomial $f$ so obtained let $S=\sum_{t<P}e(f(t))$.
Expanding a square in differences and applying Cauchy between
expansions gives
$$
 |S/P|^{2^{d-1}}\ll_d P^{1-d}
 \sum_{|v_1|,\ldots,|v_{d-1}|<P}
      P^{-1}\left|\sum_{t\in I_v} e(\Delta_{v_1}\cdots
           \Delta_{v_{d-1}} f(t))\right|,
$$
where $I_v$ is the interval keeping all shifted terms in range.
Indeed each squaring replaces a normalized interval sum in the
average by the average of absolute normalized difference sums, up to
a factor of two. The last phase is linear with nonintegral slope
unless $D\mid\prod v_j$. In the former case the normalized sum is
$O(D/P)$, and in the latter at least one $v_j$ is a multiple of
$3^{\lceil(s-v_3(h))/(d-1)\rceil}$. The exceptional fraction tends to
zero. Thus every fixed nonzero Fourier average tends to zero uniformly
in $p$. Using the same triangle on each fixed target and truncating its
absolutely convergent Fourier series proves the result by (3a).

### Classical bounds and the role of the deadline

Without a restriction on $n$, (3a) is equivalent to V1. Conversely
to the implication above, a dense orbit can approach $1/3^a$ to
any prescribed accuracy for every $a$.

The exponential-sum method has classical precedents. In particular
[Korobov's estimate as stated in Vandehey, Theorem 2.4](https://arxiv.org/pdf/1606.07911#page=5)
also gives the qualitative implication for shadows of length
$J=\lceil\exp(a^{2/3}\log a)\rceil$, using
$|3^a10^n x-p|<10^{-2J}$. Indeed for fixed $h\ne0$ cancel its
power of three first. The resulting modulus is $3^{a-v_3(h)}$.
The ratio of its logarithm to $\log(J-1)$ tends to infinity and
is $o(a)$, so it lies in the stated range for large $a$. The
normalized sum is $O(\exp(-c(\log a)^3))$ for some $c>0$.
Apply the fixed-target argument above. This comparison does not
supply any return of π.

Even a normal decimal need not pass the timed tests infinitely often.
In any normal decimal, at every sufficiently large scale replace
$L=\lceil\log_{10}(4q)\rceil$ digits by zeros at starts $N+tJ$
through $2N+J$, where $J=\lfloor k/5\rfloor$ and $t\ge0$ is integral.
These edits have density zero, since there are $O(N\log k/k)$
edited digits per dyadic scale. They preserve normality because
each edit changes at most the word length many starts for any
fixed word. From any proposed witness reach an edited start in
$j<J$ shifts. Its distance to zero is at most $1/(4q)$ while
the corresponding primitive rational after shifting has distance
at least $1/q$ for either denominator. Their distance would be
$o(1/q)$ by (1), a contradiction.

## What the arithmetic already gives for actual π

**Label** — `proof sketch`, using the short linear form estimate in
[the multiplier sampling note](20261227-multiplier-sampling.md#joint-sampling-at-boundedly-many-shifts),
conditional on the cited Darling preprint. At every sufficiently
large $k$ there is **one** $N\le n<2N$ such that every interval of
$M=\lceil 24N/k\rceil$ consecutive integer multipliers $m$ contains
a solution of (1) for $x=m\pi$ at this same $n$.

Indeed set $z_i=\{(q/3)10^i\pi\}$, $Q=\lfloor M/12\rfloor$.
At some $n$ in the range we have
$\|r z_n\|\ge1/M$ for every $1\le r\le Q$. Otherwise at each
$i$ choose $p_i/r_i$ with $r_i\le Q$ and
$\|z_i-p_i/r_i\|<1/(M r_i)$. Consecutive approximants satisfy
$$
 \|10p_i/r_i-p_{i+1}/r_{i+1}\|
 < (10r_{i+1}+r_i)/(Mr_i r_{i+1})<1/(r_i r_{i+1}),
$$
so they coincide modulo one after multiplication by ten. The signed
errors multiply by ten, giving
$\|r_N z_N\|<10^{1-N}/M$. This contradicts (3) in the linked note
with one term, $C=1,\rho=1$, since $r_N q/3$ is polynomial in $N$.

The smallest gap among the first $M+1$ multiples of $z_n$ gives a
reduced approximation $b/v$ with $v\le M$ and
$\|z_n-b/v\|\le1/(v(M+1))$, so $v>Q$. The first $v$ multipliers
in any interval of length $M$ give, after translation, a complete
mesh of spacing $1/v$ perturbed by less than $1/M$ per point.
Its largest circular gap is at most $1/v+2/M<14/M<2k/(3N)$.
Taking the interval of radius $k/(3N)$ about $1/3$ supplies (1)
with $p\equiv1\pmod3$. This argument leaves open the specific
multiplier $m=1$.

## Scale and separator checks

**Label** — `proof sketch`. A uniform random starting point has mean
$4k/3$ witnesses for $k\ge4$. In fact almost surely all sufficiently
large $k$ pass. For fixed $k$ the initial point $z=\{qx/3\}$ is
uniform, and the condition at $n$ on $\{10^nz\}$ is a union of
two intervals about $1/3,2/3$ of radius $k/(3N)$. Shrink these
inward to decimal grid endpoints of depth $k$ to get two intervals
of total measure $p\asymp k/N$. In a block of $B=\lfloor N/k\rfloor$
starts their expected count is $Bp\asymp1$. The joint probability
at distance $h$ is at most $p^2+4p10^{-h}$, by partition into
length-$10^{-h}$ cells with at most four boundary cells. Thus the
second moment is bounded and Cauchy gives a positive absolute
probability of a hit. Pack $\gg k$ such blocks with $k$-place gaps.
They use disjoint uniform digits of $z$, so failure costs
$\exp(-\Omega(k))$. Summing over $k$ proves the assertion.

On the other hand **every** eventual word avoider fails (1) for
all sufficiently large $k$, by the claim. In particular use the
aligned blocks $11,12$ selected by the parity of the binary digit sum
of $i=0,1,\ldots$. They never contain 7. A mere near-integer with an
unrestricted numerator would even hold for $x=0$.

**Label** — `experiment`. Run
`python workflows/experiments/pi_primitive_return.py`
with the accompanying script. For $k=4,\ldots,21$ the counts on the
tracked digits are
$$
 3,3,9,12,19,11,12,14,6,19,22,18,27,29,24,33,21,31 .
$$
The control gives 16 at $k=4$ and zero thereafter in this range.
At $k=21$, $q=243$, $n=3847282$ gives error below
$14976764\cdot10^{-15}$. The script encloses each tested phase
from fifteen decimal digits, checks coprimality with three, and
requires the lower and upper counts to agree. Finite tests leave
the conjecture open.



The same [integer sweep](../../../../workflows/experiments/pi_primitive_return.py)
with the full-period denominator $q_0$ gives, in the same order,
$$
 8,7,5,13,5,10,9,16,20,14,15,16,24,33,28,31,24,26.
$$
The control passes exactly $5\le k\le13$ in this sweep, when
$q_0=9$. It has no success at $k=4$ or at $14\le k\le21$.
At denominator nine the rational mesh has just one point.
