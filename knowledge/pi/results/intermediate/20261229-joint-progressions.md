# One Salikhov multiplier for every progression step

**Label** — proof sketch. Use decimal logarithms. Fix $0<\epsilon<1$,
positive integers $t,K$ and a nonnegative integer $A$. For every
sufficiently large $N$ there are explicit positive integers
$W_1,\ldots,W_t<10^{10.09N}$ with the following simultaneous property.

For each coordinate choose an arithmetic progression
$i_j(u)=s_j+d_j u$, $0\le u<H$, in $[1,0.79N]$ with
$H\ge N^\epsilon$. The steps are **arbitrary nonzero integers** and
need not agree. Choose arbitrary real polynomials $P_j$ of degree
at most $A$. Then the vectors
$$
       \left(\{10^{i_j(u)}W_j\pi+P_j(u)\}\right)_{j=1}^t         \tag{1}
$$
have box discrepancy $O(N^{-\delta})$ for some $\delta>0$ depending
only on the fixed parameters. In particular with $P_j=0$ every
tuple of decimal words of total length at most $(\delta/2)\log N$
occurs at the shifted starts (after $i_j(u)$ digits) with frequency $(1+o(1))10^{-\text{total length}}$.

One can replace each $W_j$ independently by $U_j W_j$, for any
nonzero integer $|U_j|\le10^{0.01N}$ which is a product of an
integer of absolute value at most $N^K$ and at most $K$ factors
$10^a-1$ with positive integer exponents. Thus **every** lag in
range can be tested, even on both sides of the digit convolution.
The same multipliers work for all the choices above.
The [single seven-power construction](20261229-seven-progressions.md#why-the-step-matters)
has a short-progression obstruction when the step and extra multiplier
are chosen together. Here several different primes remove it.

## The integers and a stronger cancellation estimate

Choose $r>\max(100(K+A+2),10^5 t/\epsilon)$ a fixed integer.
Use $t$ disjoint groups $\mathcal P_j$ of $r$ distinct fixed primes
$p\ge131$, excluding 1409 and 677387. For each prime choose
$N\le n_p<2N$ with $p\nmid R_{n_p}$ by the
[dyadic gcd](20261229-dyadic-gcd.md#odd-prime-seeds).
This only needs fixed data at each prime. With $q$ its largest
power at most $N$, one can use $n_p=qv$ with $v<2p$ a seed from
that proof, by [odd-prime transport](20261228-salikhov-gcd.md#transport-at-odd-primes).
Use the [denominator coefficient](20261228-denominator-sieve.md#the-coefficient-and-the-lists)
to put
$$
 k_p=\lfloor\log_p(4n_p)\rfloor,\quad
 B_p=4^{n_p}g_{n_p}/p^{k_p}=D_{n_p}u_{n_p}/p^{k_p},\qquad
 W_j=\sum_{p\in\mathcal P_j} B_p .
$$
These are integers, with the asserted size since
$\log(4^n g_n)=(5.04384\ldots)n+o(n)$.

Write $j(p)$ for the group of $p$. In fact the exponential average
over $u$ with phase
$$
              P(u)+\sum_p T_p 10^{i_{j(p)}(u)} B_p\pi            \tag{2}
$$
is $O(N^{-\delta_0})$ for some fixed $\delta_0>0$ for arbitrary
integers $|T_p|\le10^{0.012N}$ and real $P$ of degree at most $A$,
provided at least $r/2$ primes in **one** group satisfy
$p^{v_p(T_p)}\le N^{1/4}$. Other coefficients may vanish.
Here the exponential is $\exp(2\pi i\,\cdot)$.
The actual [approximation](20261228-grid-rigidity.md#why-approximate-hits-obey-an-exact-recurrence)
permits replacing $B_p\pi$ by $4^{n_p}R_{n_p}/p^{k_p}$ in (2)
at exponentially small cost, since $1.42-\log4>0.802$.

For (1) apply (2) to frequencies $|\ell_j|\le N^{1/100}$,
not all zero, with $T_p=\ell_{j(p)}U_{j(p)}$. In a group with
$\ell_j\ne0$, one has
$$
       \prod_{p\in\mathcal P_j}p^{v_p(\ell_jU_j)}
                         \ll N^{2K+1/100}.
$$
Indeed $v_p(10^a-1)\le v_p(10^{p-1}-1)+v_p(a)$, and each
$a\le N$. This proves the required condition by the choice of $r$.
The box discrepancy assertion follows by the Erdős–Turán–Koksma
inequality, losing at most a fixed power of $\log N$ in the sum.

## Isolating one highest degree

Put $L_p=\log_p N$ and $w_p=k_p-v_p(T_p)$. Drop terms with
$w_p\le0$, including zero coefficients. Put $S=\operatorname{lcm}_p(p-1)$
over the original primes. For the remaining terms let
$$
 l_p=v_p(10^{d_{j(p)}S}-1)=v_p(d_{j(p)})+O(1).
$$
For negative steps use the unit inverse. The equality follows by
binomial expansion and successive powering. All constants may depend
on the fixed primes.

Set $\lambda=\epsilon/(200t)$, $\kappa=\epsilon/(100tr)$.
Among primes with $w_p\ge\lambda L_p$ minimize $l_p/w_p$,
attaining $a$ at $p_*$. Then $a\le6/r$ eventually. Indeed, among
the $r/2$ eligible primes of one group, all have $w_p\ge L_p/2$
and some has $v_p(d_j)\le2L_p/r$ by $|d_j|\le N$.
Take
$$
 D=\lfloor1/\max(a,\kappa)\rfloor-1 .
$$
Thus $r/8\le D\le1/\kappa$, $1/(D+1/2)>a$ with a gap bounded
below in terms of the fixed parameters, and $1/D-a\le2\kappa$.
For the last bound, writing $x=\max(a,\kappa)$ gives
$1/D\le x/(1-2x)\le x+4x^2$ and $4(6/r)^2\le\kappa$.

Use the exponents
$$
 h_{p_*}=\lfloor w_{p_*}/(D+1/2)\rfloor,\qquad
 h_p=\max(l_p,\lceil w_p/D\rceil)\quad(p\ne p_*).
$$
They are at least $l_p$ eventually. Split the progression index $u$
into classes modulo $M=S\prod_p p^{h_p-l_p}$ over remaining terms.
This costs $M\le N^{\epsilon/4}$. Indeed the increments divided by
$L_p$ are at most $2\kappa+o(1)$ for $w_p\ge\lambda L_p$ since
$w_p\le L_p+O(1)$, and at most $8\lambda/r+o(1)$ otherwise.
Their sum is at most $2tr\kappa+8t\lambda+o(1)$.

Within a class $u=u_0+Mv$ the phase is polynomial modulo one.
At each prime expand
$$
      (10^{d_{j(p)}M})^v
           \equiv\sum_{b\ge0}\binom vb p^{b h_p}z_p^b
                                             \pmod{p^{w_p}},
$$
where $z_p$ is a unit, since the base has distance from one of
valuation exactly $h_p$. All terms except at $p_*$ have degree
at most $D-1$. At $p_*$ the degree is $D$ and the coefficient
of $\binom vD$ is a unit divided by
$$
      Q=p_*^{\,w_{p_*}-Dh_{p_*}},\qquad
      N^{\lambda\kappa/4}\le Q\le N^{8/r}.
$$
Indeed the exponent equals $w_{p_*}/(2D+1)+O(D)$. This is the
only highest-degree term even with the arbitrary polynomial $P$.

For clarity, the class length $Y\gg N^{3\epsilon/4}$ greatly
exceeds $Q$. After $D-1$ differences of the polynomial its linear
coefficient is a unit times the product of the steps divided by
$Q$. Expanding squares by differences and iterating Cauchy–Schwarz
bounds the $2^{D-1}$ power of the normalized sum by a constant times
$$
                    Q^{-1/(D-1)}+1/Y+Q/Y .
$$
Indeed among $D-1$ steps of absolute value below $Y$, divisibility
of their product by $Q$ requires one to be divisible by the prime
power $p_*^{\lceil\log_{p_*}(Q)/(D-1)\rceil}$. Otherwise the
final geometric sum on the intersection of translated intervals
costs $O(Q)$. All allowed $D$ lie in a fixed finite set. Averaging
over classes proves (2).

## An actual digit restriction with signed cancellation

Let $d_i$ now be the fractional digits of $\pi$, indexed from one.
Take $V=\sum_p T_p B_p$ with $|T_p|\le10^{0.01N}$ and
$p^{v_p(T_p)}\le N^{1/8}$ on at least $r/2$ primes in one group.
In particular one may take **any one** $W_j$ plus arbitrary integer
combinations of the other groups' individual $B_p$ within the
height bound. For any signed presentation
$$
       V=\sum_{0\le j\le10.11N} c_j10^j,\qquad
       c_j\in\mathbb Z,\quad \sum |c_j|\le N^2,
$$
put $z_i=\sum_j c_j(d_{i+j+1}-d_{i+j})$. On every progression
$I$ as in (1) and for **any real polynomial** $F$ of degree $\le A$,
$$
   \sum_{i\in I}\sum_{1\le b\le0.1N}10^{-b}
                  |z_{i+b}-F(i+b)|\ \ge\ (1/4-o(1))|I| .       \tag{3}
$$
In fact $9\cdot10^i V\pi$ modulo one equals the weighted sum
of $z_{i+b}$ up to exponentially small error by subtracting two
adjacent tails. Subtract the corresponding truncated sum for $F$,
a real polynomial in the progression index. The resulting phases
are equidistributed by (2) applied through frequency $N^{1/100}$.
The mean distance to the nearest integer is $1/4+o(1)$.
This retains cancellation of the signed summands before the
absolute value.

Taking $F=0$ and the interval $[1,0.78N]$ gives
$$
       \#\{1\le i<11N:d_i\ne d_{i+1}\}\sum_j|c_j|\gg N
$$
since $\sum 10^{-b}=1/9$. The same product bound holds replacing
changes by mismatches at **any** lag $1\le a\le0.001N$ and counting
both digits inside $11N$, provided $V$ has at least $3r/4$
eligible primes in one group, as for $W_j$ plus the arbitrary
combinations above. In (2) replace nine by $10^a-1$ through frequency
$N^{1/100}$. The resulting coefficients are bounded by
$10^{0.012N}$.
Among the eligible primes at most 16 have
$p^{v_p(10^a-1)}>N^{1/16}$ for large $N$, since the product
of these prime-power factors is $O(N)$. This leaves at least
$r/2$ eligible even with the Fourier frequency included.
The indices fit since $10.11+0.78+0.1+0.001<11$.

In the three-pair case with marker positions $E$ and jump $h$,
one may also use $z_i=h\sum_j c_j\mathbf1_E(i+j)$ in (3) after
the finite initial prefix, by subtracting the constant contribution
of the loop digit. Thus a marker count $J$ through $11N$ demands
signed weight $\gg N/J$ even after arbitrary cancellation of
one multiplier by all the other groups. There is no matching
upper bound of smaller order proved here. The result does not
give a fourth recurrent pair.

As a control take $x=3+\sum_{a\ge1}10^{-100^a}$ and $N=5\cdot100^a$.
For $0.3N\le i\le0.7N$ the prefix through $N/5$ disappears on
shifting. The next marker is at $20N$, so all readings with
the same $W_j$ approach zero. This example does not retain
the stronger approximation properties of $\pi$.
