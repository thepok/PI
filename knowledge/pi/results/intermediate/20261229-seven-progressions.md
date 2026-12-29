# Arithmetic progressions in a Salikhov multiple and a restriction on sparse digit presentations

**Label** — proof sketch. Use decimal logarithms. Write $g_n,R_n$
for the [actual grids](20261228-grid-rigidity.md), and put
$$
 k=\lfloor\log_7(4n)\rfloor,\qquad
 B_n=4^n g_n/7^k=(D_n/7^k)u_n .
$$
This positive integer uses only the
[denominator coefficient](20261228-denominator-sieve.md#the-coefficient-and-the-lists).
Use every sufficiently large $n$ with $7\nmid R_n$. These include
all $7^j$ by [odd-prime transport](20261228-salikhov-gcd.md#transport-at-odd-primes)
from $a_1=-11272/3$, and meet every large dyadic interval by the
[dyadic gcd](20261229-dyadic-gcd.md).

Fix $0<\epsilon<1$. Uniformly for

* integers $1\le T\le 10^{0.01n}$ with $7\nmid T$,
* arithmetic progressions $I\subset[1,0.79n]$ of $H\ge n^\epsilon$
  integers with step $d>0$ satisfying $7^{v_7(d)}\le n^{\epsilon/10}$,

the fractional parts
$$
                   \{10^i T B_n\pi\},\qquad i\in I,                 \tag{1}
$$
have interval discrepancy $O_\epsilon(n^{-\delta})$ for some
$\delta=\delta(\epsilon)>0$. Thus every word of length up to
$(\delta/2)\log n$ occurs at these starts with relative frequency
$(1+o(1))10^{-\ell}$ for word length $\ell$. The step condition
includes all steps prime to seven. A restriction on the seven-part
matters for short progressions inside a rational cycle.

## What this requires of the original digits

Write $\pi=3+\sum_{s\ge1}d_s10^{-s}$. For **any** integer presentation
$$
            TB_n=\sum_{j=0}^{\lfloor5.1n\rfloor} c_j10^j              \tag{2}
$$
with signed coefficients, define
$$
        L_i=\sum_{r=1}^{\lfloor 0.1n\rfloor}10^{-r}
              \sum_j |c_j|\,|d_{i+j+r+1}-d_{i+j+r}| .
$$
For $\sum |c_j|\le n^2$, on each progression as above,
$$
 \#\{i\in I:L_i\le z\}\le(2z+O_\epsilon(n^{-\delta}))H
              \quad (0\le z\le1/2),\qquad
 \sum_{i\in I}L_i\ge(1/4-o(1))H.                                  \tag{3}
$$
Indeed $\|9\,10^i T B_n\pi\|\le L_i+O(n^2 10^{-0.1n})$ by subtracting
adjacent tails, and multiplication by nine in (1) costs only a
constant in discrepancy. Integrate the resulting distribution bound.

Consequently, if $D(X)$ counts changes in the first $X$ fractional
digits, then
$$
       D(6n)\ \min_{T,\,(2)}\sum_j|c_j| \ \gg n .                 \tag{4}
$$
Sum (3) on the full interval, interchanging the sums. Each position
for fixed $j,r$ occurs at most once, and $\sum_{r\ge1}10^{-r}=1/9$.
Large weights are trivial. The range (2) contains the ordinary
decimal expansions since $\log(4^n g_n)=(5.04384\ldots)n+o(n)$.
The minimum tests an exponential family of multiples simultaneously.
It also tests the **changes** of each such multiple with
$T\le10^{0.01n}/9$, by replacing $T$ by $9T$ and subtracting two
shifted expansions. More generally the same works for each lag $a$
with $(10^a-1)T\le10^{0.01n}$ and $6\nmid a$, since the order of ten
modulo seven is six. Zero-pad at both ends in the lag comparison.

The two filters can vary independently. In (3) replace the digit
difference inside the absolute value by $\sum_{a=0}^h p_a d_{i+j+r+a}$, for any integer
polynomial $P$ of degree $h\le0.01n$ and coefficient absolute sum
at most $n^2$, provided $7\nmid P(10)$ and
$|P(10)|T\le10^{0.01n}$. Apply (1) with multiplier $|P(10)|T$.
In particular (4) holds simultaneously with $D(6n)$ replaced by
the number of lag-$a$ mismatches of the original digits and the
minimum restricted to $(10^a-1)T\le10^{0.01n}$, for each
$1\le a\le0.01n$ with $6\nmid a$. The index margin still fits
since $5.1+0.79+0.1+0.01=6$.

For three recurrent pairs with eventual loop digit $b$, isolated
digit $b+h$ and marker set $A$, one can instead use
$$
        L'_i=|h|\sum_{1\le r\le 0.1n}10^{-r}
                        \sum_j |c_j|\,\mathbf1_A(i+j+r).
$$
Take $I$ beyond the fixed initial prefix. Then (3) holds for $L'_i$
by subtracting the constant $TB_n b/9$ from (1).
In particular with $J=|A\cap[1,6n]|$ and ordinary digits $c_j$,
every such progression has at most
$$
              O_\epsilon\big((J10^{-s}+n^{-\delta})H\big)
$$
starts $i$ for which $(i,i+s]$ misses $A-\{j:c_j\ne0\}$, for
$1\le s\le0.1n$. Indeed the sum for each remaining $r$ costs
at most $9J$ before the factor $|h|10^{-r}$.
For example a marker count $O((\log n)^{3/2}/\log\log n)$ requires
almost complete coverage already for $s=\lceil2\log\log n\rceil$
on **every** indicated progression, and requires signed weight
$\gg n\log\log n/(\log n)^{3/2}$ in every presentation (2).
The argument has no upper bound of a conflicting size on the
weights and does not exclude three pairs.

For comparison $x=3+\sum_{j\ge1}10^{-49^j}$ has three recurrent
pairs and fails even (1) with $T=1$ and the same $B_n$. At
$n=7^{2j+1}$ the neighboring markers are $n/7$ and $7n$.
For $0.2n\le i\le0.7n$ the prefix is integral after shifting
and the rest contributes $O(10^{-n})$ even after multiplication
by $B_n$. This control has finite irrationality exponent. For a
large denominator $q$ truncate at the first marker $a\ge\log q$.
Unless that truncation equals the tested fraction, separation is
at least $1/(q10^a)$ before the $O(10^{-49a})$ tail, and
$a\le49\log q$. In the equality case $q\ge10^a$ and the tail
is at least $10^{-49a}$. The control is not meant to retain the
stronger rational approximation estimates for $\pi$.

## Proof of the distribution assertion

The actual approximation gives $|g_n\pi-R_n|<10^{-1.42n}$.
In (1) we may therefore replace $TB_n\pi$ by
$U/7^k$ with $U=4^nTR_n$ a seven-adic unit. After the largest
shift the circle error is $O(10^{-0.017n})$. This is where the
actual numerator and its relation to the denominator enter.

Write $D=\lceil4/\epsilon\rceil$, $h=\lfloor k/(D+1/2)\rfloor$,
$\lambda=k-Dh$. Then $\epsilon k/6\le h\le\epsilon k/4$ eventually
and $\lambda=h/2+O_\epsilon(1)$. Write $v=v_7(d)$. Split the
progression index into residue classes modulo $6\cdot7^{h-v-1}$.
This is integral for large $n$ by the step condition. Within any
class there are $Y\gg n^{3\epsilon/4}$ terms and the multiplier
between successive terms is
$$
      10^{6d7^{h-v-1}}=1+7^h u,\qquad 7\nmid u ,
$$
by $v_7(10^6-1)=1$ and successive powering. Modulo $7^k$ its $t$th
power equals $\sum_{j=0}^D\binom tj 7^{hj}u^j$, since $(D+1)h\ge k$.

For a nonzero Fourier frequency $l\le n^{\epsilon/100}$, multiply
this polynomial by the starting numerator times $l/7^k$.
After $D-1$ differences with steps $w_1,\ldots,w_{D-1}$ its linear
coefficient is a unit multiple of $\prod w_j/Q$ with
$Q=7^{\lambda-v_7(l)}$, and $n^{\epsilon/20}\le Q\ll_\epsilon
n^{\epsilon/8}$. Here a unit means an integer prime to seven.
Repeated Cauchy-Schwarz, expanding each squared sum by differences
of indices, bounds the $2^{D-1}$ power of the normalized exponential
sum by $O_D(1)$ times the average absolute final linear sum divided
by $Y$ over $|w_j|<Y$. The final ranges are intersections of translated
intervals. Unless $Q\mid\prod w_j$, a geometric sum costs $O(Q)$.
The exceptional fraction is $O_D(Q^{-1/(D-1)}+1/Y)$, since some
step must be divisible by $7^{\lceil\log_7(Q)/(D-1)\rceil}$.
This gives a power saving uniformly in the class, the frequency
and the starting numerator. Averaging the classes and applying
the elementary Erdős–Turán discrepancy inequality through the
stated frequency cutoff proves (1), reducing $\delta$ if necessary.

## Why the step matters

For $0<\epsilon<1/2$ use $d=6\cdot7^{\lceil k/2\rceil}$ and take
$H=\lceil n^\epsilon\rceil$ terms starting at 1. This fits the
length bound for large $n$. Write $a=1+\lceil k/2\rceil$. Then
$10^d=1+7^a u$ for a seven-adic unit $u$. Its successive powers
are $1+j7^a u$ modulo $7^k$. Choose a positive $T\le7^{k-a}$
with $10T4^nR_n u\equiv1\bmod 7^{k-a}$. The rational readings
then run through consecutive points with step $7^{-(k-a)}$ on
the circle. The total arc length is $O(n^{\epsilon-1/2})$.
The exponentially small comparison error leaves the actual readings
in an arc of vanishing length. Uniformity over all steps would fail.
